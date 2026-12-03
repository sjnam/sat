# Go를 위한 SAT 패키지

*이 글의 영어판은 [README.en.md](README.en.md)에 있다.*

커누스가 『The Art of Computer Programming』 7.2.2.2절을 준비하며 쓴 SAT 솔버들
가운데 가장 빠른
[**SAT13**](https://www-cs-faculty.stanford.edu/~knuth/programs/sat13.w)(알고리즘
7.2.2.2C, CDCL)을 Go 패키지로 옮겼다. 원본은 표준 입력으로 절을 받는 명령이지만,
이 패키지는 같은 알맹이를 다른 Go 프로그램이 절을 넘기고 답을 받는 라이브러리로
만든다. 옮기는 원칙은 하나다. **같은 입력과 같은 매개변수에서 mem 수가 C 원본과
똑같이 나와야 한다.**

```sh
go get github.com/sjnam/sat
```

## 맛보기

```go
s := sat.New()
x, y := s.NewVar(), s.Lookup("y") // 이름 없는 변수와 이름 있는 변수
s.AddClause(x, y.Not())
s.AddClause(y)

st, err := s.Solve(context.Background()) // sat.Sat, sat.Unsat, sat.Unknown
if st == sat.Sat {
    fmt.Println(s.Value(x), s.Model()) // 리터럴 하나의 값, 트레일 차례의 해
}
fmt.Println(s.Stats()) // 커누스의 작별 인사와 같은 꼴
```

절을 더 보태고 다시 풀면 처음부터 새로 짓지 않는다. 배운 절, 활동도, 옛 값,
수준 0에서 참이 된 리터럴을 간직한 채 이어 푼다. 가정 리터럴을 주면 그 가정
아래에서 푼다.

```go
st, err = s.Solve(ctx, x, y)  // x와 y를 가정하고 푼다
if st == sat.Unsat {
    fmt.Println(s.Failed())   // 책임이 있는 가정들, 비었으면 가정과 상관없이 UNSAT
}
s.AddClause(x.Not(), y.Not()) // 절을 보태고
st, err = s.Solve(ctx)        // 배운 것을 이어 쓰며 다시 푼다
```

그 밖에 할 수 있는 것:

- **전처리** — `Simplify`는 커누스의 SAT12다. 없앤 변수의 값은 erp 자료로
  되살아나므로 `Value`와 `Model`은 여전히 원래 변수들로 답한다.
  `WriteSimplified`와 `WriteERP`는 원본 sat12가 찍는 꼴 그대로다.
- **증서** — `SetProof`에 배운 절을 적어 두면, UNSAT일 때 그것이 곧 만족 불가능의
  증서다(7.2.2.2절의 정리 G). `Params.LearnSave`가 원본의 `K` 선택이다.
- **트레일** — `SetTrace`는 솔버가 결정을 내리기 직전마다, 곧 단계 C5마다 트레일을
  넘겨준다. 전파가 끝난 부분 배정이다.
- **읽기** — `ReadDIMACS`와 `ReadKnuth`로 파일에서 절을 읽는다.
- **매개변수** — `Params`는 커누스의 명령 줄 선택과 같다. `Params.Set("s3")`처럼
  선택 글자로 주거나 필드에 직접 넣는다. `Timeout`과 `Doomsday` 말고 다른 것을
  바꾸면 간직한 상태를 버린다. mem 한도에 이르면 `ErrTimeout`, `context`를 거두면
  `ctx.Err()`와 함께 `Unknown`이다.

리터럴은 커누스를 따라 변수 k에 대해 `2k`(양)와 `2k+1`(음)이다. 변수 번호는 이름이
처음 나온 차례로 매겨지고, DIMACS 변수 k의 이름은 `"k"`다.

## 원본과 견준 것

커누스의 벤치마크 113개 전부를 mem 10⁸에서 끊어 견주었고, 준비 mem과 풀이 mem이
한 개도 틀리지 않는다. SAT12 전처리도 113개 전부에서 mem, 줄인 절, erp 파일이 모두
같고, `testdata`의 문제들은 원본 파이프라인(`sat12 | sat13 | sat12-erp`)과 통째로
견준다.

가정 리터럴과 점진적 풀이는 원본에 없으니 견줄 mem도 없다. 대신 답이 옳은지를
본다. 모든 배정을 따지는 방법과 견주고, 벤치마크를 넷으로 나눠 쌓아 가며 푼 답을
새로 지은 솔버의 답과 견준다. 가정 없이 처음 푸는 풀이는 여전히 원본과 mem 하나
다르지 않다.

## 예제

```sh
go run ./examples/waerden -j 3 -k 3     # 반 데르 바르덴 수 W(3,3) = 9
go run ./examples/queens -n 8 -count    # 8-퀸의 해 92개 세기
go run ./examples/sudoku                # 인칼라의 스도쿠와 해가 하나뿐임의 증명
go run ./examples/life                  # 생명 게임을 거꾸로 돌려 조상 찾기
go run ./examples/factor -n 4294967297  # 곱셈기를 거꾸로 돌려 F5 = 641 × 6700417
go run ./examples/hamsat -m 6 -n 6      # 컷셋 절을 보태 가며 닫힌 나이트 여행 찾기
```

여섯 모두 문학적 프로그램이다. `queens`와 `sudoku`는 찾은 해를 막는 절을,
`hamsat`은 컷셋 절을 보태 가며 다시 푸니 점진적 풀이를 쓰는 셈이다. `hamsat`은
커누스가 2026년 4월에 쓴 HAMSAT(알고리즘 7.2.2.4C)을 옮긴 것으로, SGB 그래프 파일
스물넷에서 원본과 답이 모두 같다.

## 만들기

`.gw`를 손보려면 [GWEB](https://github.com/sjnam/gweb)이 필요하다. 라이브러리
API의 `.go`는 저장소에 들어 있으므로 가져다 쓰는 쪽에는 필요 없다.

```sh
make        # .gw를 Go로 짜내고 빌드한다
make test   # 시험을 돌린다
make pdf    # 문학적 문서를 조판한다
make check  # 조판 로그에 경고가 하나도 없는지 확인한다
```

커누스의 벤치마크 전부로 시험하려면
[SATexamples.tgz](https://www-cs-faculty.stanford.edu/~knuth/programs/SATexamples.tgz)를
풀어 두고 `SATEXAMPLES=<그 디렉터리> go test ./...`처럼 돌린다.

## 파일

- `sat.gw`(리터럴과 솔버의 겉모습), `io.gw`(커누스 형식과 DIMACS 형식),
  `cdcl.gw`(SAT13의 알맹이와 가정·점진적 풀이), `simplify.gw`(SAT12 전처리와
  되살림) — 이 패키지를 이루는 네 글
- `knuth/` — 커누스의 원본 CWEB 프로그램
- `testdata/` — SATexamples에서 고른 작은 문제 여섯, 두 형식으로 하나씩
- `taocp-7.2.2.2-exercises/` — 커누스의 뉴스 페이지가 독자에게 검증을 청한 7.2.2.2절
  연습문제들을 이 패키지로 검증한 글. 영어 보고서와 문학적 프로그램이 문제마다
  하나씩 있고, SAT의 답을 되도록 SAT를 쓰지 않는 길과 견주므로 패키지의 시험도 겸한다.

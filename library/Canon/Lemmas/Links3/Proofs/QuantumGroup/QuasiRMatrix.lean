import Canon.Bridge.Proofs.QuantumGroup.Formal.RMatrix

/-!
# The quasi-R-matrix of the quantum group over formal power series

`Canon.FormalQuantumGroup.quasiRMatrix a d w` is a series in `ℏ` over the tensor square of the free
algebra on the generators, a representative of the quasi-R-matrix at `q = e^{ℏ / 2}`. The official
`QuantumGroup.UhB.quasiRMatrixOp k C t w` is an element of the completed tensor square of the
`h`-adic quantum group at `q = e^{t h}`. At `t = h / 2`, where `q = e^{h² / 2}`, the official
element is the class of the series with `ℏ = h²`.
-/

noncomputable section

namespace Published3.Links.QuasiRMatrix

open QuantumGroup Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I}

/-- **The quasi-R-matrix.** For a Cartan datum of finite type and every word, the isomorphism
`Bridge.UhFormal.square` of the completed tensor squares of the two quantum groups over the series
in `h`, with `q = e^{h² / 2}`, carries the official quasi-R-matrix to the class of the series
`Canon.FormalQuantumGroup.quasiRMatrix` at `ℏ = h²`. -/
theorem square_quasiRMatrixOp (hC : C.IsFiniteType) (w : List I) :
    Bridge.UhFormal.square k C (UhB.quasiRMatrixOp k C (UhSqrt.parameter k) w) =
      rootMk C.toOther.a (Bridge.UhFormal.scaling k C) 2 (Canon.HAdic.squareParameter (k := k)
        (quasiRMatrix C.toOther.a (Bridge.UhFormal.scaling k C) w)) :=
  Bridge.UhFormal.square_quasiRMatrixOp hC w

end Published3.Links.QuasiRMatrix

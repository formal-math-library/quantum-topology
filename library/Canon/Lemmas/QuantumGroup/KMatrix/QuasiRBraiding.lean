/-
The braiding of `O_int` in terms of the quasi-R-matrix.
-/
import Canon.QuantumGroup.OIntBraiding

/-!
# The braiding and the quasi-R-matrix

Let `Θ = ∑ Θ_ν` be the quasi-R-matrix of `U`, the family with `Θ_0 = 1 ⊗ 1`, `Θ_ν` in
`U⁻_ν ⊗ U⁺_ν` and `Δ(u) Θ = Θ Δ̄(u)`.  On vectors of weights `x` and `y` the braiding of
`O_int` is `v ⊗ w ↦ q ^ (-(x, y)) ∑ Θ_ν (w ⊗ v)`: first the factors are exchanged, then the
operator `q ^ (-(x, y))` is applied, then `Θ`.

## Main results

* `QuantumGroup.OIntRep.universalRMatrix_apply_eq_quasiFamily`: the universal R-matrix is the
  `Θ` after `q ^ (-(x, y))`.
* `QuantumGroup.OIntRep.braiding_apply_eq_quasiFamily`: the braiding is `Θ` after
  `q ^ (-(x, y))` after the exchange.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- **The universal R-matrix** on vectors of weights `x` and `y` is `q ^ (-(x, y))` times the
quasi-R-matrix. -/
theorem universalRMatrix_apply_eq_quasiFamily (M N : OIntRep C (s ^ C.index)) {x y : I → ℤ}
    {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y) :
    (universalRMatrix C s).1 M N (v ⊗ₜ[k] w) =
      ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • ∑ᶠ ν : I →₀ ℤ,
        tensorAct M N (Uq.quasiFamily (s ^ C.index) C ν) (v ⊗ₜ[k] w) := by
  obtain ⟨X, hX, hval⟩ := exists_isKasselRMatrix_comm_conj_apply (C := C) (s := s)
  rw [(hasStandardForm_universalRMatrix C s).apply_eq_comm_conj hX]
  exact (hval M N x y v hv w hw).2

/-- **The braiding is `Θ κ⁻¹` after the exchange**: on vectors of weights `x` and `y` it sends
`v ⊗ w` to `q ^ (-(x, y)) ∑ Θ_ν (w ⊗ v)`, `Θ` the quasi-R-matrix
(`Uq.isQuasiRMatrix_quasiFamily`). -/
theorem braiding_apply_eq_quasiFamily (M N : OIntRep C (s ^ C.index)) {x y : I → ℤ}
    {v : M.V} {w : N.V} (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y) :
    braiding M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
      ∑ᶠ ν : I →₀ ℤ, tensorAct N M (Uq.quasiFamily (s ^ C.index) C ν) (w ⊗ₜ[k] v) := by
  change (universalRMatrix C s).1 N M (w ⊗ₜ[k] v) = _
  rw [universalRMatrix_apply_eq_quasiFamily N M hw hv, CartanDatum.scaledWeightForm_comm]

end QuantumGroup.OIntRep

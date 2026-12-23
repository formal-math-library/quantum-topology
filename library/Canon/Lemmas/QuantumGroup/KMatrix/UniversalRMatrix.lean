/-
The universal R-matrix in the completion over `O_int`: its values and its defining properties.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.HopfRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiRBraiding

/-!
# The universal R-matrix

## Main results

* `QuantumGroup.OIntRep.isUniversalRMatrix_iff_apply_eq`: an element of `𝒰⁽²⁾` is the universal
  R-matrix exactly when it is `Θ κ⁻¹`, with `Θ` the quasi-R-matrix.
* `QuantumGroup.OIntRep.isUniversalRMatrix_iff_hopfAlgebra`: for the action of an element of `U ⊗ U`
  the defining properties are those of a universal R-matrix of the Hopf algebra `U`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- **The universal R-matrix is `Θ κ⁻¹`.**  Let `Θ = ∑ Θ_ν` be the quasi-R-matrix.  An element of
`𝒰⁽²⁾` is the universal R-matrix if and only if it sends `v ⊗ w`, for vectors of weights `x` and
`y`, to `q ^ (-(x, y)) ∑ Θ_ν (v ⊗ w)`. -/
theorem isUniversalRMatrix_iff_apply_eq {Θ : (I →₀ ℤ) →
      Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
        Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ) (R : completionTwo C (s ^ C.index)) :
    IsUniversalRMatrix R ↔ ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ),
      ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
        R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
          ∑ᶠ ν, tensorAct M N (Θ ν) (v ⊗ₜ[k] w) := by
  obtain rfl := hΘ.eq Fact.out Fact.out (Uq.isQuasiRMatrix_quasiFamily Fact.out Fact.out)
  refine ⟨fun h M N x y v hv w hw => ?_, fun h => ?_⟩
  · rw [h.eq_universalRMatrix]
    exact universalRMatrix_apply_eq_quasiFamily M N hv hw
  · have : R = universalRMatrix C s := Subtype.ext (funext fun M => funext fun N =>
      ext_tmul fun x y v hv w hw => (h M N x y v hv w hw).trans
        (universalRMatrix_apply_eq_quasiFamily M N hv hw).symm)
    exact this ▸ isUniversalRMatrix_universalRMatrix C s

/-- An element of `𝒰⁽²⁾` that is the action of an invertible element `r` of `U ⊗ U` is the universal
R-matrix if and only if `r` is a universal R-matrix of the Hopf algebra `U` and the action has the
form `Θ κ⁻¹`. -/
theorem isUniversalRMatrix_iff_hopfAlgebra
    {r : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)} (hr : IsUnit r)
    {R : completionTwo C (s ^ C.index)} (hR : ∀ M N, R.1 M N = pairAction M.ρ N.ρ r) :
    IsUniversalRMatrix R ↔ Hopf.IsUniversalRMatrix k r ∧ HasStandardForm R := by
  rw [hopf_isUniversalRMatrix_iff hr hR]
  exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => h.2.isUniversalRMatrix⟩

end QuantumGroup.OIntRep

import Canon.Bridge.Proofs.QuantumGroup.Formal.Monomials
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalDrinfeldRMatrix
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.UhBraid.Rational
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant

/-!
# The inverse R-matrix and the balanced element over formal power series

The universal invariant of bottom tangles in the quantum group over formal power series is computed
from series over free algebras.  The series `Canon.FormalQuantumGroup.rMatrixInvSeries` at a
negative crossing represents the inverse of the official R-matrix `QuantumGroup.UhB.rMatrixOp`, and
the series `Canon.FormalQuantumGroup.balancedSeries` on the maxima and minima represent the powers
of the balanced element `K_(-2ρ)`, a value of the official `QuantumGroup.UhB.rootK`.

## Main results

* `uhSquare_inverse_rMatrixOp`: the inverse of the R-matrix.
* `equiv_balancedSeries`: the powers of the balanced element.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I]

section RMatrix

variable [DecidableEq I] {k : Type*} [Field k] [CharZero k] {C : CartanDatum I} {d : I → kˣ}

/-- **The inverse R-matrix.**  Along a reduced word of the longest element the official R-matrix
`D Θ⁻¹` at `q = e^{ℏ / 2}` is a unit, and its inverse is the class of the series `Θ D⁻¹`. -/
theorem uhSquare_inverse_rMatrixOp (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (h : IsStandardData C.toOther d w) :
    IsUnit (UhB.rMatrixOp k C (halfParameter k) hC w) ∧
      uhSquare h.coe_scaling (Ring.inverse (UhB.rMatrixOp k C (halfParameter k) hC w)) =
        tensorMk C.toOther.a d (rMatrixInvSeries C.toOther d w h) := by
  obtain ⟨h₁, h₂⟩ := rMatrixInvSeries_mul_rMatrixSeries C.toOther d w h
  have hR : uhSquare h.coe_scaling (UhB.rMatrixOp k C (halfParameter k) hC w) =
      tensorMk C.toOther.a d (rMatrixSeries C.toOther d w h) :=
    (uhSquare_universalRMatrix h.coe_scaling hC ⟨w, hw⟩).trans
      (congrArg _ (rMatrixSeries_eq h).symm)
  set e := uhSquare h.coe_scaling
  have e₁ : UhB.rMatrixOp k C (halfParameter k) hC w *
      e.symm (tensorMk C.toOther.a d (rMatrixInvSeries C.toOther d w h)) = 1 :=
    e.injective (by rw [map_mul, hR, e.apply_symm_apply, ← map_mul, h₂, map_one, map_one])
  have e₂ : e.symm (tensorMk C.toOther.a d (rMatrixInvSeries C.toOther d w h)) *
      UhB.rMatrixOp k C (halfParameter k) hC w = 1 :=
    e.injective (by rw [map_mul, hR, e.apply_symm_apply, ← map_mul, h₁, map_one, map_one])
  refine ⟨⟨⟨_, _, e₁, e₂⟩, rfl⟩, ?_⟩
  rw [Hopf.ringInverse_eq_of_mul_eq_one e₁ e₂, e.apply_symm_apply]

end RMatrix

section Balanced

variable {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}

/-- **The balanced element.**  For a reduced word of the longest element the series represent the
powers of the official element `K_(-2ρ)` at `q = e^{ℏ / 2}`. -/
theorem equiv_balancedSeries (hd : ∀ i, (d i : k) = C.d i) {w : List I} (hw : C.IsLongestWord w)
    (e : ℤ) :
    equiv C d hd (mk C.toOther.a d (balancedSeries C.toOther d w e)) =
      (UhB.rootK k C (halfParameter k) (-C.twoRho) ^ e : (UhB k C (halfParameter k))ˣ) := by
  let f : Multiplicative (I →₀ ℤ) →* (UhB k C (halfParameter k))ˣ :=
    { toFun := fun γ => UhB.rootK k C (halfParameter k) γ.toAdd
      map_one' := UhB.rootK_lattice_zero
      map_mul' := fun γ δ => UhB.rootK_lattice_add γ.toAdd δ.toAdd }
  have hf : UhB.rootK k C (halfParameter k) (-C.twoRho) ^ e =
      UhB.rootK k C (halfParameter k) (e • -C.twoRho) :=
    (map_zpow f (Multiplicative.ofAdd (-C.twoRho)) e).symm
  rw [hf, ← equiv_K hd, ← C.sum_wordRoot_eq_twoRho hw, balancedSeries, Canon.FormalQuantumGroup.K]
  refine congrArg (fun u => equiv C d hd (mk C.toOther.a d (expSeries u)))
    (Finset.sum_congr rfl fun i _ => ?_)
  simp [Bridge.UhFormal.wordRoot_toOther]

end Balanced

end Published3.Links.FormalQuantumGroup

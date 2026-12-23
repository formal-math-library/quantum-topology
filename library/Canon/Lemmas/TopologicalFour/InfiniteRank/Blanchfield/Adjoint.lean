/-
The involution of the complex group algebra.
-/
import Canon.TopManifold.RhoInvariant

/-!
# The involution of the group algebra

The involution `r ↦ r̄` of `ℂ[Γ]`, conjugate on coefficients and inverse on group elements, is
additive, reverses products and is its own inverse.

## Main results

* `TopologicalFour.InfiniteRank.adjointElement_mul`: products are reversed.
* `TopologicalFour.InfiniteRank.adjointElement_adjointElement`: an involution.
-/

open GroupRing MonoidAlgebra

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {Γ : Type*} [Group Γ]

/-- The involution, as an additive map. -/
def adjointAddHom : MonoidAlgebra ℂ Γ →+ MonoidAlgebra ℂ Γ where
  toFun := adjointElement
  map_zero' := by simp [adjointElement]
  map_add' r r' := by
    simp only [adjointElement, coeff_add]
    exact Finsupp.sum_add_index' (fun g => by simp) (fun g a b => by simp)

/-- The additive map is the involution. -/
@[simp] theorem adjointAddHom_apply (r : MonoidAlgebra ℂ Γ) :
    adjointAddHom r = adjointElement r := rfl

/-- The involution on a monomial. -/
@[simp] theorem adjointElement_single (g : Γ) (c : ℂ) :
    adjointElement (single g c) = single g⁻¹ (starRingEnd ℂ c) := by
  simp [adjointElement, coeff_single, Finsupp.sum_single_index]

/-- The involution fixes zero. -/
@[simp] theorem adjointElement_zero : adjointElement (0 : MonoidAlgebra ℂ Γ) = 0 :=
  adjointAddHom.map_zero

/-- The involution fixes one. -/
@[simp] theorem adjointElement_one : adjointElement (1 : MonoidAlgebra ℂ Γ) = 1 := by
  simp [one_def]

/-- The involution is additive. -/
theorem adjointElement_add (r t : MonoidAlgebra ℂ Γ) :
    adjointElement (r + t) = adjointElement r + adjointElement t :=
  adjointAddHom.map_add r t

/-- The involution respects differences. -/
theorem adjointElement_sub (r t : MonoidAlgebra ℂ Γ) :
    adjointElement (r - t) = adjointElement r - adjointElement t :=
  map_sub adjointAddHom r t

/-- The involution reverses products. -/
theorem adjointElement_mul (r t : MonoidAlgebra ℂ Γ) :
    adjointElement (r * t) = adjointElement t * adjointElement r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [add_mul, adjointElement_add, hf, hg, mul_add]
  | single a c =>
    induction t using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp [mul_add, adjointElement_add, hf, hg, add_mul]
    | single b d => simp [mul_comm]

/-- The involution is its own inverse. -/
@[simp] theorem adjointElement_adjointElement (r : MonoidAlgebra ℂ Γ) :
    adjointElement (adjointElement r) = r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [adjointElement_add, hf, hg]
  | single a c => simp

/-- The involution vanishes only at zero. -/
theorem adjointElement_eq_zero {r : MonoidAlgebra ℂ Γ} : adjointElement r = 0 ↔ r = 0 :=
  ⟨fun h => by simpa using congrArg adjointElement h, fun h => by simp [h]⟩

end TopologicalFour.InfiniteRank

end

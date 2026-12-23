import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The spectrum of the dual numbers

The spectrum of the dual numbers over a field has one rational point, but is not the point.

## Main definitions

* `StatementNotions.dualNumbers k`: the spectrum of the dual numbers.
* `StatementNotions.dualNumbersToPoint k`: its map to the point.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace StatementNotions

variable (k : Type u) [Field k]

/-- The spectrum of the dual numbers. -/
abbrev dualNumbers : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))

/-- The map of the spectrum of the dual numbers to the point. -/
def dualNumbersToPoint : dualNumbers k ⟶ Over.mk (𝟙 _) :=
  Over.homMk (dualNumbers k).hom (Category.comp_id _)

/-- The map to the point has no inverse: `ε` is not in the base field. -/
theorem not_isIso_dualNumbersToPoint : ¬ IsIso (dualNumbersToPoint k) := fun h => by
  let g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (DualNumber k)) :=
    (inv (dualNumbersToPoint k)).left
  have h₁ : Spec.preimage g ≫ CommRingCat.ofHom (algebraMap k (DualNumber k)) = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, Spec.map_preimage]
    exact congrArg CommaMorphism.left (IsIso.hom_inv_id (dualNumbersToPoint k))
  have h₂ : algebraMap k (DualNumber k) ((Spec.preimage g).hom DualNumber.eps) = DualNumber.eps :=
    ConcreteCategory.congr_hom h₁ DualNumber.eps
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd h₂

/-- The rational point of the dual numbers. -/
def pointToDualNumbers : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ dualNumbers k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1)

variable {k}

/-- The dual numbers have at most one point with coordinates in a given field. -/
theorem hom_dualNumbers_ext {K : Type u} [Field K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)} (p q : Over.mk b ⟶ dualNumbers k) :
    p = q := by
  have h₀ (p : Over.mk b ⟶ dualNumbers k) : (Spec.preimage p.left).hom DualNumber.eps = 0 :=
    mul_self_eq_zero.1 <| by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have h₁ (p : Over.mk b ⟶ dualNumbers k) :
      CommRingCat.ofHom (algebraMap k (DualNumber k)) ≫ Spec.preimage p.left = Spec.preimage b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact Over.w p
  have h₂ (p : Over.mk b ⟶ dualNumbers k) (a : k) :
      (Spec.preimage p.left).hom (algebraMap k (DualNumber k) a) = (Spec.preimage b).hom a :=
    ConcreteCategory.congr_hom (h₁ p) a
  refine Over.OverMorphism.ext ((Spec.map_preimage p.left).symm.trans
    ((congrArg Spec.map ?_).trans (Spec.map_preimage q.left)))
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  have hx : x = algebraMap k (DualNumber k) x.fst +
      algebraMap k (DualNumber k) x.snd * DualNumber.eps := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  rw [hx, map_add, map_add, map_mul, map_mul, h₂, h₂, h₂, h₂, h₀, h₀]

end StatementNotions

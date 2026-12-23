import Canon.Other.Proofs.Category.Fusion.DegreeDecomposition
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The degree of the unit object

In a monoidal category with a degree decomposition by a group the unit object has degree `1`.
-/

open CategoryTheory MonoidalCategory Finset

namespace Canon

universe v u g

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {G : Type g} [Group G] [Fintype G] [DecidableEq G]

namespace DegreeDecomposition

open MonoidalCategory in
/-- The unit object has degree `1`: as `𝟙_ C ⊗ 𝟙_ C ≅ 𝟙_ C`, the projection of degree `g` on the
unit is idempotent only for `g * g = g`. -/
theorem proj_one_unit (P : DegreeDecomposition C G) : P.proj 1 (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have htensor : ∀ a b : G, (λ_ (𝟙_ C)).inv ≫ (P.proj a (𝟙_ C) ⊗ₘ P.proj b (𝟙_ C)) ≫
      (λ_ (𝟙_ C)).hom = if a = b then P.proj a (𝟙_ C) else 0 := fun a b => by
    rw [tensorHom_def, Category.assoc, id_whiskerLeft, whiskerRight_id, ← unitors_equal,
      ← unitors_inv_equal, ← P.proj_comp a b (𝟙_ C)]
    simp
  have hsq : ∀ g : G, P.proj g (𝟙_ C) = ∑ a, if a * a = g then P.proj a (𝟙_ C) else 0 := fun g => by
    conv_lhs => rw [← Category.id_comp (P.proj g (𝟙_ C)), ← Iso.inv_hom_id (λ_ (𝟙_ C)),
      Category.assoc, P.naturality g (λ_ (𝟙_ C)).hom, P.proj_tensor]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · split_ifs <;> simp [htensor]
    · intro b _ hb
      split_ifs <;> simp [htensor, Ne.symm hb]
    · simp
  have hzero : ∀ g : G, g ≠ 1 → P.proj g (𝟙_ C) = 0 := fun g hg => by
    have h := congrArg (fun f => P.proj g (𝟙_ C) ≫ f) (hsq g)
    simp only [Preadditive.comp_sum, comp_ite, Limits.comp_zero, P.proj_comp] at h
    rw [Finset.sum_eq_single g (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at h
    simpa [hg] using h
  rw [← P.sum_proj (𝟙_ C), Finset.sum_eq_single 1 (fun g _ hg => hzero g hg) (by simp)]

end DegreeDecomposition

end Canon

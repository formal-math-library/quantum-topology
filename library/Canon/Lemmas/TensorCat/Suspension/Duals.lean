/-
Every semisimple module category has both duals.
-/
import Canon.Lemmas.TensorCat.Dual.SemisimpleGenerator
import Canon.Lemmas.TensorCat.Suspension.LeftDual

/-!
# Duals of module categories

A finite semisimple module category has a generator, the sum of its simple objects. So when the
2-category of module categories is finite semisimple, each of its objects has a left and a right
dual in the monoidal bicategory of the chosen products.

## Main results

* `TensorCat.Suspension.exists_isGenerator`: a generator exists.
* `TensorCat.Suspension.Products.exists_rightDual`, `TensorCat.Suspension.Products.exists_leftDual`:
  every object has duals.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction Limits

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A] [PerfectField k]

/-- A finite semisimple module category has a generator. -/
theorem exists_isGenerator (X : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ x₀ : X.carrier, IsGenerator x₀ := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  subst hab
  have : HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
  obtain ⟨g, hg, -⟩ := IsFiniteAbelian.exists_separable_generator k X.carrier
  refine ⟨g, fun x => ?_⟩
  obtain ⟨n, a, b, hab⟩ := hg x
  let one : Fin n → A := fun _ => 𝟙_ A
  refine ⟨⨁ one, ∑ t, a t ≫ (ρᵣ g).inv ≫ g ⊴ᵣ biproduct.ι one t,
    ∑ t, g ⊴ᵣ biproduct.π one t ≫ (ρᵣ g).hom ≫ b t, ?_⟩
  have h : ∀ t s : Fin n, (g ⊴ᵣ biproduct.ι one t) ≫ g ⊴ᵣ biproduct.π one s =
      if t = s then 𝟙 _ else 0 := fun t s => by
    rw [← actionHomRight_comp]
    split_ifs with hts
    · subst hts
      rw [biproduct.ι_π_self, actionHomRight_id]
    · rw [biproduct.ι_π_ne _ hts]
      simpa using IsLinearRightAction.actionHomRight_smul (k := k) (0 : k) g
        (𝟙 (𝟙_ A))
  rw [← hab, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single t]
  · simp only [Category.assoc, reassoc_of% (h t t), if_pos, Category.id_comp,
      Iso.inv_hom_id_assoc]
  · intro s _ hs
    simp only [Category.assoc, reassoc_of% (h t s), if_neg hs.symm, zero_comp, comp_zero]
  · simp

variable [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, max u v} k A)
  [LocallyLinear k (SemisimpleModuleCat.{v, max u v} k A)]
  (h : IsFiniteSemisimpleTwoCategory (SemisimpleModuleCat.{v, max u v} k A) k)

include h in
/-- **Every module category has a right dual.** -/
theorem exists_rightDual (X : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ D : P.monoidalBicategory.DualPair, D.left = X := by
  obtain ⟨x₀, hx⟩ := exists_isGenerator X
  exact P.exists_rightDual_of_generator hx (h.isFiniteSemisimple _ _) (h.isFiniteSemisimple _ _)
    fun g => h.hasAdjoints g

include h in
/-- **Every module category has a left dual.** -/
theorem exists_leftDual (X : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ D : P.monoidalBicategory.DualPair, D.right = X := by
  obtain ⟨x₀, hx⟩ := exists_isGenerator X
  exact P.exists_leftDual_of_generator hx (h.isFiniteSemisimple _ _) (h.isFiniteSemisimple _ _)
    fun g => h.hasAdjoints g

end Products

end TensorCat.Suspension

end

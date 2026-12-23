import Canon.Lemmas.CategoryTheory.Localization.Coproducts
import Canon.Lemmas.PDG.Derived.Sums
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive

/-!
# Coproducts in the derived category

A sum of quasi-isomorphisms is one, so quasi-isomorphisms are stable under coproducts
(`PDG.isStableUnderCoproductsOfShape_quasiIso`). When they have a left calculus of fractions the
derived category is preadditive and has coproducts
(`PDG.hasCoproducts_derivedCategory`).
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- Quasi-isomorphisms are stable under coproducts. -/
theorem isStableUnderCoproductsOfShape_quasiIso [(quasiIso A).RespectsIso] (J : Type u) :
    (quasiIso A).IsStableUnderCoproductsOfShape J := by
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk (W := quasiIso A) (J := J)
    fun X₁ X₂ _ _ f hf => ?_
  choose g hg hgf using hf
  let e₁ := (colimit.isColimit (Discrete.functor X₁)).coconePointUniqueUpToIso
    (isColimitSumCofan fun j => (X₁ j).as)
  let e₂ := (colimit.isColimit (Discrete.functor X₂)).coconePointUniqueUpToIso
    (isColimitSumCofan fun j => (X₂ j).as)
  have h : Limits.Sigma.map f = e₁.hom ≫ (toHomotopy A).map (Mod.sumMap g) ≫ e₂.inv := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [Sigma.ι_map, ← hgf j]
    have h₁ : Sigma.ι X₁ j ≫ e₁.hom = (toHomotopy A).map (Mod.sumι (fun j => (X₁ j).as) j) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ _ (Discrete.mk j)
    have h₂ : (toHomotopy A).map (Mod.sumι (fun j => (X₂ j).as) j) ≫ e₂.inv = Sigma.ι X₂ j :=
      IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit (Discrete.functor X₂))
        (isColimitSumCofan fun j => (X₂ j).as) (Discrete.mk j)
    erw [← Category.assoc, h₁, ← Category.assoc, ← Functor.map_comp, Mod.sumMap, Mod.sumι_desc,
      Functor.map_comp, Category.assoc, h₂]
    rfl
  rw [h]
  refine ((quasiIso A).cancel_left_of_respectsIso e₁.hom _).2
    (((quasiIso A).cancel_right_of_respectsIso _ e₂.inv).2 ?_)
  exact ⟨Mod.sumMap g, isQuasiIso_sumMap g hg, rfl⟩

variable [(quasiIso A).HasLeftCalculusOfFractions]

/-- The derived category is preadditive. -/
instance DerivedCategory.preadditive : Preadditive (DerivedCategory A) :=
  Localization.preadditive (derivedQ A) (quasiIso A)

instance : (derivedQ A).Additive :=
  Localization.functor_additive (derivedQ A) (quasiIso A)

/-- The derived category has coproducts. -/
theorem hasCoproducts_derivedCategory [(quasiIso A).RespectsIso] :
    HasCoproducts.{u} (DerivedCategory A) := fun J =>
  have := isStableUnderCoproductsOfShape_quasiIso (A := A) J
  Localization.hasCoproductsOfShape_of_leftFractions (derivedQ A) (quasiIso A)

end PDG

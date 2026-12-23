/-
Transport of a half-braiding along a monoidal functor between two monoidal images.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Transport of a half-braiding

* `MonoidalDescent.map_halfBraiding`: when a monoidal functor `G` sends a monoidal functor `U`
  to a monoidal functor `U'`, and morphisms `σ` and `σ'` are the images under `U` and `U'` of
  one morphism `q ⊗ a ⟶ a ⊗ q`, then `G` carries `σ` to `σ'`.
-/

namespace MonoidalDescent

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v' u' v₀ u₀

variable {X : Type u₀} [Category.{v₀} X] [MonoidalCategory X] {R : Type u} [Category.{v} R]
  [MonoidalCategory R] {R' : Type u'} [Category.{v'} R'] [MonoidalCategory R']

/-- If `c : U q ≅ z` and `c' : U' q ≅ z'` turn `σ` and `σ'` into the images of
`H : q ⊗ a ⟶ a ⊗ q`, then `G` turns `σ` into `σ'` along `G z ≅ z'`. -/
theorem map_halfBraiding {U : X ⥤ R} [U.Monoidal] {U' : X ⥤ R'} [U'.Monoidal] {G : R ⥤ R'}
    [G.Monoidal] (E : U ⋙ G ≅ U') [NatTrans.IsMonoidal E.hom] {q a : X} {z : R} {z' : R'}
    (c : U.obj q ≅ z) (c' : U'.obj q ⟶ z') (H : q ⊗ a ⟶ a ⊗ q)
    (σ : z ⊗ U.obj a ⟶ U.obj a ⊗ z) (σ' : z' ⊗ U'.obj a ⟶ U'.obj a ⊗ z')
    (σ'' : z' ⊗ G.obj (U.obj a) ⟶ G.obj (U.obj a) ⊗ z')
    (hσ : c.hom ▷ U.obj a ≫ σ = μ U q a ≫ U.map H ≫ δ U a q ≫ U.obj a ◁ c.hom)
    (hσ' : c' ▷ U'.obj a ≫ σ' = μ U' q a ≫ U'.map H ≫ δ U' a q ≫ U'.obj a ◁ c')
    (hnat : z' ◁ E.hom.app a ≫ σ' = σ'' ≫ E.hom.app a ▷ z') :
    (G.map c.inv ≫ E.hom.app q ≫ c') ▷ G.obj (U.obj a) ≫ σ'' =
      μ G z (U.obj a) ≫ G.map σ ≫ δ G (U.obj a) z ≫
        G.obj (U.obj a) ◁ (G.map c.inv ≫ E.hom.app q ≫ c') := by
  have hs : σ = c.inv ▷ U.obj a ≫ μ U q a ≫ U.map H ≫ δ U a q ≫ U.obj a ◁ c.hom := by
    rw [← hσ, inv_hom_whiskerRight_assoc]
  have hμ : μ G (U.obj q) (U.obj a) ≫ G.map (μ U q a) ≫ E.hom.app (q ⊗ a) =
      (E.hom.app q ⊗ₘ E.hom.app a) ≫ μ U' q a := by
    simpa [Category.assoc] using NatTrans.IsMonoidal.tensor (τ := E.hom) q a
  have hδ : E.hom.app (a ⊗ q) ≫ δ U' a q =
      G.map (δ U a q) ≫ δ G (U.obj a) (U.obj q) ≫ (E.hom.app a ⊗ₘ E.hom.app q) := by
    rw [← cancel_mono (μ U' a q), Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
      Category.assoc, Category.assoc]
    have h := NatTrans.IsMonoidal.tensor (τ := E.hom) a q
    simp only [Functor.comp_obj, Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    rw [← h, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc, Functor.Monoidal.δ_μ,
      CategoryTheory.Functor.map_id, Category.id_comp]
  subst hs
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp_assoc G c.hom c.inv, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← cancel_mono (E.hom.app a ▷ z')]
  simp only [Category.assoc, comp_whiskerRight]
  rw [← hnat]
  have hH := E.hom.naturality H
  simp only [Functor.comp_map] at hH
  have : μ G (U.obj q) (U.obj a) ≫ G.map (μ U q a) ≫ G.map (U.map H) ≫ G.map (δ U a q) ≫
      δ G (U.obj a) (U.obj q) ≫ (E.hom.app a ⊗ₘ E.hom.app q) =
      (E.hom.app q ⊗ₘ E.hom.app a) ≫ μ U' q a ≫ U'.map H ≫ δ U' a q := by
    rw [← hδ, reassoc_of% hH, reassoc_of% hμ]
  rw [← whisker_exchange_assoc c', hσ', ← tensorHom_def_assoc, ← reassoc_of% this,
    tensorHom_comp_whiskerLeft, tensorHom_def']

end MonoidalDescent

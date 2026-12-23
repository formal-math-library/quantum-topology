/-
A braided functor and the tensor product of two monoidal functors.
-/
import Canon.Lemmas.Quantization.OplaxComonoid
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# A braided functor and the tensor product of two monoidal functors

Let `L`, `R` be monoidal functors to a braided category `Z` and `G : Z ⥤ Z'` a braided functor.
Monoidal isomorphisms `L ⋙ G ≅ L'` and `R ⋙ G ≅ R'` give a monoidal isomorphism between the
composite of `(x, y) ↦ L x ⊗ R y` with `G` and `(x, y) ↦ L' x ⊗ R' y`.

* `TensorCat.μ_map_tensorμ_δ`: a braided functor carries the exchange of middle factors to the
  exchange.
* `TensorCat.prodCompTensorIso`, `TensorCat.isMonoidal_prodCompTensorIso`: the isomorphism.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorCat

variable {Z : Type u₁} [Category.{v₁} Z] [MonoidalCategory Z] [BraidedCategory Z]
  {Z' : Type u₂} [Category.{v₂} Z'] [MonoidalCategory Z'] [BraidedCategory Z']
  (G : Z ⥤ Z') [G.Braided]

/-- A braided functor carries the exchange of the two middle factors to the exchange. -/
theorem μ_map_tensorμ_δ (a b c d : Z) :
    μ G (a ⊗ b) (c ⊗ d) ≫ G.map (tensorμ a b c d) ≫ δ G (a ⊗ c) (b ⊗ d) =
      (δ G a b ⊗ₘ δ G c d) ≫ tensorμ (G.obj a) (G.obj b) (G.obj c) (G.obj d) ≫
        (μ G a c ⊗ₘ μ G b d) := by
  have hG : Quantization.IsBraidedOplax G := fun X Y => by
    rw [← cancel_epi (μ G X Y), Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id, Functor.Monoidal.μ_δ_assoc]
  have : IsIso (δ G a c ⊗ₘ δ G b d) := inferInstance
  rw [← cancel_mono (δ G a c ⊗ₘ δ G b d)]
  simp only [Category.assoc]
  rw [Quantization.map_tensorμ_δ hG, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom,
    Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ, MonoidalCategory.id_tensorHom_id,
    Category.comp_id]

variable {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A] {B : Type u₄} [Category.{v₄} B]
  [MonoidalCategory B] {L : A ⥤ Z} [L.Monoidal] {R : B ⥤ Z} [R.Monoidal] {L' : A ⥤ Z'}
  [L'.Monoidal] {R' : B ⥤ Z'} [R'.Monoidal] (eL : L ⋙ G ≅ L') (eR : R ⋙ G ≅ R')

/-- The composite of `(x, y) ↦ L x ⊗ R y` with a braided functor. -/
def prodCompTensorIso : (L.prod R ⋙ tensor Z) ⋙ G ≅ L'.prod R' ⋙ tensor Z' :=
  NatIso.ofComponents
    (fun x => (Functor.Monoidal.μIso G (L.obj x.1) (R.obj x.2)).symm ≪≫
      tensorIso (eL.app x.1) (eR.app x.2))
    (fun {x y} f => by
      change G.map (L.map f.1 ⊗ₘ R.map f.2) ≫
          δ G (L.obj y.1) (R.obj y.2) ≫ (eL.hom.app y.1 ⊗ₘ eR.hom.app y.2) =
        (δ G (L.obj x.1) (R.obj x.2) ≫ (eL.hom.app x.1 ⊗ₘ eR.hom.app x.2)) ≫
          (L'.map f.1 ⊗ₘ R'.map f.2)
      have h1 : G.map (L.map f.1) ≫ eL.hom.app y.1 = eL.hom.app x.1 ≫ L'.map f.1 :=
        eL.hom.naturality f.1
      have h2 : G.map (R.map f.2) ≫ eR.hom.app y.2 = eR.hom.app x.2 ≫ R'.map f.2 :=
        eR.hom.naturality f.2
      rw [← δ_natural_assoc, tensorHom_comp_tensorHom, h1, h2, Category.assoc,
        tensorHom_comp_tensorHom])

/-- The isomorphism `prodCompTensorIso` is monoidal when the two given ones are. -/
theorem isMonoidal_prodCompTensorIso [NatTrans.IsMonoidal eL.hom] [NatTrans.IsMonoidal eR.hom] :
    NatTrans.IsMonoidal (prodCompTensorIso G eL eR).hom where
  unit := by
    have hL := NatTrans.IsMonoidal.unit (τ := eL.hom)
    have hR := NatTrans.IsMonoidal.unit (τ := eR.hom)
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at hL hR
    change (ε G ≫ G.map ((λ_ (𝟙_ Z)).inv ≫ (ε L ⊗ₘ ε R))) ≫
        δ G (L.obj (𝟙_ A)) (R.obj (𝟙_ B)) ≫ (eL.hom.app (𝟙_ A) ⊗ₘ eR.hom.app (𝟙_ B)) =
      (λ_ (𝟙_ Z')).inv ≫ (ε L' ⊗ₘ ε R')
    rw [Category.assoc, ← hL, ← hR, Functor.map_comp, Category.assoc, ← δ_natural_assoc,
      tensorHom_comp_tensorHom, Functor.Monoidal.map_leftUnitor_inv]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom]
  tensor x y := by
    have hL := NatTrans.IsMonoidal.tensor (τ := eL.hom) x.1 y.1
    have hR := NatTrans.IsMonoidal.tensor (τ := eR.hom) x.2 y.2
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at hL hR
    change (μ G (L.obj x.1 ⊗ R.obj x.2) (L.obj y.1 ⊗ R.obj y.2) ≫
          G.map (tensorμ (L.obj x.1) (R.obj x.2) (L.obj y.1) (R.obj y.2) ≫
            (μ L x.1 y.1 ⊗ₘ μ R x.2 y.2))) ≫
        δ G (L.obj (x.1 ⊗ y.1)) (R.obj (x.2 ⊗ y.2)) ≫
          (eL.hom.app (x.1 ⊗ y.1) ⊗ₘ eR.hom.app (x.2 ⊗ y.2)) =
      ((δ G (L.obj x.1) (R.obj x.2) ≫ (eL.hom.app x.1 ⊗ₘ eR.hom.app x.2)) ⊗ₘ
          (δ G (L.obj y.1) (R.obj y.2) ≫ (eL.hom.app y.1 ⊗ₘ eR.hom.app y.2))) ≫
        tensorμ (L'.obj x.1) (R'.obj x.2) (L'.obj y.1) (R'.obj y.2) ≫
          (μ L' x.1 y.1 ⊗ₘ μ R' x.2 y.2)
    simp only [Functor.map_comp, Category.assoc]
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom, reassoc_of% μ_map_tensorμ_δ,
      tensorHom_comp_tensorHom, hL, hR, ← tensorHom_comp_tensorHom (δ G _ _), Category.assoc,
      tensorμ_natural_assoc, tensorHom_comp_tensorHom]

end TensorCat

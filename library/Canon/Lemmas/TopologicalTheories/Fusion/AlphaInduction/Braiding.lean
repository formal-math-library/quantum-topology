/-
The braiding with a fixed object as a transformation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor

/-!
# The braiding with a fixed object

For an object `x` of a braided monoidal bicategory the braidings `m ⊗ x ⟶ x ⊗ m` form a
pseudonatural equivalence from tensoring with `x` on the right to tensoring on the left.

* `FarTopology.Fusion.braidTrans`: the transformation.
* `FarTopology.Fusion.isEquivalence_bApp`: its components are equivalences.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  (β : Braiding MB.toTensorAssociator)

/-- The components of a braiding are equivalences. -/
theorem isEquivalence_bApp (a b : B) : Bicategory.IsEquivalence (β.bApp a b) :=
  ⟨β.bInvApp a b, ⟨Reduction.modAppIso β.unit (a, b)⟩, ⟨β.bCounitIso a b⟩⟩

/-- The braidings `m ⊗ x ⟶ x ⊗ m` as a transformation in `m`. -/
def braidTrans (x : B) :
    ((ModuleTwoCategory.regular MB).freeFunctor x).toPseudofunctor ⟶
      (ModuleTwoCategory.regular MB).actBy x where
  app m := β.bApp m x
  naturality f := β.bNat f (𝟙 x)
  naturality_naturality {_ _ f g} η :=
    β.hom.naturality_naturality (f := f ×ₘ 𝟙 x) (g := g ×ₘ 𝟙 x) (η ×ₘ 𝟙 (𝟙 x))
  naturality_id m := by
    have h := β.hom.naturality_id (m, x)
    have e : (((ModuleTwoCategory.regular MB).actBy x).mapId m).hom =
        (((Bicategory.Prod.swap B B).toPseudofunctor.comp MB.tensor).mapId (m, x)).hom := rfl
    change (β.hom.naturality (𝟙 (m, x))).hom ≫
        β.hom.app (m, x) ◁ (((ModuleTwoCategory.regular MB).actBy x).mapId m).hom =
      (((ModuleTwoCategory.regular MB).freePseudofunctor x).mapId m).hom ▷ β.hom.app (m, x) ≫
        (λ_ _).hom ≫ (ρ_ _).inv
    rw [ModuleTwoCategory.freePseudofunctor_mapId, e]
    exact h
  naturality_comp {p q r} f g := by
    let ℓ := (λ_ (𝟙 x)).inv
    let θ : ((f ≫ g) ×ₘ 𝟙 x : (p, x) ⟶ (r, x)) ⟶ (f ≫ g) ×ₘ (𝟙 x ≫ 𝟙 x) := 𝟙 _ ×ₘ ℓ
    let T := (Bicategory.Prod.swap B B).toPseudofunctor.comp MB.tensor
    have hn := β.hom.naturality_naturality θ
    have h := β.hom.naturality_comp (f ×ₘ 𝟙 x : (p, x) ⟶ (q, x)) (g ×ₘ 𝟙 x)
    have key : (β.hom.naturality ((f ≫ g) ×ₘ 𝟙 x : (p, x) ⟶ (r, x))).hom ≫
          β.hom.app (p, x) ◁ (T.map₂ θ ≫ (T.mapComp (f ×ₘ 𝟙 x : (p, x) ⟶ (q, x))
            (g ×ₘ 𝟙 x)).hom) =
        (MB.tensor.map₂ θ ≫ (MB.tensor.mapComp (f ×ₘ 𝟙 x : (p, x) ⟶ (q, x))
            (g ×ₘ 𝟙 x)).hom) ▷ β.hom.app (r, x) ≫
          (α_ _ _ _).hom ≫ MB.tensor.map (f ×ₘ 𝟙 x : (p, x) ⟶ (q, x)) ◁
            (β.hom.naturality (g ×ₘ 𝟙 x : (q, x) ⟶ (r, x))).hom ≫ (α_ _ _ _).inv ≫
          (β.hom.naturality (f ×ₘ 𝟙 x : (p, x) ⟶ (q, x))).hom ▷
            T.map (g ×ₘ 𝟙 x : (q, x) ⟶ (r, x)) ≫ (α_ _ _ _).hom := by
      rw [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      erw [← reassoc_of% hn, h]
    have e : (((ModuleTwoCategory.regular MB).actBy x).mapComp f g).hom =
        T.map₂ θ ≫ (T.mapComp (f ×ₘ 𝟙 x : (p, x) ⟶ (q, x)) (g ×ₘ 𝟙 x)).hom := by
      change MB.tensor.map₂ (f := 𝟙 x ×ₘ (f ≫ g)) (g := (𝟙 x ≫ 𝟙 x) ×ₘ (f ≫ g))
            ((ρ_ (𝟙 x)).inv ×ₘ 𝟙 (f ≫ g)) ≫ (MB.tensor.mapComp (𝟙 x ×ₘ f) (𝟙 x ×ₘ g)).hom =
        MB.tensor.map₂ (f := 𝟙 x ×ₘ (f ≫ g)) (g := (𝟙 x ≫ 𝟙 x) ×ₘ (f ≫ g))
            (ℓ ×ₘ 𝟙 (f ≫ g)) ≫
          MB.tensor.map₂ (𝟙 ((𝟙 x ≫ 𝟙 x) ×ₘ (f ≫ g))) ≫
            (MB.tensor.mapComp (𝟙 x ×ₘ f) (𝟙 x ×ₘ g)).hom
      simp only [ℓ, unitors_inv_equal]
      erw [PrelaxFunctor.map₂_id, Category.id_comp]
    change (β.hom.naturality ((f ≫ g) ×ₘ 𝟙 x : (p, x) ⟶ (r, x))).hom ≫
        β.hom.app (p, x) ◁ (((ModuleTwoCategory.regular MB).actBy x).mapComp f g).hom = _
    rw [e]
    exact key

end FarTopology.Fusion

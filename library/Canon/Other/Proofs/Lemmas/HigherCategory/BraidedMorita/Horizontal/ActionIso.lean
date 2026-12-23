import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition

/-!
# Acting on paired objects through one factor

For a balanced functor on which pairs act componentwise, acting on a paired object through the
image of one of the two algebras is acting on the corresponding component.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon.ComponentwiseBalancedFunctor

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (R : ComponentwiseBalancedFunctor γ γ' M N Z) (m : M.carrier) (x : N.carrier)

/-- The first algebra acts on a paired object through its action on the first component. -/
noncomputable def inclLeftActionIso :
    inclLeft C₁.carrier C₂.carrier ⋙ γ.proj ⋙
        (MonoidalLeftAction.curriedAction X.carrier Z.carrier).flip.obj
          ((R.toFunctor.obj m).obj x) ≅
      (MonoidalLeftAction.curriedAction C₁.carrier M.carrier).flip.obj m ⋙
        R.toFunctor.flip.obj x :=
  NatIso.ofComponents (fun c ↦ R.leftIso (c, 𝟙_ C₂.carrier) m x ≪≫
      (R.toFunctor.obj _).mapIso (λₗ x)) fun {c c'} f ↦ by
    change γ.proj.map (f ×ₘ 𝟙 (𝟙_ C₂.carrier)) ⊵ₗ (R.toFunctor.obj m).obj x ≫
        (R.leftIso (c', 𝟙_ C₂.carrier) m x).hom ≫ (R.toFunctor.obj (c' ⊙ₗ m)).map (λₗ x).hom =
      ((R.leftIso (c, 𝟙_ C₂.carrier) m x).hom ≫ (R.toFunctor.obj (c ⊙ₗ m)).map (λₗ x).hom) ≫
        (R.toFunctor.map (f ⊵ₗ m)).app x
    have h := R.leftIso_naturality (f ×ₘ 𝟙 (𝟙_ C₂.carrier) :
      (c, 𝟙_ C₂.carrier) ⟶ (c', 𝟙_ C₂.carrier)) (𝟙 m) (𝟙 x)
    simp at h
    rw [reassoc_of% h, Category.assoc]
    simp

/-- The second algebra acts on a paired object through its action on the second component. -/
noncomputable def inclRightActionIso :
    inclRight C₁.carrier C₂.carrier ⋙ γ.proj ⋙
        (MonoidalLeftAction.curriedAction X.carrier Z.carrier).flip.obj
          ((R.toFunctor.obj m).obj x) ≅
      (MonoidalLeftAction.curriedAction C₂.carrier N.carrier).flip.obj x ⋙ R.toFunctor.obj m :=
  NatIso.ofComponents (fun d ↦ R.leftIso (𝟙_ C₁.carrier, d) m x ≪≫
      (R.toFunctor.mapIso (λₗ m)).app _) fun {d d'} f ↦ by
    change γ.proj.map (𝟙 (𝟙_ C₁.carrier) ×ₘ f) ⊵ₗ (R.toFunctor.obj m).obj x ≫
        (R.leftIso (𝟙_ C₁.carrier, d') m x).hom ≫ (R.toFunctor.map (λₗ m).hom).app (d' ⊙ₗ x) =
      ((R.leftIso (𝟙_ C₁.carrier, d) m x).hom ≫ (R.toFunctor.map (λₗ m).hom).app (d ⊙ₗ x)) ≫
        (R.toFunctor.obj m).map (f ⊵ₗ x)
    have h := R.leftIso_naturality (𝟙 (𝟙_ C₁.carrier) ×ₘ f :
      (𝟙_ C₁.carrier, d) ⟶ (𝟙_ C₁.carrier, d')) (𝟙 m) (𝟙 x)
    simp at h
    rw [reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- The second target algebra acts on a paired object through its action on the second
component. -/
noncomputable def inclRightActionLeftIso :
    inclRight D₁.carrier D₂.carrier ⋙ γ'.proj ⋙
        MonoidalRightAction.actionLeft Y.carrier ((R.toFunctor.obj m).obj x) ≅
      MonoidalRightAction.actionLeft D₂.carrier x ⋙ R.toFunctor.obj m :=
  NatIso.ofComponents (fun d ↦ R.rightIso m x (𝟙_ D₁.carrier, d) ≪≫
      (R.toFunctor.mapIso (MonoidalRightAction.actionUnitIso m)).app _) fun {d d'} f ↦ by
    change (R.toFunctor.obj m).obj x ⊴ᵣ γ'.proj.map (𝟙 (𝟙_ D₁.carrier) ×ₘ f) ≫
        (R.rightIso m x (𝟙_ D₁.carrier, d')).hom ≫
          (R.toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app (x ⊙ᵣ d') =
      ((R.rightIso m x (𝟙_ D₁.carrier, d)).hom ≫
          (R.toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app (x ⊙ᵣ d)) ≫
        (R.toFunctor.obj m).map (x ⊴ᵣ f)
    have h := R.rightIso_naturality (𝟙 m) (𝟙 x) (𝟙 (𝟙_ D₁.carrier) ×ₘ f :
      (𝟙_ D₁.carrier, d) ⟶ (𝟙_ D₁.carrier, d'))
    simp at h
    rw [reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- The first target algebra acts on a paired object through its action on the first component. -/
noncomputable def inclLeftActionLeftIso :
    inclLeft D₁.carrier D₂.carrier ⋙ γ'.proj ⋙
        MonoidalRightAction.actionLeft Y.carrier ((R.toFunctor.obj m).obj x) ≅
      MonoidalRightAction.actionLeft D₁.carrier m ⋙ R.toFunctor.flip.obj x :=
  NatIso.ofComponents (fun d ↦ R.rightIso m x (d, 𝟙_ D₂.carrier) ≪≫
      (R.toFunctor.obj _).mapIso (MonoidalRightAction.actionUnitIso x)) fun {d d'} f ↦ by
    change (R.toFunctor.obj m).obj x ⊴ᵣ γ'.proj.map (f ×ₘ 𝟙 (𝟙_ D₂.carrier)) ≫
        (R.rightIso m x (d', 𝟙_ D₂.carrier)).hom ≫
          (R.toFunctor.obj (m ⊙ᵣ d')).map (MonoidalRightAction.actionUnitIso x).hom =
      ((R.rightIso m x (d, 𝟙_ D₂.carrier)).hom ≫
          (R.toFunctor.obj (m ⊙ᵣ d)).map (MonoidalRightAction.actionUnitIso x).hom) ≫
        (R.toFunctor.map (m ⊴ᵣ f)).app x
    have h := R.rightIso_naturality (𝟙 m) (𝟙 x) (f ×ₘ 𝟙 (𝟙_ D₂.carrier) :
      (d, 𝟙_ D₂.carrier) ⟶ (d', 𝟙_ D₂.carrier))
    simp at h
    rw [reassoc_of% h, Category.assoc]
    simp

end Canon.ComponentwiseBalancedFunctor

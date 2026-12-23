import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor

/-!
# Horizontal composition of centred bimodules

For centred bimodules `M` from `C₁` to `D₁` and `N` from `C₂` to `D₂`, the horizontal composite is
the balanced Deligne–Kelly product of `M` and `N` over the middle braided category, as a centred
bimodule from a composite of `C₁` and `C₂` to a composite of `D₁` and `D₂`: pairs act
componentwise.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k]

namespace CenteredBimodule

variable {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}

/-- The target of a centred bimodule gives a right action of the second braided category. -/
@[instance_reducible]
noncomputable def outerRightAction (M : CenteredBimodule C D) :
    MonoidalRightAction B.carrier M.carrier :=
  restrictRightAction D.rightFunctor M.carrier

/-- The source of a centred bimodule gives a left action of the first braided category. -/
@[instance_reducible]
noncomputable def outerLeftAction (M : CenteredBimodule C D) :
    MonoidalLeftAction A.carrier M.carrier :=
  restrictLeftAction C.leftFunctor M.carrier

end CenteredBimodule

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}

/-- A balanced functor out of `M` and `N` over the middle braided category to `Z` on which pairs
act from the left componentwise: on `M` and `N` by their factors, and on `Z` through the monoidal
functor of the composite, by natural comparisons compatible with tensor products and units, with
the balancing and with the middle isomorphism of the composite, so that the componentwise action
descends to the composite.


-/
structure LeftComponentwiseBalancedFunctor (γ : CentralAlgebraComposition C₁ C₂ X)
    (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂) (Z : CenteredBimodule X Y)
    extends BalancedFunctor k A₂.carrier M.carrier N.carrier Z.carrier where
  /-- A pair acts from the left componentwise. -/
  leftIso (p : C₁.carrier × C₂.carrier) (m : M.carrier) (n : N.carrier) :
    γ.proj.obj p ⊙ₗ (toFunctor.obj m).obj n ≅ (toFunctor.obj (p.1 ⊙ₗ m)).obj (p.2 ⊙ₗ n)
  leftIso_naturality {p p' : C₁.carrier × C₂.carrier} (f : p ⟶ p') {m m' : M.carrier}
      (g : m ⟶ m') {n n' : N.carrier} (h : n ⟶ n') :
    (γ.proj.map f ⊙ₗₘ ((toFunctor.map g).app n ≫ (toFunctor.obj m').map h)) ≫
        (leftIso p' m' n').hom =
      (leftIso p m n).hom ≫ (toFunctor.map (f.1 ⊙ₗₘ g)).app _ ≫
        (toFunctor.obj _).map (f.2 ⊙ₗₘ h)
  leftIso_assoc (p p' : C₁.carrier × C₂.carrier) (m : M.carrier) (n : N.carrier) :
    (leftIso (p ⊗ p') m n).hom ≫
        (toFunctor.map (MonoidalLeftAction.actionAssocIso p.1 p'.1 m).hom).app _ ≫
          (toFunctor.obj _).map (MonoidalLeftAction.actionAssocIso p.2 p'.2 n).hom =
      δ γ.proj p p' ⊵ₗ _ ≫
        (MonoidalLeftAction.actionAssocIso (γ.proj.obj p) (γ.proj.obj p') _).hom ≫
          γ.proj.obj p ⊴ₗ (leftIso p' m n).hom ≫ (leftIso p _ _).hom
  leftIso_unit (m : M.carrier) (n : N.carrier) :
    (leftIso (𝟙_ _) m n).hom ≫
        (toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _ ≫
          (toFunctor.obj m).map (MonoidalLeftAction.actionUnitIso n).hom =
      η γ.proj ⊵ₗ _ ≫ (MonoidalLeftAction.actionUnitIso _).hom
  /-- The left action commutes with the balancing, through the half-braiding in `C₂`. -/
  leftIso_balance (p : C₁.carrier × C₂.carrier) (m : M.carrier) (a : A₂.carrier)
      (n : N.carrier) :
    γ.proj.obj p ⊴ₗ (balance m a n).hom ≫
        (leftIso p m ((C₂.central.left.obj a).1 ⊙ₗ n)).hom ≫
          (toFunctor.obj _).map ((MonoidalLeftAction.actionAssocIso _ _ n).inv ≫
            ((C₂.central.left.obj a).2.β p.2).inv ⊵ₗ n ≫
              (MonoidalLeftAction.actionAssocIso _ _ n).hom) =
      (leftIso p (m ⊙ᵣ (D₁.central.right.obj a).1) n).hom ≫
        (toFunctor.map (BimoduleCategory.middle k p.1 m (D₁.central.right.obj a).1).inv).app _ ≫
          (balance (p.1 ⊙ₗ m) a (p.2 ⊙ₗ n)).hom
  /-- The middle isomorphism of `X` acts by the centred structure of `M` and the balancing. -/
  leftIso_middle (a : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (leftIso ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
        (toFunctor.map (M.centeredRight.iso a m).hom).app _ ≫
          (toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso n).hom ≫ (balance m a n).hom =
      γ.middle.hom.app a ⊵ₗ _ ≫
        (leftIso (𝟙_ C₁.carrier, (C₂.central.left.obj a).1) m n).hom ≫
          (toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _

/-- A balanced functor out of `M` and `N` over the middle braided category to `Z` on which pairs
act componentwise on both sides, from the right through the monoidal functor of the composite of
`D₁` and `D₂` with the same compatibilities as from the left, the two actions commuting: the
universal such functor is the one by which the componentwise actions descend to the product.


-/
structure ComponentwiseBalancedFunctor (γ : CentralAlgebraComposition C₁ C₂ X)
    (γ' : CentralAlgebraComposition D₁ D₂ Y) (M : CenteredBimodule C₁ D₁)
    (N : CenteredBimodule C₂ D₂) (Z : CenteredBimodule X Y)
    extends LeftComponentwiseBalancedFunctor γ M N Z where
  /-- A pair acts from the right componentwise. -/
  rightIso (m : M.carrier) (n : N.carrier) (q : D₁.carrier × D₂.carrier) :
    (toFunctor.obj m).obj n ⊙ᵣ γ'.proj.obj q ≅ (toFunctor.obj (m ⊙ᵣ q.1)).obj (n ⊙ᵣ q.2)
  rightIso_naturality {m m' : M.carrier} (g : m ⟶ m') {n n' : N.carrier} (h : n ⟶ n')
      {q q' : D₁.carrier × D₂.carrier} (f : q ⟶ q') :
    (((toFunctor.map g).app n ≫ (toFunctor.obj m').map h) ⊙ᵣₘ γ'.proj.map f) ≫
        (rightIso m' n' q').hom =
      (rightIso m n q).hom ≫ (toFunctor.map (g ⊙ᵣₘ f.1)).app _ ≫
        (toFunctor.obj _).map (h ⊙ᵣₘ f.2)
  rightIso_assoc (m : M.carrier) (n : N.carrier) (q q' : D₁.carrier × D₂.carrier) :
    (rightIso m n (q ⊗ q')).hom ≫
        (toFunctor.map (MonoidalRightAction.actionAssocIso m q.1 q'.1).hom).app _ ≫
          (toFunctor.obj _).map (MonoidalRightAction.actionAssocIso n q.2 q'.2).hom =
      _ ⊴ᵣ δ γ'.proj q q' ≫
        (MonoidalRightAction.actionAssocIso _ (γ'.proj.obj q) (γ'.proj.obj q')).hom ≫
          (rightIso m n q).hom ⊵ᵣ γ'.proj.obj q' ≫ (rightIso _ _ q').hom
  rightIso_unit (m : M.carrier) (n : N.carrier) :
    (rightIso m n (𝟙_ _)).hom ≫
        (toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app _ ≫
          (toFunctor.obj m).map (MonoidalRightAction.actionUnitIso n).hom =
      _ ⊴ᵣ η γ'.proj ≫ (MonoidalRightAction.actionUnitIso _).hom
  /-- The right action commutes with the balancing, through the half-braiding in `D₁`. -/
  rightIso_balance (m : M.carrier) (a : A₂.carrier) (n : N.carrier)
      (q : D₁.carrier × D₂.carrier) :
    (balance m a n).hom ⊵ᵣ γ'.proj.obj q ≫
        (rightIso m ((C₂.central.left.obj a).1 ⊙ₗ n) q).hom ≫
          (toFunctor.obj _).map (BimoduleCategory.middle k (C₂.central.left.obj a).1 n q.2).hom =
      (rightIso (m ⊙ᵣ (D₁.central.right.obj a).1) n q).hom ≫
        (toFunctor.map ((MonoidalRightAction.actionAssocIso m _ _).inv ≫
          m ⊴ᵣ ((D₁.central.right.obj a).2.β q.1).hom ≫
            (MonoidalRightAction.actionAssocIso m _ _).hom)).app _ ≫
          (balance (m ⊙ᵣ q.1) a (n ⊙ᵣ q.2)).hom
  /-- The middle isomorphism of `Y` acts by the balancing and the centred structure of `N`. -/
  rightIso_middle (a : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    (rightIso m n ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)).hom ≫
        (toFunctor.obj _).map (MonoidalRightAction.actionUnitIso n).hom ≫
          (balance m a n).hom ≫ (toFunctor.obj m).map (N.centeredLeft.iso a n).hom =
      _ ⊴ᵣ γ'.middle.hom.app a ≫
        (rightIso m n (𝟙_ D₁.carrier, (D₂.central.left.obj a).1)).hom ≫
          (toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app _
  /-- The two componentwise actions commute. -/
  actions_commute (p : C₁.carrier × C₂.carrier) (m : M.carrier) (n : N.carrier)
      (q : D₁.carrier × D₂.carrier) :
    (leftIso p m n).hom ⊵ᵣ γ'.proj.obj q ≫ (rightIso _ _ q).hom ≫
        (toFunctor.map (BimoduleCategory.middle k p.1 m q.1).hom).app _ ≫
          (toFunctor.obj _).map (BimoduleCategory.middle k p.2 n q.2).hom =
      (BimoduleCategory.middle k (γ.proj.obj p) _ (γ'.proj.obj q)).hom ≫
        γ.proj.obj p ⊴ₗ (rightIso m n q).hom ≫ (leftIso p _ _).hom

/-- The horizontal composition of 2-morphisms: the data exhibiting `Z` as the horizontal composite
of centred bimodules `M : C₁ ⟶ D₁` and `N : C₂ ⟶ D₂`, relative to a composite `X` of `C₁` and `C₂`
and a composite `Y` of `D₁` and `D₂`: a balanced Deligne–Kelly product of `M` and `N` over the
middle braided category on which pairs act componentwise, compatibly with the middle isomorphisms
of the two composites, and with the outer centred structures. On pairs these laws fix the actions
and the centred structures of `Z` from those of `M` and `N`.
`CenteredBimodule.exists_horizontalComposition` shows that composable centred bimodules have such a
composite.


-/
structure HorizontalComposition (γ : CentralAlgebraComposition C₁ C₂ X)
    (γ' : CentralAlgebraComposition D₁ D₂ Y) (M : CenteredBimodule C₁ D₁)
    (N : CenteredBimodule C₂ D₂) (Z : CenteredBimodule X Y)
    extends ComponentwiseBalancedFunctor γ γ' M N Z where
  /-- It is the balanced Deligne–Kelly product. -/
  universal : toBalancedFunctor.IsBalancedDeligneKellyProduct
  /-- The centred structure for the first braided category is that of `M`. -/
  centeredLeft (a : A₁.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredLeft.iso a ((toFunctor.obj m).obj n)).hom ≫ _ ⊴ᵣ γ'.leftIso.hom.app a ≫
        (rightIso m n ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)).hom ≫
          (toFunctor.obj _).map (MonoidalRightAction.actionUnitIso n).hom =
      γ.leftIso.hom.app a ⊵ₗ _ ≫
        (leftIso ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (toFunctor.map (M.centeredLeft.iso a m).hom).app _ ≫
            (toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso n).hom
  /-- The centred structure for the reverse of the last braided category is that of `N`. -/
  centeredRight (e : A₃.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredRight.iso e ((toFunctor.obj m).obj n)).hom ≫ _ ⊴ᵣ γ'.rightIso.hom.app e ≫
        (rightIso m n (𝟙_ D₁.carrier, (D₂.central.right.obj e).1)).hom ≫
          (toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app _ =
      γ.rightIso.hom.app e ⊵ₗ _ ≫
        (leftIso (𝟙_ C₁.carrier, (C₂.central.right.obj e).1) m n).hom ≫
          (toFunctor.obj _).map (N.centeredRight.iso e n).hom ≫
            (toFunctor.map (MonoidalLeftAction.actionUnitIso m).hom).app _

end Canon

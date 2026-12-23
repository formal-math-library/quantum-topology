/-
The balanced functor of pairs of bimodule endofunctors.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentreComponents
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProductCompat

/-!
# The balanced functor `(x, y) ↦ x ⊠ y` of endofunctor categories

* `TensorCat.FinBimodCat.Composite.endBalancedFunctor`: for a composite `P` of `M` and `N`, the
  functor of induced endofunctors with its balancing over the centre of the middle category.
* `TensorCat.FinBimodCat.Composite.braid_right_app`,
  `TensorCat.FinBimodCat.Composite.braid_left_app`: the morphisms through which the balancing is
  compatible with composition, in components.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open DrinfeldCenter (linearMonoidalCat)

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  CentralBimodule.leftAction CentralBimodule.rightAction

open Functor.LaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

section Auxiliary

variable {Q : FinBimodCat k A B}

/-- An isomorphism of endofunctors, at an object, from the component of its inverse. -/
private theorem endCat_hom_app_eq {X Y : Q.endCat} (e : X ≅ Y) (m : Q.carrier)
    {u : ((endCat.toHom Q).obj X).toFunctor.obj m ⟶ ((endCat.toHom Q).obj Y).toFunctor.obj m}
    {v : ((endCat.toHom Q).obj Y).toFunctor.obj m ⟶ ((endCat.toHom Q).obj X).toFunctor.obj m}
    (hv : ((endCat.toHom Q).map e.inv).1.app m = v) (h : v ≫ u = 𝟙 _) :
    ((endCat.toHom Q).map e.hom).1.app m = u := by
  have he : ((endCat.toHom Q).map e.hom).1.app m ≫ ((endCat.toHom Q).map e.inv).1.app m = 𝟙 _ :=
    congrArg (fun t => ((endCat.toHom Q).map t).1.app m) e.hom_inv_id
  rw [← Category.comp_id (((endCat.toHom Q).map e.hom).1.app m), ← h, ← hv, reassoc_of% he]

/-- The commutation of two central objects acting from the right, behind a unit. -/
def rightTensorTranslate (Q : FinBimodCat k A B) {d d' : B.carrier} (σ : d ⊗ d' ≅ d' ⊗ d)
    (m : Q.carrier) :
    (𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ (d ⊗ d') ⟶
      (𝟙_ A.carrier ⊙ₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ d')) ⊙ᵣ d :=
  ((λ_ (𝟙_ A.carrier)).inv ⊵ₗ m) ⊵ᵣ (d ⊗ d') ≫
    ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : Q.carrier) ⊴ᵣ σ.hom ≫
      (αᵣ ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : Q.carrier) d' d).hom ≫
        ((αₗ (𝟙_ A.carrier) (𝟙_ A.carrier) m).hom ⊵ᵣ d') ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso (𝟙_ A.carrier) (𝟙_ A.carrier ⊙ₗ m : Q.carrier)
            d').hom ⊵ᵣ d

/-- The right translation of a tensor product, followed by the unitors, is the exchange `σ` of the
two factors. -/
private theorem rightTensorTranslate_unitor {d d' : B.carrier} (σ : d ⊗ d' ≅ d' ⊗ d)
    (m : Q.carrier) :
    rightTensorTranslate Q σ m ≫
        (λₗ ((𝟙_ A.carrier ⊙ₗ m : Q.carrier) ⊙ᵣ d')).hom ⊵ᵣ d ≫
          ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') ⊵ᵣ d =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (d ⊗ d') ≫ m ⊴ᵣ σ.hom ≫
        (αᵣ m d' d).hom := by
  have hl : (λₗ ((𝟙_ A.carrier ⊙ₗ m : Q.carrier) ⊙ᵣ d')).hom =
      (BimoduleCategory.middleAssocIso (𝟙_ A.carrier) (𝟙_ A.carrier ⊙ₗ m : Q.carrier) d').inv ≫
        (λₗ (𝟙_ A.carrier ⊙ₗ m : Q.carrier)).hom ⊵ᵣ d' := by
    rw [← BimoduleCategory.triangle_left, Iso.inv_hom_id_assoc]
  have n : ∀ {p q r : Q.carrier} (f : p ⟶ q) (g : (q ⊙ᵣ d' : Q.carrier) ⊙ᵣ d ⟶ r),
      (αᵣ p d' d).hom ≫ (f ⊵ᵣ d') ⊵ᵣ d ≫ g =
        f ⊵ᵣ (d' ⊗ d) ≫ (αᵣ q d' d).hom ≫ g := by
    intros; simp
  have hα : (αₗ (𝟙_ A.carrier) (𝟙_ A.carrier) m).hom ≫ (λₗ (𝟙_ A.carrier ⊙ₗ m)).hom =
      (λ_ (𝟙_ A.carrier)).hom ⊵ₗ m := (MonoidalLeftAction.leftUnitor_actionHom _ _).symm
  simp only [rightTensorTranslate, hl, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.hom_inv_actionHomLeft_assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc (z := d),
    ← MonoidalRightAction.comp_actionHomLeft (z := d'), hα,
    ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
    ← Category.comp_id ((((λ_ (𝟙_ A.carrier)).hom ⊵ₗ m ≫
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom) ⊵ᵣ d') ⊵ᵣ d), n, Category.comp_id,
    MonoidalRightAction.action_exchange_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    MonoidalLeftAction.inv_hom_actionHomLeft_assoc]

/-- The tensorator of the translations, followed by the left unitor, reduces to the associator and
the exchange. -/
private theorem tensorator_comp_translate {d d' : B.carrier} (σ : d ⊗ d' ≅ d' ⊗ d)
    (m : Q.carrier) :
    (((BimoduleCategory.middleAssocIso (𝟙_ A.carrier) (𝟙_ A.carrier ⊙ₗ m : Q.carrier) d').inv ⊵ᵣ
          d ≫
        ((αₗ (𝟙_ A.carrier) (𝟙_ A.carrier) m).inv ⊵ᵣ d') ⊵ᵣ d ≫
          (αᵣ ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : Q.carrier) d' d).inv ≫
            ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : Q.carrier) ⊴ᵣ σ.inv) ≫
      ((λ_ (𝟙_ A.carrier)).hom ⊵ₗ m) ⊵ᵣ (d ⊗ d')) ≫
        rightTensorTranslate Q σ m = 𝟙 _ := by
  have e : ∀ {r : Q.carrier}
      (g : ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊙ₗ m : Q.carrier) ⊙ᵣ (d ⊗ d') ⟶ r),
      ((λ_ (𝟙_ A.carrier)).hom ⊵ₗ m) ⊵ᵣ (d ⊗ d') ≫
        ((λ_ (𝟙_ A.carrier)).inv ⊵ₗ m) ⊵ᵣ (d ⊗ d') ≫ g = g := fun g => by
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalLeftAction.hom_inv_actionHomLeft,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  simp only [rightTensorTranslate, Category.assoc]
  rw [e, MonoidalRightAction.actionHomRight_inv_hom_assoc, Iso.inv_hom_id_assoc]
  simp [← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalRightAction.comp_actionHomLeft]

/-- The square comparing the left tensorator with the associator of the left action. -/
private theorem tensorator_left_square (a a' : A.carrier) (z : Q.carrier) :
    ((αₗ a a' z).hom ≫ a ⊴ₗ (ρᵣ (a' ⊙ₗ z)).inv ≫
        (ρᵣ (a ⊙ₗ ((a' ⊙ₗ z) ⊙ᵣ 𝟙_ B.carrier))).inv) ≫
      ((BimoduleCategory.middleAssocIso a (a' ⊙ₗ z : Q.carrier) (𝟙_ B.carrier)).inv ⊵ᵣ
          𝟙_ B.carrier ≫
        ((αₗ a a' z).inv ⊵ᵣ 𝟙_ B.carrier) ⊵ᵣ 𝟙_ B.carrier ≫
          (αᵣ ((a ⊗ a') ⊙ₗ z : Q.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).inv ≫
            ((a ⊗ a') ⊙ₗ z : Q.carrier) ⊴ᵣ
              ((ρ_ (𝟙_ B.carrier)).hom ≫ (λ_ (𝟙_ B.carrier)).inv)) ≫
        ((a ⊗ a') ⊙ₗ z : Q.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).hom =
      (ρᵣ ((a ⊗ a') ⊙ₗ z : Q.carrier)).inv := by
  have hm : ∀ {r : Q.carrier} (g : (a ⊙ₗ (a' ⊙ₗ z)) ⊙ᵣ 𝟙_ B.carrier ⟶ r),
      a ⊴ₗ (ρᵣ (a' ⊙ₗ z)).inv ≫
        (BimoduleCategory.middleAssocIso a (a' ⊙ₗ z : Q.carrier) (𝟙_ B.carrier)).inv ≫ g =
      (ρᵣ (a ⊙ₗ (a' ⊙ₗ z))).inv ≫ g := by
    intro r g
    have h := BimoduleCategory.triangle_right (C := A.carrier) (D := B.carrier)
      (M := (Q.carrier : Type v)) a (a' ⊙ₗ z : Q.carrier)
    rw [← cancel_epi (ρᵣ (a ⊙ₗ (a' ⊙ₗ z) : Q.carrier) :
      (a ⊙ₗ a' ⊙ₗ z) ⊙ᵣ 𝟙_ B.carrier ≅ _).hom, Iso.hom_inv_id_assoc, ← h]
    simp
  have hx : ((a ⊗ a') ⊙ₗ z : Q.carrier) ⊴ᵣ (λ_ (𝟙_ B.carrier)).inv ≫
      (αᵣ ((a ⊗ a') ⊙ₗ z : Q.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).hom ≫
        (ρᵣ (((a ⊗ a') ⊙ₗ z : Q.carrier) ⊙ᵣ 𝟙_ B.carrier)).hom = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHom_rightUnitor,
      ← MonoidalRightAction.actionHomRight_comp]
    simp [unitors_inv_equal]
  simp [hm, unitors_equal, hx]

/-- Whiskering by an identity on both sides changes nothing. -/
private theorem id_whisker_comp {a : A.carrier} (m : Q.carrier) (d : B.carrier) {r : Q.carrier}
    (g : (a ⊙ₗ m : Q.carrier) ⊙ᵣ d ⟶ r) : (𝟙 a ⊵ₗ m) ⊵ᵣ d ≫ g = g := by
  simp

/-- The image of an isomorphism followed by the image of its inverse is the identity. -/
private theorem map_map_eq_id (G : Q ⟶ Q) {p q : Q.carrier} {e : p ⟶ q} {u : q ⟶ p}
    (h : e ≫ u = 𝟙 p) :
    (𝟙 (G.toFunctor.obj p) ≫ G.toFunctor.map (𝟙 p ≫ e)) ≫ G.toFunctor.map u = 𝟙 _ := by
  rw [Category.id_comp, Category.id_comp, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]

/-- The two one-sided whiskerings combine into the action on a pair of morphisms. -/
private theorem whisker_id_comp {a a' : A.carrier} (g : a ⟶ a') {p q : Q.carrier} (h : p ⟶ q) :
    ((g ⊵ₗ p) ⊵ᵣ 𝟙_ B.carrier ≫ (a' ⊙ₗ p : Q.carrier) ⊴ᵣ 𝟙 (𝟙_ B.carrier)) ≫
        (a' ⊴ₗ h) ⊵ᵣ 𝟙_ B.carrier = (g ⊙ₗₘ h) ⊵ᵣ 𝟙_ B.carrier := by
  simp [MonoidalLeftAction.actionHom_def]

/-- An equation against the inverse of an isomorphism of endofunctors gives one against its map. -/
private theorem leftTensor_aux {X Y : Q.endCat} {e : X ≅ Y} {m : Q.carrier} {p : Q.carrier}
    {r : p ⟶ ((endCat.toHom Q).obj X).toFunctor.obj m}
    {t : p ⟶ ((endCat.toHom Q).obj Y).toFunctor.obj m}
    {v : ((endCat.toHom Q).obj Y).toFunctor.obj m ⟶ ((endCat.toHom Q).obj X).toFunctor.obj m}
    (hv : ((endCat.toHom Q).map e.inv).1.app m = v) (h : t ≫ v = r) :
    r ≫ ((endCat.toHom Q).map e.hom).1.app m = t := by
  have he : ((endCat.toHom Q).map e.inv).1.app m ≫ ((endCat.toHom Q).map e.hom).1.app m = 𝟙 _ :=
    congrArg (fun t => ((endCat.toHom Q).map t).1.app m) e.inv_hom_id
  rw [← h, ← hv, Category.assoc, he, Category.comp_id]

/-- Two leading identities can be dropped from a composite. -/
private theorem id_id_comp {p q : Q.carrier} (f : p ⟶ q) : 𝟙 p ≫ 𝟙 p ≫ f = f := by
  simp

/-- The unit constraint of the translations followed by its unitors is the identity. -/
private theorem unit_comp_id (m : Q.carrier) :
    (((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).inv ≫
          (ρᵣ (𝟙_ A.carrier ⊙ₗ m : Q.carrier) : (𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ 𝟙_ B.carrier ≅ _).inv) ≫
        (𝟙 (𝟙_ A.carrier) ⊵ₗ m) ⊵ᵣ 𝟙_ B.carrier ≫
          (𝟙_ A.carrier ⊙ₗ m : Q.carrier) ⊴ᵣ 𝟙 (𝟙_ B.carrier)) ≫
      (ρᵣ (𝟙_ A.carrier ⊙ₗ m : Q.carrier)).hom ≫ (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom = 𝟙 m := by
  simp

end Auxiliary

/-- The functor of induced endofunctors, balanced over the centre of the middle category. -/
def endBalancedFunctor (h : IsRightExactBilinear k c.endProdFunctor) :
    BalancedFunctor k (linearMonoidalCat k B.carrier) M.endBimodule.carrier
      N.endBimodule.carrier P.endBimodule.carrier where
  functor := c.endProdFunctor
  isRightExactBilinear := h
  balancing x b y := (mopFunctor (EndMonoidal P)).mapIso (c.endBalancing x.unmop b y.unmop)
  balancing_naturality {x x' b b' y y'} f g g' := by
    change (mopFunctor (EndMonoidal P)).map (c.endProdMap (f ⊙ᵣₘ g).unmop (𝟙 _)) ≫
      (mopFunctor (EndMonoidal P)).map (c.endProdMap (𝟙 _) g'.unmop) ≫ _ = _
    refine congrArg (mopFunctor (EndMonoidal P)).map
      (c.endBalancing_naturality f.unmop g g'.unmop _ (fun m => ?_) _ (fun n => ?_))
    · change f.unmop.1.app ((𝟙_ A.carrier ⊙ₗ m : M.carrier) ⊙ᵣ b.1) ≫ x'.unmop.toFunctor.map
        (((endCat.toHom M).map ((DrinfeldCenter.forget _).map (M.endCentreFunctor.map
          (Prod.mkHom (𝟙 (𝟙_ (DrinfeldCenter A.carrier))) g)))).1.app m) = _
      erw [endCentreFunctor_map_app]
      exact congrArg (fun t => f.unmop.1.app ((𝟙_ A.carrier ⊙ₗ m : M.carrier) ⊙ᵣ b.1) ≫
        x'.unmop.toFunctor.map t) (id_whisker_comp m b.1 _)
    · change ((endCat.toHom N).map ((DrinfeldCenter.forget _).map (N.endCentreFunctor.map
          (Prod.mkHom g (𝟙 (𝟙_ (DrinfeldCenter C.carrier))))))).1.app (y.unmop.toFunctor.obj n) ≫
        (b'.1 ⊴ₗ g'.unmop.1.app n) ⊵ᵣ 𝟙_ C.carrier = _
      erw [endCentreFunctor_map_app]
      exact whisker_id_comp g.f (g'.unmop.1.app n)
  pentagon x b b' y := by
    refine congrArg (mopFunctor (EndMonoidal P)).map
      (c.endBalancing_pentagon x.unmop y.unmop b b' (rightTensorTranslate M (b.2.β b'.1))
        (rightTensorTranslate_unitor (b.2.β b'.1)) _ (fun m => ?_) _ (fun n => ?_))
    · refine endCat_hom_app_eq _ m
        (v := 𝟙 _ ≫ x.unmop.toFunctor.map (𝟙 _ ≫ ((endCat.toHom M).map
          ((DrinfeldCenter.forget _).map
          (μ M.endCentreFunctor (𝟙_ _, b) (𝟙_ _, b') ≫ M.endCentreFunctor.map (Prod.mkHom
            (λ_ (𝟙_ (DrinfeldCenter A.carrier))).hom (𝟙 (b ⊗ b')))))).1.app m)) ?_ ?_
      · rfl
      · refine map_map_eq_id x.unmop (Eq.trans (congrArg (· ≫ _) (congrArg₂ (· ≫ ·)
          (μ_endCentreFunctor_app ..) ((endCentreFunctor_map_app ..).trans ?_)))
            (tensorator_comp_translate (b.2.β b'.1) m))
        exact (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_id _ _)).trans
          (Category.comp_id _)
    · let := CentralBimodule.leftAction N.endBimodule
      refine leftTensor_aux (Q := N) (e := (αₗ b b' y :
        (b ⊗ b') ⊙ₗ y ≅ b ⊙ₗ b' ⊙ₗ y)) (v := 𝟙 _ ≫ 𝟙 _ ≫ ((endCat.toHom N).map
        ((DrinfeldCenter.forget _).map (μ N.endCentreFunctor (b, 𝟙_ _) (b', 𝟙_ _) ≫
          N.endCentreFunctor.map (Prod.mkHom (𝟙 (b ⊗ b'))
            (λ_ (𝟙_ (DrinfeldCenter C.carrier))).hom)))).1.app (y.unmop.toFunctor.obj n)) ?_ ?_
      · rfl
      refine Eq.trans ?_ (tensorator_left_square b.1 b'.1 (y.unmop.toFunctor.obj n))
      refine congrArg _ ((id_id_comp _).trans (congrArg₂ (· ≫ ·)
        (μ_endCentreFunctor_app ..) ((endCentreFunctor_map_app ..).trans ?_)))
      exact id_whisker_comp _ _ _
  triangle x y := by
    refine congrArg (mopFunctor (EndMonoidal P)).map
      (c.endBalancing_triangle x.unmop y.unmop _ (fun m => ?_) _ (fun n => ?_))
    · refine endCat_hom_app_eq _ m (v := 𝟙 _ ≫ x.unmop.toFunctor.map (𝟙 _ ≫
        ((endCat.toHom M).map ((DrinfeldCenter.forget _).map (ε M.endCentreFunctor ≫
          M.endCentreFunctor.map (X := 𝟙_ _) (Y := 𝟙_ _) (Prod.mkHom
            (𝟙 (𝟙_ (DrinfeldCenter A.carrier))) (𝟙 (𝟙_ (DrinfeldCenter B.carrier))))))).1.app m))
        ?_ ?_
      · rfl
      · refine map_map_eq_id x.unmop (Eq.trans (congrArg (· ≫ _) (congrArg₂ (· ≫ ·)
          (ε_endCentreFunctor_app ..) (endCentreFunctor_map_app ..))) ?_)
        exact unit_comp_id m
    · let := CentralBimodule.leftAction N.endBimodule
      refine endCat_hom_app_eq _ n (v := 𝟙 _ ≫ 𝟙 _ ≫ ((endCat.toHom N).map
        ((DrinfeldCenter.forget _).map (ε N.endCentreFunctor ≫
          N.endCentreFunctor.map (X := 𝟙_ _) (Y := 𝟙_ _) (Prod.mkHom
            (𝟙 (𝟙_ (DrinfeldCenter B.carrier))) (𝟙 (𝟙_ (DrinfeldCenter C.carrier))))))).1.app
              (y.unmop.toFunctor.obj n)) ?_ ?_
      · rfl
      · refine Eq.trans (congrArg (· ≫ _) ((id_id_comp _).trans (congrArg₂ (· ≫ ·)
          (ε_endCentreFunctor_app ..) (endCentreFunctor_map_app ..)))) ?_
        exact unit_comp_id (y.unmop.toFunctor.obj n)

/-- The commutation of a central object of the middle category with `x₂`, behind `x₁`. -/
theorem braid_right_app (x₁ x₂ : M.endCat) (b : DrinfeldCenter B.carrier) (m : M.carrier) :
    ((endCat.toHom M).map ((α_ x₁ ((DrinfeldCenter.forget M.endCat).obj
        (M.endCentreFunctor.obj (𝟙_ _, b))) x₂).hom ≫
      x₁ ◁ (DrinfeldCenter.halfBraiding (M.endCentreFunctor.obj (𝟙_ _, b)) x₂).hom ≫
        (α_ x₁ x₂ ((DrinfeldCenter.forget M.endCat).obj
          (M.endCentreFunctor.obj (𝟙_ _, b)))).inv)).1.app m =
      x₁.unmop.toFunctor.map (μₗ ((endCat.toHom M).obj x₂).toFunctor (𝟙_ A.carrier) m ⊵ᵣ b.1 ≫
        μᵣ ((endCat.toHom M).obj x₂).toFunctor (𝟙_ A.carrier ⊙ₗ m) b.1) := by
  refine Eq.trans ?_ (congrArg x₁.unmop.toFunctor.map
    (endCentreFunctor_halfBraiding_app M (𝟙_ (DrinfeldCenter A.carrier)) b x₂ m))
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The commutation of a central object of the middle category with `y₁`, in front of `y₂`. -/
theorem braid_left_app (y₁ y₂ : N.endCat) (b : DrinfeldCenter B.carrier) (n : N.carrier) :
    ((endCat.toHom N).map ((α_ ((DrinfeldCenter.forget N.endCat).obj
        (N.endCentreFunctor.obj (b, 𝟙_ _))) y₁ y₂).inv ≫
      (DrinfeldCenter.halfBraiding (N.endCentreFunctor.obj (b, 𝟙_ _)) y₁).hom ▷ y₂ ≫
        (α_ y₁ ((DrinfeldCenter.forget N.endCat).obj
          (N.endCentreFunctor.obj (b, 𝟙_ _))) y₂).hom)).1.app n =
      μₗ ((endCat.toHom N).obj y₁).toFunctor b.1 (y₂.unmop.toFunctor.obj n) ⊵ᵣ 𝟙_ C.carrier ≫
        μᵣ ((endCat.toHom N).obj y₁).toFunctor (b.1 ⊙ₗ y₂.unmop.toFunctor.obj n)
          (𝟙_ C.carrier) := by
  refine Eq.trans ?_
    (endCentreFunctor_halfBraiding_app N b (𝟙_ (DrinfeldCenter C.carrier)) y₁
      (y₂.unmop.toFunctor.obj n))
  exact (Category.id_comp _).trans (Category.comp_id _)

end TensorCat.FinBimodCat.Composite

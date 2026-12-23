/-
Morphisms between products of endofunctors, through internal Homs over the middle centre.
-/
import Canon.Lemmas.Ostrik.InternalHom
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndBalancedFunctor
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.TransformBijective

/-!
# Morphisms between products of endofunctors

* `TensorCat.FinBimodCat.isUniversalTranslate_ev`: an internal Hom over the centre of the middle
  category is a universal translate.
* `TensorCat.FinBimodCat.Composite.bijective_homMap_endBalancedFunctor`: morphisms
  `x ⊠ y ⟶ x' ⊠ y'` are morphisms `x ⟶ x' ⊙ᵣ [y, y']`.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory BalancedFunctor

open DrinfeldCenter (linearMonoidalCat)

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  CentralBimodule.leftAction CentralBimodule.rightAction

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C}

/-- The components of `leftTranslate`. -/
theorem Composite.leftTranslate_app (x : M ⟶ M) (b : Center B.carrier) (m : M.carrier) :
    (Composite.leftTranslate x b).1.app m =
      x.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b.1) ≫ δᵣ x.toFunctor m b.1 :=
  congrArg (fun t => x.toFunctor.map t ≫ δᵣ x.toFunctor m b.1) (Category.comp_id _)

/-- The components of `rightTranslate`. -/
theorem Composite.rightTranslate_app (b : Center B.carrier) (y : N ⟶ N) (n : N.carrier) :
    (Composite.rightTranslate b y).1.app n = (ρᵣ (b.1 ⊙ₗ y.toFunctor.obj n)).inv :=
  Category.id_comp _

/-- The comparison with left translation by a central object is an isomorphism. -/
instance Composite.isIso_leftTranslate (x : M ⟶ M) (b : Center B.carrier) :
    IsIso (Composite.leftTranslate x b) :=
  (Bicategory.whiskerRightIso
      (Bicategory.whiskerRightIso M.actCenterUnitIso.symm (M.actCenterRightObj b) ≪≫
        Bicategory.leftUnitor (M.actCenterRightObj b)) x ≪≫
    M.actCenterRightBraidIso b x).isIso_hom

/-- The comparison with right translation by a central object is an isomorphism. -/
instance Composite.isIso_rightTranslate (b : Center B.carrier) (y : N ⟶ N) :
    IsIso (Composite.rightTranslate b y) :=
  (Bicategory.whiskerLeftIso y ((Bicategory.rightUnitor (N.actCenterObj b)).symm ≪≫
    Bicategory.whiskerLeftIso (N.actCenterObj b) N.actCenterRightUnitIso)).isIso_hom

/-- Whiskering by a morphism of central objects moves past the unit of the outer action. -/
private theorem whisker_unit_aux {a a' : B.carrier} (f : a ⟶ a') (z : N.carrier) {r : N.carrier}
    (g : (a' ⊙ₗ z : N.carrier) ⊙ᵣ 𝟙_ C.carrier ⟶ r) :
    f ⊵ₗ z ≫ (ρᵣ (a' ⊙ₗ z)).inv ≫ g =
      (ρᵣ (a ⊙ₗ z : N.carrier) : (a ⊙ₗ z) ⊙ᵣ 𝟙_ C.carrier ≅ _).inv ≫
        ((f ⊵ₗ z) ⊵ᵣ 𝟙_ C.carrier ≫ (a' ⊙ₗ z : N.carrier) ⊴ᵣ 𝟙 (𝟙_ C.carrier)) ≫ g := by
  simp

/-- An internal Hom over the centre of `B` is a universal translate. -/
theorem isUniversalTranslate_ev {y y' : N.endBimodule.carrier}
    (u : InternalHom (linearMonoidalCat k B.carrier) y y') :
    IsUniversalTranslate (J := u.obj)
      (Composite.rightTranslate u.obj y.unmop ≫ (endCat.toHom N).map u.ev) := by
  intro (Y : linearMonoidalCat k B.carrier) t
  let i := @asIso _ _ _ _ (Composite.rightTranslate Y y.unmop)
    (Composite.isIso_rightTranslate Y y.unmop)
  let t' : Y ⊙ₗ y ⟶ y' := (mopFunctor (EndMonoidal N)).map (i.inv ≫ t)
  have ht : ∀ n, (Composite.rightTranslate Y y.unmop).1.app n ≫
      ((endCat.toHom N).map t').1.app n = t.1.app n := fun n =>
    congrArg (fun s => s.1.app n) (i.hom_inv_id_assoc t)
  have hw : ∀ (φ : Y ⟶ u.obj) (n : N.carrier),
      φ.f ⊵ₗ y.unmop.toFunctor.obj n ≫
          (Composite.rightTranslate u.obj y.unmop ≫ (endCat.toHom N).map u.ev).1.app n =
        (Composite.rightTranslate Y y.unmop).1.app n ≫
          ((endCat.toHom N).map (φ ⊵ₗ y ≫ u.ev)).1.app n := by
    intro φ n
    refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Composite.rightTranslate_app _ _ _))).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (Composite.rightTranslate_app _ _ _)).symm)
    refine (whisker_unit_aux φ.f _ _).trans (congrArg (_ ≫ ·) ?_)
    exact congrArg (· ≫ _) (endCentreFunctor_map_app N φ (𝟙 (𝟙_ (DrinfeldCenter C.carrier)))
      (y.unmop.toFunctor.obj n)).symm
  refine ⟨u.homEquiv Y t', fun n => ?_, fun (φ : Y ⟶ u.obj) hφ => u.hom_ext_ev ?_⟩
  · exact (hw _ n).trans ((congrArg (fun s => _ ≫ ((endCat.toHom N).map s).1.app n)
      (u.homEquiv_actionHomLeft_comp_ev t')).trans (ht n))
  · refine Eq.trans ?_ (u.homEquiv_actionHomLeft_comp_ev t').symm
    have : (endCat.toHom N).map (φ ⊵ₗ y ≫ u.ev) = (endCat.toHom N).map t' := by
      refine (cancel_epi i.hom).1 ?_
      exact BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n =>
        ((hw φ n).symm.trans (hφ n)).trans (ht n).symm))
    exact congrArg (mopFunctor (EndMonoidal N)).map this

/-- Cancelling the isomorphisms in the components of a morphism of products. -/
private theorem homMap_aux {D : Type*} [Category D] {E₁ E₂ E₃ E₄ X₁ X₂ Y₁ Y₂ Y₃ Z : D}
    (e : E₁ ≅ X₁) (i : E₂ ≅ X₂) (j : E₃ ≅ Y₃) (e' : E₄ ≅ Z) {p₁ : X₁ ⟶ X₂} {i₁ : X₂ ⟶ X₂}
    {p₂ : X₂ ⟶ Y₁} {b : Y₁ ⟶ Y₂} {r : Y₂ ⟶ Y₃} {i₂ : Y₃ ⟶ Y₃} {p₃ : Y₃ ⟶ Z}
    {p : X₁ ⟶ Y₁} {q : Y₂ ⟶ Z} (h₁ : i₁ = 𝟙 X₂) (h₂ : i₂ = 𝟙 Y₃) (hp : p₁ ≫ p₂ = p)
    (hq : r ≫ p₃ = q) :
    e.inv ≫ ((e.hom ≫ p₁ ≫ i₁ ≫ i.inv) ≫ (i.hom ≫ p₂ ≫ b ≫ r ≫ j.inv) ≫
      (j.hom ≫ i₂ ≫ p₃ ≫ e'.inv)) ≫ e'.hom = p ≫ b ≫ q := by
  subst h₁ h₂ hp hq
  simp

namespace Composite

variable {P : FinBimodCat k A C} (c : Composite M N P)
  (h : IsRightExactBilinear k c.endProdFunctor)

/-- The morphism of products of endofunctors of a morphism into a translate, in components. -/
theorem homMap_endBalancedFunctor_app {x x' : M.endBimodule.carrier}
    {y y' : N.endBimodule.carrier} (u : InternalHom (linearMonoidalCat k B.carrier) y y')
    (a : x ⟶ x' ⊙ᵣ u.obj) (m : M.carrier) (n : N.carrier) :
    (c.endProdIso x.unmop y.unmop m n).inv ≫
        ((endCat.toHom P).map ((c.endBalancedFunctor h).homMap u a)).1.app
          ((c.functor.functor.obj m).obj n) ≫ (c.endProdIso x'.unmop y'.unmop m n).hom =
      c.functor.transform x.unmop.toFunctor x'.unmop.toFunctor y.unmop.toFunctor y'.unmop.toFunctor
        (fun m => ((endCat.toHom M).map a ≫ leftTranslate x'.unmop u.obj).1.app m)
        (fun n => (rightTranslate u.obj y.unmop ≫ (endCat.toHom N).map u.ev).1.app n) m n := by
  change (c.endProdIso x.unmop y.unmop m n).inv ≫
    ((c.endProdMap ((endCat.toHom M).map a) (𝟙 _)).1.app _ ≫
      (c.endBalancingHom x'.unmop u.obj y.unmop).1.app _ ≫
        (c.endProdMap (𝟙 _) ((endCat.toHom N).map u.ev)).1.app _) ≫ _ = _
  refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (congrArg₂ (· ≫ ·) (c.endProdMap_app _ _ m n)
    (congrArg₂ (· ≫ ·) (c.endBalancingHom_app x'.unmop u.obj y.unmop m n)
      (c.endProdMap_app _ _ m n))))).trans ?_
  refine homMap_aux _ _ _ _ ?_ ?_ ?_ ?_
  · exact CategoryTheory.Functor.map_id _ _
  · exact congrArg (fun t => NatTrans.app t _) (CategoryTheory.Functor.map_id c.functor.functor _)
  · exact (congrArg (fun t => NatTrans.app t _) (c.functor.functor.map_comp _ _)).symm.trans
      (congrArg (fun t => (c.functor.functor.map t).app _)
        (congrArg (_ ≫ ·) (leftTranslate_app _ _ _)).symm)
  · exact ((c.functor.functor.obj _).map_comp _ _).symm.trans
      (congrArg (fun t => (c.functor.functor.obj _).map t)
        (congrArg (· ≫ _) (rightTranslate_app _ _ _)).symm)

/-- **Morphisms of products.** Morphisms `x ⊠ y ⟶ x' ⊠ y'` are morphisms `x ⟶ x' ⊙ᵣ [y, y']`. -/
theorem bijective_homMap_endBalancedFunctor (x x' : M.endBimodule.carrier)
    (y y' : N.endBimodule.carrier)
    (u : InternalHom (linearMonoidalCat k B.carrier) y y') :
    Function.Bijective ((c.endBalancedFunctor h).homMap (m := x) (m' := x') u) := by
  have key := fun γ : c.endProd x.unmop y.unmop ⟶ c.endProd x'.unmop y'.unmop =>
    (c.isInducedIso_endProdIso x.unmop y.unmop).existsUnique_transform
      (c.isInducedIso_endProdIso x'.unmop y'.unmop) (isUniversalTranslate_ev u) γ
  let l := @asIso _ _ _ _ (leftTranslate x'.unmop u.obj)
    (isIso_leftTranslate x'.unmop u.obj)
  refine ⟨fun a a' he => ?_, fun γ => ?_⟩
  · obtain ⟨α, -, hα⟩ := key ((endCat.toHom P).map ((c.endBalancedFunctor h).homMap u a))
    have e₁ := hα _ fun m n => (c.homMap_endBalancedFunctor_app h u a m n).symm
    have e₂ := hα _ fun m n => by rw [he]; exact (c.homMap_endBalancedFunctor_app h u a' m n).symm
    exact congrArg (mopFunctor (EndMonoidal M)).map
      ((cancel_mono l.hom).1 (e₁.trans e₂.symm))
  · obtain ⟨α, hα, -⟩ := key ((endCat.toHom P).map γ)
    refine ⟨(mopFunctor (EndMonoidal M)).map (α ≫ l.inv), ?_⟩
    refine congrArg (mopFunctor (EndMonoidal P)).map (c.endHom_ext fun m n => ?_)
    refine (cancel_epi (c.endProdIso x.unmop y.unmop m n).inv).1
      ((cancel_mono (c.endProdIso x'.unmop y'.unmop m n).hom).1 ?_)
    refine (Category.assoc _ _ _).trans (((c.homMap_endBalancedFunctor_app h u _ m n).trans
      (Eq.trans ?_ (hα m n))).trans (Category.assoc _ _ _).symm)
    refine congrArg (fun s : x.unmop ⟶ x'.unmop ≫ M.actCenterRightObj u.obj =>
      c.functor.transform x.unmop.toFunctor x'.unmop.toFunctor y.unmop.toFunctor
        y'.unmop.toFunctor (fun m => s.1.app m) _ m n) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (α ≫ ·) l.inv_hom_id).trans (Category.comp_id _))

end Composite

end TensorCat.FinBimodCat

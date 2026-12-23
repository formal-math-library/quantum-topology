import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts

/-!
# Equivalences of prestacks in groupoids and transformations

Transformations between morphisms of prestacks in groupoids have inverses, and lift along fully
faithful morphisms.  A morphism is an equivalence when a composite with one is.

## Main definitions

* `SatakeTheory.CoarseFunctor.invTransformation`: the inverse of a transformation.
* `SatakeTheory.CoarseFunctor.pairLiftMap`: transformations of morphisms to fibre products.

## Main results

* `SatakeTheory.IsPointEquivalence.of_comp_hom`, `SatakeTheory.IsPointEquivalence.exists_lift`
* `SatakeTheory.CoarseFunctor.isPointEquivalence_prodPair`: a pair over a factor of a product.
-/

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProduct FiberProductPoint fiberProductSnd prodLift)
open LanglandsTheory.BunPicard (ReachesPoints isIso_of_isHomLift_id prod_iso_hom_eq exists_prod_hom
  exists_prod_point)
open SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {P Q S : ClassicalPrestack k}

namespace CoarseFunctor

variable {F G : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}

/-- A transformation consists of isomorphisms. -/
theorem isIso_transformation_app (α : F ⟶ G) (a : P.obj) :
    IsIso (show F.obj a ⟶ G.obj a from α.toNatTrans.app a) :=
  have := α.isHomLift' a
  isIso_of_isHomLift_id Q (α.toNatTrans.app a) (R := P.p.obj a)

/-- **The inverse of a transformation** of morphisms of prestacks in groupoids. -/
def invTransformation (α : F ⟶ G) : G ⟶ F where
  app a := @inv _ _ _ _ (show F.obj a ⟶ G.obj a from α.toNatTrans.app a)
    (isIso_transformation_app α a)
  naturality a b φ := by
    have := isIso_transformation_app α a
    have := isIso_transformation_app α b
    let x (a : P.obj) : F.obj a ⟶ G.obj a := α.toNatTrans.app a
    have h : F.map φ ≫ x b = x a ≫ G.map φ := α.toNatTrans.naturality φ
    exact ((IsIso.eq_inv_comp (x a)).2 ((Category.assoc _ _ _).symm.trans
      ((IsIso.comp_inv_eq (x b)).2 h.symm)))
  isHomLift' a :=
    have := isIso_transformation_app α a
    have := α.isHomLift' a
    IsHomLift.lift_id_inv_isIso Q.p (P.p.obj a) _

section PairLift

variable {X Y Z V W : ClassicalPrestack k} {A : V.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {B : V.toBasedCategory ⥤ᵇ Y.toBasedCategory} {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {θ : A.comp p ⟶ B.comp q}
  (I : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {A' : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {B' : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {θ' : A'.comp p ⟶ B'.comp q}

/-- **Transformations of morphisms to a fibre product** from those of both components. -/
def pairLiftMap (α : A' ⟶ I.comp A) (β : B' ⟶ I.comp B)
    (h : ∀ w, p.map (α.toNatTrans.app w) ≫ θ.toNatTrans.app (I.obj w) =
      θ'.toNatTrans.app w ≫ q.map (β.toNatTrans.app w)) :
    pairLift A' B' θ' ⟶ I.comp (pairLift A B θ) where
  app w := ⟨α.toNatTrans.app w, β.toNatTrans.app w, h w⟩
  naturality _ _ φ := FiberProductPoint.Hom.ext (α.toNatTrans.naturality φ)
    (β.toNatTrans.naturality φ)
  isHomLift' w := IsHomLift.of_fac' _ _ _ (A'.w_obj w) ((I.comp A).w_obj w)
    (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ (𝟙 (W.p.obj w)) (α.toNatTrans.app w) (α.isHomLift' w))

/-- **A morphism to a fibre product goes through a morphism of the first prestacks** when its first
component does. -/
def pairLiftMapFst {X' : ClassicalPrestack k} {C : V.toBasedCategory ⥤ᵇ X'.toBasedCategory}
    {U : X'.toBasedCategory ⥤ᵇ X.toBasedCategory} (α : A ⟶ C.comp U) (θ : A.comp p ⟶ B.comp q) :
    pairLift A B θ ⟶
      (pairLift C B (p := U.comp p) (BasedCategory.whiskerRight (invTransformation α) p ≫ θ)).comp
        (HeckeKernel.fiberProductMapFst U p q) where
  app v := ⟨α.toNatTrans.app v, 𝟙 _, by
    have := isIso_transformation_app α v
    have h : p.map (α.toNatTrans.app v) ≫ p.map ((invTransformation α).toNatTrans.app v) = 𝟙 _ :=
      (p.map_comp _ _).symm.trans ((congrArg p.map (IsIso.hom_inv_id _)).trans (p.map_id _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.toNatTrans.app v) h).trans
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (θ.toNatTrans.app v ≫ ·) (q.map_id _).symm))))⟩
  naturality _ _ φ := FiberProductPoint.Hom.ext (α.toNatTrans.naturality φ)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  isHomLift' v := IsHomLift.of_fac' _ _ _ (A.w_obj v) ((C.comp U).w_obj v)
    (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ (𝟙 (V.p.obj v)) (α.toNatTrans.app v) (α.isHomLift' v))

end PairLift

end CoarseFunctor

open CoarseFunctor

namespace IsPointEquivalence

variable {Ψ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {F : Q.toBasedCategory ⥤ᵇ S.toBasedCategory}
  {G : P.toBasedCategory ⥤ᵇ S.toBasedCategory}

/-- Full, faithful morphisms that reach every point are equivalences. -/
theorem of_full_faithful [F.toFunctor.Full] [F.toFunctor.Faithful] (hF : ReachesPoints F) :
    IsPointEquivalence F :=
  ⟨fun a b => ⟨fun _ _ e => F.toFunctor.map_injective e, F.toFunctor.map_surjective (X := a)
    (Y := b)⟩, hF⟩

/-- **A morphism is an equivalence when a composite with one is.** -/
theorem of_comp_hom (hF : IsPointEquivalence F) (hG : IsPointEquivalence G) (α : Ψ.comp F ⟶ G) :
    IsPointEquivalence Ψ := by
  have : F.toFunctor.Full := ⟨(hF.1 _ _).2⟩
  have : F.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hF.1 _ _).1 e⟩
  have : G.toFunctor.Full := ⟨(hG.1 _ _).2⟩
  have : G.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hG.1 _ _).1 e⟩
  obtain ⟨_, _, h⟩ := fullyFaithful_of_lift hG.2 α
  exact of_full_faithful h

/-- **A lift of a morphism through an equivalence is full and faithful** where the morphism is. -/
theorem bijective_map_of_comp_hom (hF : IsPointEquivalence F) (α : Ψ.comp F ⟶ G) {a b : P.obj}
    (hG : Function.Bijective (G.map : (a ⟶ b) → (G.obj a ⟶ G.obj b))) :
    Function.Bijective (Ψ.map : (a ⟶ b) → (Ψ.obj a ⟶ Ψ.obj b)) := by
  let t (y : P.obj) : F.obj (Ψ.obj y) ⟶ G.obj y := α.toNatTrans.app y
  have (y : P.obj) : IsIso (t y) := isIso_transformation_app α y
  have ht (m : a ⟶ b) : F.map (Ψ.map m) ≫ t b = t a ≫ G.map m := α.toNatTrans.naturality m
  refine ⟨fun m n e => hG.1 ((cancel_epi (t a)).1 ?_), fun m => ?_⟩
  · rw [← ht, ← ht, e]
  · obtain ⟨n, hn⟩ := hG.2 (inv (t a) ≫ F.map m ≫ t b)
    exact ⟨n, (hF.1 _ _).1 ((cancel_mono (t b)).1 (by rw [ht, hn, IsIso.hom_inv_id_assoc]))⟩

/-- Morphisms lift through an equivalence. -/
theorem exists_lift (hF : IsPointEquivalence F) (G : P.toBasedCategory ⥤ᵇ S.toBasedCategory) :
    ∃ Ψ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory, Nonempty (Ψ.comp F ⟶ G) := by
  have : F.toFunctor.Full := ⟨(hF.1 _ _).2⟩
  have : F.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hF.1 _ _).1 e⟩
  exact exists_lift_through F hF.2 G

/-- Equivalences of the first prestacks give one of fibre products. -/
theorem fiberProductMapFst {T : ClassicalPrestack k} (hΨ : IsPointEquivalence Ψ)
    (p : Q.toBasedCategory ⥤ᵇ S.toBasedCategory) (q : T.toBasedCategory ⥤ᵇ S.toBasedCategory) :
    IsPointEquivalence (HeckeKernel.fiberProductMapFst Ψ p q) := by
  have : Ψ.toFunctor.Full := ⟨(hΨ.1 _ _).2⟩
  have : Ψ.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hΨ.1 _ _).1 e⟩
  exact of_full_faithful (reachesPoints_fiberProductMapFst p q hΨ.2)

/-- The fibre product with an equivalence is the other factor. -/
theorem fiberProductFst {T : ClassicalPrestack k} (p : T.toBasedCategory ⥤ᵇ S.toBasedCategory)
    (hF : IsPointEquivalence F) : IsPointEquivalence (ClassicalPrestack.fiberProductFst p F) where
  bijective_map a b := by
    have h (m : a ⟶ b) : F.map (FiberProductPoint.Hom.snd m) = (FiberProductPoint.iso a).inv ≫
        p.map (FiberProductPoint.Hom.fst m) ≫ (FiberProductPoint.iso b).hom :=
      ((Iso.inv_comp_eq _).2 (FiberProductPoint.Hom.w m)).symm
    refine ⟨fun m m' e => FiberProductPoint.Hom.ext e ((hF.1 _ _).1 ((h m).trans (Eq.trans ?_
      (h m').symm))), fun f => ?_⟩
    · exact congrArg (fun z => (FiberProductPoint.iso a).inv ≫ p.map z ≫
        (FiberProductPoint.iso b).hom) e
    · obtain ⟨g, hg⟩ := (hF.1 _ _).2 ((FiberProductPoint.iso a).inv ≫ p.map f ≫
        (FiberProductPoint.iso b).hom)
      exact ⟨⟨f, g, ((Iso.eq_inv_comp _).1 hg).symm⟩, rfl⟩
  reachesPoints x := by
    obtain ⟨y, φ, hφ⟩ := hF.2 (p.obj x)
    have := isIso_of_isHomLift_id S φ (R := S.p.obj (p.obj x))
    have h := IsHomLift.lift_id_inv_isIso S.p (S.p.obj (p.obj x)) φ
    exact ⟨⟨x, y, (asIso φ).symm, p.w_obj x ▸ h⟩, 𝟙 x, IsHomLift.id rfl⟩

end IsPointEquivalence

namespace CoarseFunctor

section ProductPairs

open DerivedGeometry.ClassicalPrestack (fiberProductFst)

variable {A B Y : ClassicalPrestack k}

/-- **A pair over a factor of a product** is a pair. -/
theorem isPointEquivalence_prodPair (y : Y.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    IsPointEquivalence (prodLift
      ((fiberProductFst (fiberProductSnd A.toFinal B.toFinal) y).comp (fiberProductFst _ _))
      (fiberProductSnd (fiberProductSnd A.toFinal B.toFinal) y)) where
  bijective_map P Q := by
    let P' : FiberProductPoint A.toFinal B.toFinal := FiberProductPoint.fst P
    let Q' : FiberProductPoint A.toFinal B.toFinal := FiberProductPoint.fst Q
    let i : P'.snd ⟶ y.obj (FiberProductPoint.snd P) := (FiberProductPoint.iso P).hom
    let j : y.obj (FiberProductPoint.snd Q) ⟶ Q'.snd := (FiberProductPoint.iso Q).inv
    have key (m : P ⟶ Q) : FiberProductPoint.Hom.snd (FiberProductPoint.Hom.fst m) =
        i ≫ y.map (FiberProductPoint.Hom.snd m) ≫ j :=
      ((Iso.eq_comp_inv _).2 (FiberProductPoint.Hom.w m)).trans (Category.assoc _ _ _)
    refine ⟨fun m m' e => ?_, fun f => ?_⟩
    · have e₁ := congrArg FiberProductPoint.Hom.fst e
      have e₂ := congrArg FiberProductPoint.Hom.snd e
      exact FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext e₁ ((key m).trans
        ((congrArg (fun z => i ≫ y.map z ≫ j) e₂).trans (key m').symm))) e₂
    · let f₁ : P'.fst ⟶ Q'.fst := f.fst
      let f₂ : FiberProductPoint.snd P ⟶ FiberProductPoint.snd Q := f.snd
      let g : P'.snd ⟶ Q'.snd := i ≫ y.map f₂ ≫ j
      have hP : B.p.IsHomLift (𝟙 (A.p.obj P'.fst)) i := FiberProductPoint.isHomLift P
      have hQ : B.p.IsHomLift (𝟙 (A.p.obj Q'.fst)) (FiberProductPoint.iso Q).hom :=
        FiberProductPoint.isHomLift Q
      have hQ' : B.p.IsHomLift (𝟙 (A.p.obj Q'.fst)) j :=
        IsHomLift.lift_id_inv B.p (A.p.obj Q'.fst) (FiberProductPoint.iso Q)
      have hf : Y.p.IsHomLift (A.p.map f₁) f₂ := FiberProductPoint.isHomLift_snd f
      have hf' : B.p.IsHomLift (A.p.map f₁) (y.map f₂) := (y.isHomLift_iff _ _).2 hf
      have hg : B.p.IsHomLift (A.p.map f₁) g :=
        have := IsHomLift.comp_lift_id_right' B.p (A.p.map f₁) (y.map f₂) (A.p.obj Q'.fst) j
        IsHomLift.comp_lift_id_left' B.p (A.p.obj P'.fst) i (A.p.map f₁) (y.map f₂ ≫ j)
      refine ⟨⟨⟨f₁, g, ?_⟩, f₂, ?_⟩, FiberProductPoint.Hom.ext rfl rfl⟩
      · have key : ∀ {R R' S S' : CommAlgCat.{u} k} (φ : R ⟶ R') (p : R = S) (q : R' = S')
            (p' : S = R) (q' : R' = S'),
            φ ≫ eqToHom q = eqToHom p ≫ eqToHom p' ≫ φ ≫ eqToHom q' := by
          rintro R R' _ _ φ rfl rfl _ _
          simp
        change A.p.map f₁ ≫ Q'.iso.hom = P'.iso.hom ≫ B.p.map g
        rw [prod_iso_hom_eq P', prod_iso_hom_eq Q', IsHomLift.fac' B.p (A.p.map f₁) g]
        exact key _ _ _ _ _
      · refine (Category.assoc _ _ _).trans (congrArg (i ≫ ·) ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (y.map f₂ ≫ ·)
          (FiberProductPoint.iso Q).inv_hom_id).trans (Category.comp_id _))
  reachesPoints x := by
    let x' : FiberProductPoint A.toFinal Y.toFinal := x
    obtain ⟨Q, h₁, h₂⟩ := exists_prod_point x'.fst (y.obj x'.snd) ((y.w_obj _).trans x'.base_eq)
    obtain ⟨a, b, i, hi⟩ := Q
    obtain rfl : a = x'.fst := h₁
    obtain rfl : b = y.obj x'.snd := h₂
    let P : (fiberProduct (fiberProductSnd A.toFinal B.toFinal) y).obj :=
      ⟨⟨x'.fst, y.obj x'.snd, i, hi⟩, x'.snd, Iso.refl _,
        IsHomLift.id ((y.w_obj _).trans x'.base_eq)⟩
    have h₁ : A.p.IsHomLift (𝟙 (A.p.obj x'.fst)) (𝟙 x'.fst) := IsHomLift.id rfl
    have h₂ : Y.p.IsHomLift (𝟙 (A.p.obj x'.fst)) (𝟙 x'.snd) := IsHomLift.id x'.base_eq
    obtain ⟨μ, hμ, -, -⟩ := exists_prod_hom (P := (prodLift
      ((fiberProductFst (fiberProductSnd A.toFinal B.toFinal) y).comp (fiberProductFst _ _))
      (fiberProductSnd (fiberProductSnd A.toFinal B.toFinal) y)).obj P) (Q := x)
      (R := A.p.obj x'.fst) (𝟙 x'.fst) (𝟙 x'.snd) (hφ := h₁) (hψ := h₂)
    exact ⟨P, μ, hμ⟩

end ProductPairs

end CoarseFunctor

end SatakeTheory

end

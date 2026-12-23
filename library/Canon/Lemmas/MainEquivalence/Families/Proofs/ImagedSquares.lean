import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.SquareFunctor
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts

/-!
# Squares of objects with chosen images

Objects with chosen images have images along the two sides of a commuting square, and the images of
these over the last corner agree on the nose.  If the objects over reduced algebras are a pullback
for the square, then the objects with chosen images over its first corner are, up to equivalence,
the 2-fibre product of those over the two middle ones.

## Main results

* `SatakeTheory.MainEquivalence.imagedSquare`: the strict square is compared with that of transports.
* `SatakeTheory.MainEquivalence.isEquivalence_fibre_imagedSquare`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
  _root_.MainEquivalence _root_.MainEquivalence.PointArrows
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open SatakeTheory.HeckeKernel (pairLift)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {ρ σ κ τ : B} {e : ρ ⟶ σ} {f : ρ ⟶ κ} {e' : κ ⟶ τ} {f' : σ ⟶ τ}

namespace ImagedObject

variable (E : ImagedObject p ρ)

/-- Images over equal objects are equal. -/
theorem toImage_comp_eqToHom {i j : Under ρ} (h : i = j) {X Y : C} (hX : E.image i = X)
    (h' : X = Y) (hY : E.image j = Y) {m : E.source.1 ⟶ X} {n : E.source.1 ⟶ Y}
    (hm : E.toImage i ≍ m) (hn : E.toImage j ≍ n) : m ≫ eqToHom h' = n := by
  subst h hX hY hm hn
  exact Category.comp_id _

/-- The image of an image. -/
theorem toImage_comp_toImage (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
    (u : ρ ⟶ σ) (j : Under σ) : E.toImage (Under.mk u) ≫ ((along p hp u).obj E).toImage j =
      E.toImage ((Under.map u).obj j) :=
  ((images p ρ).hom_functor_map hp (forget_comp p) ((Under.homMk j.hom, 𝟙 E) :
    (Under.mk u, E) ⟶ ((Under.map u).obj j, E))).trans (Category.id_comp _)

/-- Images of images are compared with transports of transports. -/
theorem toImage_comp_map (f : ρ ⟶ κ) (e' : κ ⟶ τ) :
    (E.toImage (Under.mk f) ≫ ((imagedAlong (p := p) (hlift := hlift) (hfac := hfac) f).obj
        E).toImage (Under.mk e')) ≫
      (((invTransformation (imagedArrows (hlift := hlift) (hfac := hfac)
          e').toTransport).toNatTrans.app ((imagedAlong f).obj E)).1 ≫
        ((operationTransport p hlift hfac e').map ((invTransformation (imagedArrows (hlift := hlift)
          (hfac := hfac) f).toTransport).toNatTrans.app E)).1) =
      transportHom p hlift f E.source ≫
        transportHom p hlift e' (transportObj p hlift f E.source) := by
  let Y := (imagedAlong (p := p) (hlift := hlift) (hfac := hfac) f).obj E
  let α : Y.source ⟶ transportObj p hlift f E.source := (invTransformation
    (imagedArrows (hlift := hlift) (hfac := hfac) f).toTransport).toNatTrans.app E
  have h₁ : E.toImage (Under.mk f) ≫ α.1 = transportHom p hlift f E.source :=
    (imagedArrows f).hom_comp_toTransport E
  have h₂ : Y.toImage (Under.mk e') ≫ ((invTransformation (imagedArrows (hlift := hlift)
      (hfac := hfac) e').toTransport).toNatTrans.app Y).1 = transportHom p hlift e' Y.source :=
    (imagedArrows e').hom_comp_toTransport Y
  exact (Category.assoc _ _ _).trans ((congrArg (E.toImage (Under.mk f) ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (transportHom_map hlift hfac e' α).symm))).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) h₁)))

end ImagedObject

/-- **The two transports along a commuting square.** -/
def transportSquare (hsq : f ≫ e' = e ≫ f') :
    (operationTransport p hlift hfac f).comp (operationTransport p hlift hfac e') ⟶
      (operationTransport p hlift hfac e).comp (operationTransport p hlift hfac f') where
  app a := squareHom hlift hfac hsq a
  naturality _ _ φ := squareHom_naturality hlift hfac hsq φ
  isHomLift' a := (operationTransport p hlift hfac f).w_obj a ▸ isHomLift_squareHom hlift hfac hsq a

/-- **The strict square of objects with chosen images** is compared with the square of
transports. -/
def imagedSquare (hsq : f ≫ e' = e ≫ f')
    (w : (imagedAlong (p := p) (hlift := hlift) (hfac := hfac) f).comp (imagedAlong e') =
      (imagedAlong e).comp (imagedAlong f')) :
    (pairLift (imagedAlong f) (imagedAlong e) (eqToHom w)).comp (mapFiberProduct
        (invTransformation (imagedArrows (p := p) (hlift := hlift) (hfac := hfac) e').toTransport)
        (invTransformation (imagedArrows f').toTransport)) ⟶
      (forgetImages p hlift hfac ρ).comp (squareFunctor hlift hfac hsq) :=
  pairLiftSquare (θ' := transportSquare hsq) (invTransformation (imagedArrows f).toTransport)
    (invTransformation (imagedArrows e).toTransport) fun E => by
      refine Subtype.ext (factor_ext hfac
        (E.toImage (Under.mk f) ≫ ((imagedAlong (hlift := hlift) (hfac := hfac) f).obj E).toImage
          (Under.mk e')) (map_ext_of_snd ?_) ?_)
      · let S := BasedCategory.whiskerLeft (imagedAlong (p := p) (hlift := hlift) (hfac := hfac) f)
            (invTransformation (imagedArrows (hlift := hlift) (hfac := hfac) e').toTransport) ≫
          BasedCategory.whiskerRight (invTransformation
            (imagedArrows (hlift := hlift) (hfac := hfac) f).toTransport)
              (operationTransport p hlift hfac e') ≫
          BasedCategory.whiskerLeft (forgetImages p hlift hfac ρ) (transportSquare hsq)
        let T := BasedCategory.whiskerRight (eqToHom w) (forgetImages p hlift hfac τ) ≫
          BasedCategory.whiskerLeft (imagedAlong (p := p) (hlift := hlift) (hfac := hfac) e)
            (invTransformation (imagedArrows (hlift := hlift) (hfac := hfac) f').toTransport) ≫
          BasedCategory.whiskerRight (invTransformation
            (imagedArrows (hlift := hlift) (hfac := hfac) e).toTransport)
              (operationTransport p hlift hfac f')
        exact (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (S.isHomLift' E)).trans
          (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (T.isHomLift' E)).symm
      · have key : ∀ {A B₁ B₂ B₃ B₄ B₅ B₆ : C} {x : A ⟶ B₁} {b : B₁ ⟶ B₂} {m : B₂ ⟶ B₃}
            {s : B₃ ⟶ B₄} {y : A ⟶ B₃} {z : A ⟶ B₄} {v : B₁ ⟶ B₅} {x' : A ⟶ B₅} {n : B₅ ⟶ B₆}
            {l : B₆ ⟶ B₄}, x ≫ (b ≫ m) = y → y ≫ s = z → x ≫ v = x' → x' ≫ (n ≫ l) = z →
              x ≫ (b ≫ m ≫ s) = x ≫ (v ≫ n ≫ l) := by
          rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl h
          simpa using h.symm
        have hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ := fun φ =>
          isStronglyCocartesian_of_factors p hfac φ
        refine key (E.toImage_comp_map f e') ((Category.assoc _ _ _).trans
          (transportHom_comp_squareHom hlift hfac hsq E.source)) ?_ (E.toImage_comp_map e f')
        exact (congrArg (_ ≫ ·) (forgetImages_eqToHom_app w E)).trans
          (E.toImage_comp_eqToHom (congrArg Under.mk hsq) rfl _ rfl
            (heq_of_eq (E.toImage_comp_toImage hp f (Under.mk e')).symm)
            (heq_of_eq (E.toImage_comp_toImage hp e (Under.mk f')).symm))

/-- **Objects with chosen images over a square** are the 2-fibre product over the reduced algebras,
up to equivalence, if the square is a pullback of objects. -/
theorem isEquivalence_fibre_imagedSquare (hsq : f ≫ e' = e ≫ f') (H : IsObjectPullback p e f e' f')
    (w : (imagedAlong (p := p) (hlift := hlift) (hfac := hfac) f).comp (imagedAlong e') =
      (imagedAlong e).comp (imagedAlong f')) (R : CommAlgCat.{u} k) (hR : IsReduced R) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (pairLift (imagedAlong f) (imagedAlong e) (eqToHom w)) R)).IsEquivalence := by
  have hM := isPointEquivalence_mapFiberProduct
    (α := invTransformation (imagedArrows (p := p) (hlift := hlift) (hfac := hfac) e').toTransport)
    (β := invTransformation (imagedArrows (p := p) (hlift := hlift) (hfac := hfac) f').toTransport)
    (isPointEquivalence_forgetImages p hlift hfac κ)
    (isPointEquivalence_forgetImages p hlift hfac σ)
    (isPointEquivalence_forgetImages p hlift hfac τ)
  exact hM.isEquivalence_fibre_of_comp_hom (imagedSquare hsq w) (@Functor.isEquivalence_trans _ _ _
    _ _ _ _ _ ((isPointEquivalence_forgetImages p hlift hfac ρ).isEquivalence_fibre R)
      (isEquivalence_fiber_squareFunctor hlift hfac hsq H R hR))

end SatakeTheory.MainEquivalence

end

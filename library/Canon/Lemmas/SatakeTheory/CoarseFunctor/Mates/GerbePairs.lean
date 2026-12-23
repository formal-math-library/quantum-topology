import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.SatakeTheory.HeckeKernel.FirstRoots
import Canon.Lemmas.SatakeTheory.HeckeKernel.ImageRoots

/-!
# Gerbes of roots over fibre products

Let the gerbe of roots of a line embed into a prestack over a base.  Over the fibre product with
another prestack over the base, the gerbe of roots of the inverse image of the line embeds into the
fibre product of the two prestacks, and it covers the points whose first component is covered.

## Main definitions

* `SatakeTheory.CoarseFunctor.gerbePair`: the morphism of the gerbe over the fibre product.

## Main results

* `SatakeTheory.CoarseFunctor.faithful_gerbePair`, `SatakeTheory.CoarseFunctor.full_gerbePair`
* `SatakeTheory.CoarseFunctor.exists_hom_gerbePair`: the points it covers.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)
open SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k]

/-- A point that receives a morphism from a value receives one over the identity. -/
theorem exists_hom_over_id {X Y : ClassicalPrestack k} (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {x : X.obj} {y : Y.obj} (μ : F.obj x ⟶ y) :
    ∃ (x' : X.obj) (φ : F.obj x' ⟶ y), Y.p.IsHomLift (𝟙 (Y.p.obj y)) φ := by
  obtain ⟨x', m, hm⟩ := X.exists_lift x (eqToHom (F.w_obj x).symm ≫ Y.p.map μ)
  have h : Y.p.IsHomLift (Y.p.map μ) (F.map m) := by
    have := (F.isHomLift_iff _ _).2 hm
    have h : Y.p.IsHomLift (eqToHom (F.w_obj x) ≫ eqToHom (F.w_obj x).symm ≫ Y.p.map μ)
      (F.map m) := inferInstance
    simpa using h
  have := Y.isStronglyCocartesian_of_isHomLift (Y.p.map μ) (F.map m)
  exact ⟨x', Functor.IsCocartesian.map Y.p (Y.p.map μ) (F.map m) μ, inferInstance⟩

variable {V₀ W₀ Z Y : ClassicalPrestack k} {L₀ : StackLine V₀}
  {p : V₀.toBasedCategory ⥤ᵇ Z.toBasedCategory} {w : W₀.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {y : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {L : StackLine (fiberProduct p y)}
  (Φ : (squareRootGerbe L₀).toBasedCategory ⥤ᵇ W₀.toBasedCategory)
  (α : Φ.comp w ⟶ (squareRootGerbeProj L₀).comp p)
  (e : StackLine.Iso L (L₀.pullback (fiberProductFst p y)))

/-- The morphism of the gerbe of roots over a fibre product. -/
def gerbePair : (squareRootGerbe L).toBasedCategory ⥤ᵇ (fiberProduct w y).toBasedCategory :=
  pairLift ((squareRootGerbeMap (fiberProductFst p y) e).comp Φ)
    ((squareRootGerbeProj L).comp (fiberProductSnd p y))
    (BasedCategory.whiskerLeft (squareRootGerbeMap (fiberProductFst p y) e) α ≫
      BasedCategory.whiskerLeft (squareRootGerbeProj L)
        (LanglandsTheory.Hecke.pairTransformation p y))

/-- Its first component. -/
theorem gerbePair_comp_fst : (gerbePair Φ α e).comp (fiberProductFst w y) =
    (squareRootGerbeMap (fiberProductFst p y) e).comp Φ :=
  rfl

/-- It is faithful. -/
theorem faithful_gerbePair [Φ.toFunctor.Faithful] : (gerbePair Φ α e).toFunctor.Faithful where
  map_injective {P Q n n'} h := by
    have h₁ := Φ.toFunctor.map_injective (congrArg FiberProductPoint.Hom.fst h)
    have h₂ := congrArg FiberProductPoint.Hom.snd h
    have h₃ := congrArg SquareRootPoint.Hom.root h₁
    exact SquareRootPoint.Hom.ext
      (FiberProductPoint.Hom.ext (congrArg SquareRootPoint.Hom.point h₁) h₂) h₃

/-- It is full. -/
theorem full_gerbePair [Φ.toFunctor.Full] : (gerbePair Φ α e).toFunctor.Full where
  map_surjective {P Q} m := by
    let B := squareRootGerbeMap (fiberProductFst p y) e
    let P' : FiberProductPoint p y := SquareRootPoint.point P
    let Q' : FiberProductPoint p y := SquareRootPoint.point Q
    let a (R : (squareRootGerbe L).obj) : w.obj (Φ.obj (B.obj R)) ⟶
      p.obj (SquareRootPoint.point (B.obj R)) := α.app (B.obj R)
    have hi : IsIso (a P) :=
      have : Z.p.IsHomLift (𝟙 ((squareRootGerbe L₀).p.obj (B.obj P))) (a P) :=
        α.isHomLift' (B.obj P)
      isIso_of_isHomLift_id Z (a P) (R := (squareRootGerbe L₀).p.obj (B.obj P))
    obtain ⟨n₀, hn₀⟩ := Φ.toFunctor.map_surjective
      (show Φ.obj (B.obj P) ⟶ Φ.obj (B.obj Q) from m.fst)
    have hα : w.map m.fst ≫ a Q = a P ≫ p.map (SquareRootPoint.Hom.point n₀) :=
      (congrArg (fun z => w.map z ≫ a Q) hn₀).symm.trans (α.naturality n₀)
    have hm : w.map m.fst ≫ a Q ≫ Q'.iso.hom = a P ≫ P'.iso.hom ≫ y.map m.snd :=
      ((congrArg (w.map m.fst ≫ ·) rfl).trans m.w).trans (Category.assoc _ _ _)
    have hw : p.map (SquareRootPoint.Hom.point n₀) ≫ Q'.iso.hom = P'.iso.hom ≫ y.map m.snd :=
      (cancel_epi (a P)).1 ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Q'.iso.hom) hα.symm).trans ((Category.assoc _ _ _).trans hm)))
    obtain ⟨n, hn, hn'⟩ := exists_imageMap (fiberProductFst p y) e
      (⟨SquareRootPoint.Hom.point n₀, m.snd, hw⟩ : P' ⟶ Q') n₀ rfl
    exact ⟨n, FiberProductPoint.Hom.ext ((congrArg (fun z => Φ.map z) hn').trans hn₀)
      (congrArg (fun z : P' ⟶ Q' => FiberProductPoint.Hom.snd z) hn)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **It covers the points whose first component is covered.** -/
theorem exists_hom_gerbePair {b : (fiberProduct w y).obj}
    (hb : ∃ P₀, Nonempty (Φ.obj P₀ ⟶ FiberProductPoint.fst b)) :
    ∃ P, Nonempty ((gerbePair Φ α e).obj P ⟶ b) := by
  obtain ⟨P₀, ⟨μ⟩⟩ := hb
  obtain ⟨P₀, μ, hμ⟩ := exists_hom_over_id Φ μ
  let R := W₀.p.obj (FiberProductPoint.fst b)
  have hR : (squareRootGerbe L₀).p.obj P₀ = R :=
    (Φ.w_obj P₀).symm.trans (IsHomLift.domain_eq W₀.p (𝟙 R) μ)
  let a (Q : (squareRootGerbe L₀).obj) : w.obj (Φ.obj Q) ⟶ p.obj (SquareRootPoint.point Q) :=
    α.app Q
  have ha : Z.p.IsHomLift (𝟙 R) (a P₀) := hR ▸ α.isHomLift' P₀
  have := isIso_of_isHomLift_id Z (a P₀) (R := R)
  have hw : Z.p.IsHomLift (𝟙 R) (w.map μ) := (w.isHomLift_iff _ _).2 hμ
  have := isIso_of_isHomLift_id Z (w.map μ) (R := R)
  have hb : Z.p.IsHomLift (𝟙 R) (FiberProductPoint.iso b).hom := FiberProductPoint.isHomLift b
  have hi := IsHomLift.lift_id_inv_isIso Z.p R (a P₀)
  let v : FiberProductPoint p y := ⟨SquareRootPoint.point P₀, FiberProductPoint.snd b,
    (asIso (a P₀)).symm ≪≫ asIso (w.map μ) ≪≫ FiberProductPoint.iso b, by
      have h₁ := IsHomLift.comp_lift_id_right' Z.p (𝟙 R) (w.map μ) R (FiberProductPoint.iso b).hom
      have h₂ := IsHomLift.comp_lift_id_right' Z.p (𝟙 R) (inv (a P₀)) R
        (w.map μ ≫ (FiberProductPoint.iso b).hom)
      exact hR.symm ▸ h₂⟩
  obtain ⟨Q, hQ, m, hm⟩ := exists_hom_image (fiberProductFst p y) e P₀ v (𝟙 v.fst)
  let x : FiberProductPoint p y := SquareRootPoint.point Q
  let κ : x ⟶ v := eqToHom hQ
  let κ₁ : x.fst ⟶ v.fst := κ.fst
  have : IsIso κ₁ := inferInstanceAs (IsIso ((fiberProductFst p y).map (eqToHom hQ)))
  have hm : m.point = inv κ₁ := (IsIso.eq_inv_of_inv_hom_id hm :)
  have : IsIso m.point := hm ▸ inferInstance
  have := isIso_of_isIso_point m
  let B := squareRootGerbeMap (fiberProductFst p y) e
  let n : B.obj Q ⟶ P₀ := inv m
  have hn : SquareRootPoint.Hom.point n = κ₁ := (cancel_epi m.point).1 <|
    (congrArg SquareRootPoint.Hom.point (IsIso.hom_inv_id m)).trans
      ((IsIso.inv_hom_id κ₁).symm.trans (congrArg (· ≫ κ₁) hm.symm))
  have hκ' : p.map κ₁ ≫ inv (a P₀) ≫ w.map μ ≫ (FiberProductPoint.iso b).hom =
      x.iso.hom ≫ y.map κ.snd := κ.w
  have hα : w.map (Φ.map n) ≫ a P₀ = a (B.obj Q) ≫ p.map κ₁ :=
    (α.naturality n).trans (congrArg (fun z => a (B.obj Q) ≫ p.map z) hn)
  have h : w.map (Φ.map n ≫ μ) ≫ (FiberProductPoint.iso b).hom =
      (a (B.obj Q) ≫ x.iso.hom) ≫ y.map κ.snd := by
    rw [Category.assoc, ← hκ', ← reassoc_of% hα, IsIso.hom_inv_id_assoc, w.map_comp, Category.assoc]
  exact ⟨Q, ⟨⟨Φ.map n ≫ μ, κ.snd, h⟩⟩⟩

end SatakeTheory.CoarseFunctor

end

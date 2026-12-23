import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedTuples

/-!
# Given images of all objects

Objects over `ρ` with chosen images are given by some of their images.  If the images over `ρ`
itself are all objects over `ρ`, then these are all objects with chosen images.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hom_of_images`
* `SatakeTheory.MainEquivalence.isPointEquivalence_of_images`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral
open MainEquivalence (isPointEquivalence_forgetImages)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g} {ρ : B}
  {P : ClassicalPrestack k}
  {t : P.toBasedCategory ⥤ᵇ (imagedPrestack p hlift hfac ρ).toBasedCategory}
  {G : P.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  {I : Type*} [Category* I] {J : I ⥤ Under ρ} {i : I} (hi : J.obj i = Under.mk (𝟙 ρ))
  {K : I × P.obj ⥤ C} (ht : J.prod t.toFunctor ⋙ ImagedObject.imageFunctor p ρ
    (isStronglyCocartesian_of_factors p hfac) = K)

include hi ht

/-- **Objects with given images** are the given ones over `ρ` itself. -/
theorem nonempty_hom_of_images
    (hK : CategoryTheory.Prod.sectR i _ ⋙ K = G.toFunctor ⋙ Functor.Fiber.fiberInclusion) :
    Nonempty (t.comp (forgetImages p hlift hfac ρ) ⟶ G) := by
  have h : t.toFunctor ⋙ CategoryTheory.Prod.sectR (J.obj i) _ ⋙
      ImagedObject.imageFunctor p ρ (isStronglyCocartesian_of_factors p hfac) =
        G.toFunctor ⋙ Functor.Fiber.fiberInclusion := by
    have e : t.toFunctor ⋙ CategoryTheory.Prod.sectR (J.obj i) _ =
        CategoryTheory.Prod.sectR i _ ⋙ J.prod t.toFunctor :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
        heq_of_eq (Prod.ext (J.map_id i).symm rfl)
    exact (congrArg (· ⋙ ImagedObject.imageFunctor p ρ
      (isStronglyCocartesian_of_factors p hfac)) e).trans
        ((congrArg (CategoryTheory.Prod.sectR i _ ⋙ ·) ht).trans hK)
  clear hK ht
  generalize J.obj i = j at hi h
  subst hi
  let φ (a : P.obj) : (t.obj a).source.1 ⟶ (G.obj a).1 :=
    (t.obj a).toImage (Under.mk (𝟙 ρ)) ≫ eqToHom (Functor.congr_obj h a)
  have hφ (a : P.obj) : p.IsHomLift (𝟙 (ρ, P.p.obj a)) (φ a) := by
    have h₁ : p.IsHomLift (𝟙 (ρ, (p.obj (t.obj a).source.1).2)) _ :=
      (t.obj a).isHomLift (Under.mk (𝟙 ρ))
    have h₂ : (p.obj (t.obj a).source.1).2 = P.p.obj a := t.w_obj a
    exact h₂ ▸ (IsHomLift.eqToHom_comp_lift_iff p _ _ (Functor.congr_obj h a)).2 h₁
  refine ⟨{
    app := fun a => ⟨φ a, isHomLift_map_comp p (CategoryTheory.Prod.fst _ _)
      (𝟙 (ρ, P.p.obj a)) (φ a)⟩
    naturality := fun a b f => Subtype.ext ?_
    isHomLift' := fun a => ?_ }⟩
  · have h₁ := (ImagedObject.images p ρ).hom_functor_map
      (isStronglyCocartesian_of_factors p hfac) (ImagedObject.forget_comp p)
      ((𝟙 _, t.map f) : (Under.mk (𝟙 ρ), t.obj a) ⟶ (Under.mk (𝟙 ρ), t.obj b))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Functor.map_comp_eqToHom_of_eq h f)).trans (Category.assoc _ _ _).symm)))
  · have : (p ⋙ CategoryTheory.Prod.snd _ _).IsHomLift (𝟙 (P.p.obj a)) (φ a) :=
      isHomLift_map_comp p (CategoryTheory.Prod.snd _ _) (𝟙 (ρ, P.p.obj a)) (φ a)
    exact IsHomLift.of_fac' _ _ _ (t.w_obj a) (G.w_obj a)
      (IsHomLift.fac' (p ⋙ CategoryTheory.Prod.snd _ _) (𝟙 (P.p.obj a)) (φ a))

/-- **Objects with given images** are all objects if the images over `ρ` itself are. -/
theorem isPointEquivalence_of_images (hG : IsPointEquivalence G)
    (hK : CategoryTheory.Prod.sectR i _ ⋙ K = G.toFunctor ⋙ Functor.Fiber.fiberInclusion) :
    IsPointEquivalence t :=
  (isPointEquivalence_forgetImages p hlift hfac ρ).of_comp_hom hG
    (nonempty_hom_of_images hi ht hK).some

end SatakeTheory.MainEquivalence

end

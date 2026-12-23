import Canon.Lemmas.MainEquivalence.Families.ImagedReading
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.MainEquivalence.Families.UniversalRootReadings

/-!
# Sections at isomorphisms of operations

The images of an object along an isomorphism of operations are as good as the object.  So a family
of objects with their images, at an operation under `ρ` by an isomorphism, sees all sections over
the points of the objects there, if the objects do over reduced algebras.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_fibre_imagedAlong_of_isIso`: objects with their images
  along an isomorphism.
* `SatakeTheory.MainEquivalence.isEquivalence_sectionsFunctor_underPoint`: sections at an isomorphism.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq deRhamMap
  isWeakEquivalence_fibre_deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Transport

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g) {ρ σ : B}

/-- Images along an isomorphism are an equivalence. -/
theorem isEquivalence_fibre_operationTransport_of_isIso (f : ρ ⟶ σ) [IsIso f]
    (R : CommAlgCat.{u} k) : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac f) R)).IsEquivalence := by
  refine isEquivalence_fiber_operationTransport_of_backLift hlift hfac f R fun b hb hR => ?_
  subst hb
  let b' : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (p.obj b).1 := ⟨b, rfl⟩
  let n := transportHom p hlift (inv f) b'
  have hn : IsMapOver p (inv f) n := isMapOver_transportHom hlift (inv f) b'
  have hid : ∀ {τ : B} {c : C}, (p.obj c).1 = τ → IsMapOver p (𝟙 τ) (𝟙 c) := by
    rintro _ c rfl
    exact ⟨rfl, rfl, rfl, (p.map_id c).trans (Prod.ext (by simp) rfl)⟩
  obtain ⟨m, ⟨hm, hnm⟩, -⟩ := hn.existsUnique_factor hfac
    ((hid rfl).congr (IsIso.inv_hom_id f).symm)
  have hmn : m ≫ n = 𝟙 _ :=
    (hn.existsUnique_factor hfac (hn.congr (Category.comp_id _).symm)).unique
    ⟨(hm.comp hn).congr (IsIso.hom_inv_id f), by rw [← Category.assoc, hnm, Category.id_comp]⟩
    ⟨hid (transportObj p hlift (inv f) b').2, Category.comp_id _⟩
  refine ⟨_, m, hm, fun a' g hg => ⟨g ≫ n, ⟨(hg.comp hn).congr (IsIso.hom_inv_id f), ?_⟩,
    fun χ ⟨_, hχ⟩ => ?_⟩⟩
  · rw [Category.assoc, hnm, Category.comp_id]
  · rw [← hχ, Category.assoc, hmn, Category.comp_id]

variable {p hlift hfac} in
/-- Images of objects with their images along an isomorphism are an equivalence. -/
theorem isEquivalence_fibre_imagedAlong_of_isIso (u : ρ ⟶ σ) [IsIso u] (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      ((imagedAlong u).comp (forgetImages p hlift hfac σ)) R)).IsEquivalence := by
  have := isEquivalence_forgetImages p hlift hfac ρ R
  have := isEquivalence_fibre_operationTransport_of_isIso p hlift hfac u R
  have h : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (forgetImages p hlift hfac ρ) R) ⋙
    Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac u) R)).IsEquivalence := inferInstance
  exact isEquivalence_fibre_of_hom (_root_.MainEquivalence.imagedArrows u).toTransport h

end Transport

section Points

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {hlift' : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac' : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) (hW : SSet.leftFibrations (lift ω a)) {ρ : Operation π}

/-- The objects over one operation under `ρ`, as objects of the family. -/
@[reducible] def imageObjects (i : Under ρ) : (imagedPrestack q hlift' hfac' ρ).toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac i.right).toBasedCategory :=
  ((imagedAlong i.hom).comp (forgetImages q hlift' hfac' i.right)).comp
    (fibreFunctor F (𝟭 _) hF hlift' hfac' hlift hfac i.right)

/-- The points over an operation under `ρ` are the images over it. -/
theorem underPoint_imagedFamily (i : Under ρ) :
    underPoint (imagedFamily (hlift := hlift') (hfac := hfac') hc hF ρ) i =
      Prestack.dgPointsMap (deRhamMap (imageObjects hlift hfac hF i)) ≫
        (fibreSpaceIso hlift hfac hc hW i.right).hom := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine _root_.MainEquivalence.PointArrows.eq_of_chains hc hlift hfac hW
    (imageObjects hlift hfac hF i) rfl ?_ ?_ ?_
  · rw [Category.assoc, imagedFamily, Category.assoc, chainPoints_chains]
    rfl
  · rw [Category.assoc, (imagedFamily hc _ ρ).path_toOperation, lift_snd_assoc]
    refine (SSet.const_comp _ _).trans ?_
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · rw [Category.assoc, (imagedFamily hc _ ρ).path_base, lift_fst_assoc, Category.id_comp]

end Points

section Sections

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
  {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {hlift' : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac' : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) (hW : SSet.leftFibrations (lift ω a)) {ρ : Operation π}

include hW in
/-- **At an isomorphism all sections are seen** if all objects over the operation are. -/
theorem isEquivalence_sectionsFunctor_underPoint (i : Under ρ) [IsIso i.hom]
    (hi : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (fibreFunctor F (𝟭 _) hF hlift' hfac' hlift hfac i.right)
        R)).IsEquivalence) :
    (sectionsFunctor (moduleFamilyProj k) (underPoint (imagedFamily (hlift := hlift')
      (hfac := hfac') hc hF ρ) i) (underPoint_base _ i)).IsEquivalence := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let G := imageObjects (hlift' := hlift') (hfac' := hfac') hlift hfac hF i
  have hG := isEquivalence_sectionsFunctor_dgPointsMap (deRhamMap G)
    (isWeakEquivalence_fibre_deRhamMap G fun R hR =>
      have := isEquivalence_fibre_imagedAlong_of_isIso (p := q) (hlift := hlift') (hfac := hfac')
        i.hom R
      have := hi R hR
      (inferInstance : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
        ((imagedAlong i.hom).comp (forgetImages q hlift' hfac' i.right)) R) ⋙
          Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (fibreFunctor F (𝟭 _) hF hlift'
            hfac' hlift hfac i.right) R)).IsEquivalence))
  have hI := isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k)
    (fibreSpaceIso hlift hfac hc hW i.right) (fibreSpaceIso_hom_base hlift hfac hc hW i.right)
  have h := (sectionsFunctor_comp (moduleFamilyProj k) _ (fibreSpaceIso_hom_base hlift hfac hc hW
    i.right) (Prestack.dgPointsMap (deRhamMap G)) (Prestack.dgPointsMap_algebra _)).trans
      (sectionsFunctor_congr _ (underPoint_imagedFamily hc hlift hfac hF hW i).symm _
        (underPoint_base _ i))
  rw [← h]
  infer_instance

end Sections

end SatakeTheory.MainEquivalence

import Canon.Lemmas.MainEquivalence.Families.Proofs.SatakeActions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedReadings
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordActions
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundleReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeReadings

/-!
# Modules over a Satake map, read on bundles with points

Half-twisted crystals with labels are the modules of the family over the sources of a Satake map.
They are read on bundles with points in this family, and in the family of all Hecke operators.  Both
readings agree at modules with named labels.

## Main results

* `SatakeTheory.MainEquivalence.toBaseObjects_read`: both readings agree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra InfinityCat
  LanglandsStatement LanglandsTheory Limits
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo_comp)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

private theorem comp_eq_of_comp_eq {A B B₁ B₂ C D : Type*} [Category* A] [Category* B]
    [Category* B₁] [Category* B₂] [Category* C] [Category* D] {E : A ⥤ B} {M₁ : B ⥤ B₁}
    {M₂ : B ⥤ B₂} {N : B₂ ⥤ C} {R₁ : B₁ ⥤ D} {R₂ : C ⥤ D} (h : M₁ ⋙ R₁ = M₂ ⋙ N ⋙ R₂) {F₁ : A ⥤ B₁}
    {F₂ : A ⥤ C} (h₁ : E ⋙ M₁ = F₁) (h₂ : E ⋙ M₂ ⋙ N = F₂) : F₁ ⋙ R₁ = F₂ ⋙ R₂ := by
  subst h₁ h₂
  exact congrArg (E ⋙ ·) h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (hH : IsReductive k H)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (n : ℕ)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The value of a module over a Satake map lies over it. -/
theorem fst_comp_proj : pullback.fst _ S ≫ globalAutomorphicFamily.proj χ hχ =
    satakeFamily.proj hχ S := rfl

/-- Both readings agree at modules with named labels. -/
theorem named_satakeRead :
    moveBase (κ' := NamedLabels.toBase (Fin n) ⋙ BaseSlots.forget (Fin n))
        (indexFunctor (satakeFamily.proj hχ S)) (NamedLabels.toBase (Fin n)) rfl ⋙
      (satakeRead (hχ := hχ) hH (isCoCartesianFamily_moduleFamilyProj k) hS).read n =
    moveBase (κ' := NamedLabels.toBase (Fin n) ⋙ BaseSlots.forget (Fin n))
        (indexFunctor (satakeFamily.proj hχ S)) (NamedLabels.toModule (Fin n)) rfl ⋙
      mapObjects (ModuleSlots.forget (Fin n)) (fst_comp_proj (hχ := hχ) (S := S)) ⋙
        bundleReadings hA n := by
  have h₁ := NamedLabels.toBase_readBundles (m := n) hH
    (isCoCartesianFibration_satakeProj (hχ := hχ) hH hS)
        (F := pullback.fst _ S ≫ (globalAutomorphicFamily χ hχ).ι) rfl
  have h₂ := mapObjects_readPositions (j := (globalAutomorphicFamily χ hχ).ι) rfl
    (fst_comp_proj (hχ := hχ) (S := S))
    (ModuleSlots.position.{u} (Fin n)) (a := (ModuleSlots.labels n).points χ hχ)
      (chainPoints_operation _ _) (chainPoints_algebra _ _)
      (isCoCartesianFibration_satakeProj (hχ := hχ) hH hS) hA
  exact h₁.trans (congrArg (moveBase (κ' := NamedLabels.toBase (Fin n) ⋙ BaseSlots.forget (Fin n))
        (indexFunctor (satakeFamily.proj hχ S)) (NamedLabels.toModule (Fin n)) rfl ⋙ ·) h₂.symm)

include hH hS in
theorem isHomLift_fromPlain_map {a b} {R T : HeckeActionOperad.{u + 1}} {f : R ⟶ T} {φ : a ⟶ b}
    (hφ : (indexFunctor (plainProj (satakeFamily.proj hχ S)) ⋙ PlainOperator.toHecke).IsHomLift
      f φ) : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift f ((fromPlain χ hχ S).map φ) :=
  (keepsLifts_fromPlain hH hS).isHomLift_of_comp hφ

include hH hS hA in
theorem isHomLift_satakeValues_map {a b} {R T : HeckeActionOperad.{u + 1}} {f : R ⟶ T} {φ : a ⟶ b}
    (hφ : (indexFunctor (plainProj (satakeFamily.proj hχ S)) ⋙ PlainOperator.toHecke).IsHomLift
      f φ) : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift f
        ((satakeValues hχ S).map φ) :=
  have h := leftFibrations_chains (X := X) hH
  (keepsLifts_satakeValues hχ hS (h.2 L χ hχ) h.1 hA).isHomLift_of_comp hφ

/-- **Modules over a Satake map have one reading** at named labels. -/
theorem toBaseObjects_read :
    NamedLabels.toBaseObjects n (isHomLift_fromPlain_map (hχ := hχ) hH hS) ⋙
        (satakeRead (hχ := hχ) hH (isCoCartesianFamily_moduleFamilyProj k) hS).read n =
      NamedLabels.toModuleObjects n (isHomLift_satakeValues_map (hχ := hχ) hH hS hA) ⋙
        bundleReadings hA n := by
  let E : NamedLabels.Objects (indexFunctor (plainProj (satakeFamily.proj hχ S)) ⋙
      PlainOperator.toHecke) n ⥤ BaseChange (NamedLabels.toBase.{u} (Fin n) ⋙
        BaseSlots.forget (Fin n)) (indexFunctor (satakeFamily.proj hχ S)) :=
    BaseChange.lift _ _ (BaseChange.toBase _ _) (BaseChange.toTotal _ _ ⋙ fromPlain χ hχ S)
      fun f => isHomLift_fromPlain_map hH hS f.isHomLift
  refine comp_eq_of_comp_eq (E := E) (named_satakeRead (hχ := hχ) hH hS hA n) rfl ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq ?_
  refine BaseChange.Hom.ext rfl ?_
  exact ((Functor.congr_hom (mapHo_comp (pullback.fst _ _) (pullback.fst _ S)) f.total).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm

end SatakeTheory.MainEquivalence

end

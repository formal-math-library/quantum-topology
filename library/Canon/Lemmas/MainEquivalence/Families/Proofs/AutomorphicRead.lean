import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleSpaces
import Canon.Lemmas.MainEquivalence.Families.Proofs.CrystalModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledCrystals
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues

/-!
# Families of sheaves on automorphic spaces are read on bundles with points

A family over operators of Hecke actions whose objects are sheaves on the automorphic spaces, and
whose modules are the half-twisted crystals, is read on bundles with a root and points of the curve.
The family over the sources of a Satake map is one.

## Main definitions and results

* `SatakeTheory.MainEquivalence.bijective_crystalsAtStart`: maps of crystals at the start of chains.
* `SatakeTheory.MainEquivalence.familyRead`: the readings of a family.
* `SatakeTheory.MainEquivalence.satakeRead`: those of the family over the sources of a Satake map.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor InfinityCat.Operators
open SatakeTheory.ModuleFibre
open Simplicial
open SSet.Truncated (HomotopyCategory)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))} [CharZero k]

instance full_ofHalfTwistedProd (T : ClassicalPrestack k) : (ofHalfTwistedProd L T).Full :=
  have := (Prestack.isStableCategory_qcoh ((squareRootGerbe L).prod T).deRham).quasicategory
  (OneLabel.full_faithful_fullSubcomplex_ι _).1

instance faithful_ofHalfTwistedProd (T : ClassicalPrestack k) : (ofHalfTwistedProd L T).Faithful :=
  have := (Prestack.isStableCategory_qcoh ((squareRootGerbe L).prod T).deRham).quasicategory
  (OneLabel.full_faithful_fullSubcomplex_ι _).2

/-- **Maps of half-twisted crystals** on bundles with points are those of the crystals at the
start. -/
theorem bijective_crystalsAtStart [IsProper X.hom] {n : ℕ}
    {A B : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n)))} :
    Function.Bijective fun f : A ⟶ B => (crystalsAtStart L n).map f := by
  have h : (toSheafColours (rootedTuples L n).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours _
  have h₁ := @Functor.Full.comp _ _ _ _ _ _ (ofHalfTwistedProd L _) _ inferInstance h.full
  have h₂ := @Functor.Faithful.comp _ _ _ _ _ _ (ofHalfTwistedProd L _) _ inferInstance h.faithful
  have := @Functor.Full.of_iso _ _ _ _ _ _ h₁ (crystalsAtStartIso L n)
  have := @Functor.Faithful.of_iso _ _ _ _ _ _ h₂ (crystalsAtStartIso L n)
  exact ⟨(crystalsAtStart L n).map_injective, (crystalsAtStart L n).map_surjective⟩

/-- Crystals in the fibre over the module are modules when they are all of them. -/
theorem isEquivalence_crystalModules {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}}
    (hq : IsCoCartesianFibration q) {n : ℕ}
    {c : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre q (nerveEquiv.symm (moduleObject.{u + 1} n))} (hc : IsEquivalence c) :
    (crystalModules c).IsEquivalence := by
  have h : (mapHo c).IsEquivalence := isEquivalence_hoFunctor_map hc
  have := hq.1
  have : Quasicategory Q := quasicategory_of_innerFibration q
  have h' := isEquivalence_fibreToFiber q (nerveEquiv.symm (moduleObject.{u + 1} n))
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h h'

variable [Algebra.FiniteType k H] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q)
  {F : Q ⟶ globalHeckeSheaves χ hχ} (hF : F ≫ globalProjection χ hχ = q)
  (hu : ∀ e, IsCoCartesianEdge q e → IsUniversalGlobalEdge χ hχ (F.app _ e))
  {c : ∀ n, (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre q (nerveEquiv.symm (moduleObject.{u + 1} n))}
  (hc : ∀ n, c n ≫ (fibre _ _).ι ≫ F = (halfTwistedProd L _).ι ≫ tupleSections hG n ≫
    toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k) (moduleTuple n))
  (he : ∀ n, IsEquivalence (c n)) [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Sheaves on automorphic spaces are read on bundles with points.** -/
def familyRead : BundleRead (prodSpaces X (squareRootGerbe L)) (indexFunctor q)
    (fun n => homotopyIndex (valueTuples hm (rootedTuples L n).deRham).proj)
      (crystalsAtStart L) where
  exists_lift f a h := by
    subst h
    have := hq.1
    have := quasicategory_of_innerFibration q
    exact hq.exists_isStronglyCocartesian a f
  read n := readBundles hH hq hF n
  read_comp n := readBundles_comp hH hq hF n hm
  isUniversalArrow_read f hy hf := isUniversalArrow_readBundles hH hq hF hG hu hm hy hf
  pull r := pullPointTuples hm ((prodSpaces X (squareRootGerbe L)).relabel r)
  relabel_read r := relabelObjects_readBundles hH hq hF r
  isOperatorCategory n := isOperatorCategory_homotopyIndex _
  sheaf n := homotopyMap (C := Prestack.qcohMonoidal hm (rootedTuples L n).deRham)
    (D := valueTuples hm (rootedTuples L n).deRham) (isSymMonFunctor_toPointwise hm _)
  sheaf_pull r := congrArg OperatorMap.functor (toPointwise_comp_pullPointTuples hm _)
  bijective_sheaf {n A B} := by
    have : (pointReadings hm (rootedTuples L n).deRham).IsEquivalence := inferInstance
    exact ⟨this.faithful.map_injective, this.full.map_surjective⟩
  bijective_map := bijective_crystalsAtStart
  module n := crystalModules (c n) ⋙ Functor.Fiber.fiberInclusion
  isHomLift_module f := ((crystalModules (c _)).map f).2
  module_read n := crystalModules_read hH hq hF hG hm (hc n)
  existsUnique {n A B φ} h :=
    have := isEquivalence_crystalModules hq (he n)
    let ψ : (crystalModules (c n)).obj A ⟶ (crystalModules (c n)).obj B := ⟨φ, h⟩
    have e := congrArg Subtype.val ((crystalModules (c n)).map_preimage ψ)
    ⟨(crystalModules (c n)).preimage ψ, e, fun f hf => (crystalModules (c n)).map_injective
      (Subtype.ext (hf.trans e.symm))⟩
  exists_iso {n T} h :=
    have := isEquivalence_crystalModules hq (he n)
    let i := (crystalModules (c n)).objObjPreimageIso ⟨T, h⟩
    ⟨_, Functor.Fiber.fiberInclusion.mapIso i.symm, i.inv.2⟩

variable {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [Quasicategory (DGAlgebra k)] in
/-- In the automorphic family, crystals as modules with labels are the sections over the module. -/
theorem labelledCrystals_fst (n : ℕ) :
    (labelledCrystals hS hG n ≫ (plainFibreIso _ (PlainOperator.moduleObject n)).hom) ≫
        (fibre _ _).ι ≫ pullback.fst _ S =
      crystalsToFibre hG n ≫ (fibre (globalAutomorphicFamily.proj χ hχ) _).ι :=
  (congrArg (_ ≫ ·) (forgetSource_ι (hχ := hχ) (S := S) _).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fibre _ _).ι)
      ((Category.assoc _ _ _).trans (labelledCrystals_plainForget (hχ := hχ) hS hG n)))))

/-- **The family over the sources of a Satake map is read on bundles with points.** -/
def satakeRead : BundleRead (prodSpaces X (squareRootGerbe L))
    (indexFunctor (satakeFamily.proj hχ S))
    (fun n => homotopyIndex (valueTuples hm (rootedTuples L n).deRham).proj)
      (crystalsAtStart L) :=
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  familyRead hH hG (F := pullback.fst _ S ≫ (globalAutomorphicFamily χ hχ).ι)
    (isCoCartesianFibration_satakeFamily hχ hS hG (leftFibrations_chains hH).1
      (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)) rfl
    (fun _ he => (isUniversalGlobalEdge_fst_of_reductive hH χ hχ hS he).2)
    (c := fun n => labelledCrystals hS hG n ≫ (plainFibreIso _ (PlainOperator.moduleObject n)).hom)
    (fun n => (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (globalAutomorphicFamily χ hχ).ι)
        (labelledCrystals_fst hG hS n)).trans (Category.assoc _ _ _))))
    (fun n => by
      have h := isEquivalence_labelledCrystals (hχ := hχ) hS hG n
      have := h.2.1
      have i := (plainFibreIso (satakeFamily.proj hχ S) (PlainOperator.moduleObject n)).isIso_hom
      exact h.comp (@isEquivalence_of_isIso _ _ _ i _)) hm

end SatakeTheory.MainEquivalence

end

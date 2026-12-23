import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingClasses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SheafLetters
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelsOfSheaves

/-!
# Classes of the sheaves of colours

Representations of the dual group act on modules as colours.  A colour is read at the chains by
which it acts; the class of its sheaf is that of the kernel of its action.

## Main results

* `SatakeTheory.MainEquivalence.isClassOf_acting_colour`: colours, read at any objects over chains.
* `SatakeTheory.MainEquivalence.isClassOf_sheafLetter`: colours of sheaves for a Levi subgroup, read
  at the chains of this group and the chains that they induce.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
  HopfAlgebra SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral.RankOne (ColoursQCoh)
open MainEquivalence (IsActionKernelClass exists_isActionKernel imagedCurve)
open SatakeTheory.ModuleFibre (colourAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The class of inverse images of sheaves. -/
theorem isClassOf_of_iso {k : Type u} [Field k] [CharZero k] {P U : ClassicalPrestack k}
    {Φ : P.toBasedCategory ⥤ᵇ U.toBasedCategory} {𝒜 : Type*} [Category* 𝒜]
    {G : 𝒜 ⥤ ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {𝒦 : 𝒜 ⥤ StableHomotopy (isStableCategory_qcoh U.deRham)}
    (ν : G ≅ 𝒦 ⋙ toSheafColours _ ⋙ colourPullback (deRhamMap Φ) ⋙ sheafValues _) {A : 𝒜}
    {f : SheafClasses U.deRham} (hf : toSkeleton ((toSheafColours _).obj (𝒦.obj A)) = f) :
    IsClassOf Φ (G.obj A) f :=
  ⟨(colourPullback (deRhamMap Φ)).obj ((toSheafColours _).obj (𝒦.obj A)), ⟨ν.app A⟩,
    (Tori.toSkeleton_colourPullback _ _).trans (congrArg _ hf)⟩

section General

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The class of a colour**, read where it acts, is that of its kernel. -/
theorem isClassOf_acting_colour (z : RepresentationsAlone hχ S) {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {c : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} n)) ⥤
      ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    (hc : ∀ {A B} (f : A ⟶ B), (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (c.map f))
    (j : toColours hm _ ⋙ c ≅ SegalFibration.mapHo (fromSpreadSheaves X BG n ≫ (fibre _ _).ι))
    (hj : ∀ M, (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (j.hom.app M))
    {A : sheafColours (spreadPrestack X BG (Labels.{u} n))}
    {f : SheafClasses (labelsActionFibre L e).deRham}
    (hf : IsActionKernelClass S hG e (toSkeleton A) f) (h) :
    IsClassOf (imagedAction hG hF e) ((z.readings (satakeReadings hS hG hL hA hlift hfac hF)).acting
      (A := ⟨(heckeObject n).points, s⟩) (colourAction n e) (i := (0 : Fin 1)) rfl
        (K := c.obj A) h) f :=
  (exists_isActionKernel hS.choose hG e hL).elim fun _ h𝒦 =>
    (exists_readColours_kernel (hlift := hlift) (hfac := hfac) hS hG hL hA hF hm z e
      hc j hj h𝒦).elim fun ν _ =>
        isClassOf_of_iso ν ((h𝒦.isActionKernelClass hL A).unique hS.choose hL hf)

end General

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BM : Prestack k}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) {n : ℕ}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K' : SheafColours (indexFunctor (representationFamily.proj X BM)) (colourPullbacks hm)
    (labelledSpreads X BM) (firstLabels X BM) (secondLabels X BM)}
  (hK' : K' = (representationReading X BM hm).sheafColours rfl)

include hK' in
/-- **The class of the colour of a sheaf**, read where it acts, is that of its kernel. -/
theorem isClassOf_sheafLetter (z : RepresentationsAlone hχ' S') {s : ℕ} {e : Fin (n + 1) → Fin s}
    {A : sheafColours (spreadPrestack X BM (Labels.{u} n))}
    {f : SheafClasses (labelsActionFibre L' e).deRham}
    (hf : IsActionKernelClass S' hM e (toSkeleton A) f) (h) :
    IsClassOf (imagedCurve i hG hM _)
      ((z.readings (sourceSatakeReadings i hS' hG hM hL' hA')).acting
        (A := ⟨(heckeObject n).points, s⟩) (colourAction n e) (i := (0 : Fin 1)) rfl
          (K := (K'.colour ⟨n, Fin.elim0⟩).obj A) h) f :=
  (exists_sheafColours_iso hK' n).elim fun j hj => isClassOf_acting_colour hS' hM hL' hA' rfl hm z
    (fun f => K'.isHomLift_map f) j hj hf h

end SatakeTheory.MainEquivalence

end

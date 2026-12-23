import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedFamilies
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ImagedTransports
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedChains
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KernelSheaves
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationKernels

/-!
# The letters of induced readings are kernels

Let `M → G` be a map of groups.  Chains of modifications of bundles for `M` with chosen images are
read together with the chains that they induce for `G`.  A representation of the dual group of `M`
is read there, where it acts as one colour, as the inverse image of its kernel on the chains for
`M`.  A representation of the dual group of `G` is read as the inverse image of its kernel on the
induced chains.

## Main definition

* `MainEquivalence.inducedProjection`: the second chain of an induced pair.

## Main results

* `MainEquivalence.nonempty_imagedCurve_inducedFibre`: the second chain of an induced pair is the
  one that the first induces.
* `SatakeTheory.MainEquivalence.nonempty_letterKernels_source`: representations for `M`.
* `SatakeTheory.MainEquivalence.nonempty_letterKernels_induced`: representations for `G`.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral LanglandsStatement.HeckeActionOperad
  LanglandsTheory.Hecke HopfAlgebra SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open InfinityCat.SegalFibration (mapHo)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral.RankOne (ColoursQCoh)
open SatakeTheory.ModuleFibre (mapOperation chainProjection)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) (ρ : ModuleOperation.{u + 1})

/-- The second chains of induced pairs, on the curve. -/
abbrev inducedProjection : (operationFibre (InducedPair.toBase i hχ hχ')
      (InducedPair.exists_isHomLift hG hM) (InducedPair.existsUnique_factor hG hM)
        (ModuleOperation.toOperation.obj ρ)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L₂ ρ).toBasedCategory :=
  (fibreFunctor (PairedChain.toSecond _) (𝟭 _) (PairedChain.toSecond_comp _)
    (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (ModuleOperation.toOperation.obj ρ)).comp (chainProjection hG ρ)

/-- The second chain of the pair of a chain on the curve is the induced chain. -/
def inclusionInduced :
    inducedFibre i ρ ⟶ (pairInclusion i hG hM ρ).comp (inducedProjection i hG hM ρ) where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  isHomLift' _ := IsHomLift.id rfl

/-- **The second chain of an induced pair** is the one that the first induces. -/
theorem nonempty_imagedCurve_inducedFibre :
    Nonempty ((imagedCurve i hG hM ρ).comp (inducedFibre i ρ) ⟶
      (imagedSecond i hG hM ρ).comp ((imagedFibre hG ρ).comp (chainProjection hG ρ))) := by
  obtain ⟨a⟩ := (isPointEquivalence_pairProjection i hG hM ρ).nonempty_hom_of_comp
    (A := (pairProjection i hG hM ρ).comp (pairInclusion i hG hM ρ)) (B := BasedFunctor.id _)
    (BasedCategory.whiskerLeft (pairProjection i hG hM ρ) (inclusionPairProjection i hG hM ρ))
  exact ⟨BasedCategory.whiskerLeft (forgetImages (InducedPair.toBase i hχ hχ')
    (InducedPair.exists_isHomLift hG hM) (InducedPair.existsUnique_factor hG hM)
      (ModuleOperation.toOperation.obj ρ))
    (BasedCategory.whiskerLeft (pairProjection i hG hM ρ) (inclusionInduced i hG hM ρ) ≫
      BasedCategory.whiskerRight a (inducedProjection i hG hM ρ))⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence (IsActionKernel imagedCurve imagedPairs inducedFibre toWholeAction)

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {P Y Z : ClassicalPrestack k}

/-- Crystals have the same values along isomorphic maps. -/
theorem exists_crystalValues_iso {Φ Ψ : P.toBasedCategory ⥤ᵇ Z.toBasedCategory} (t : Φ ⟶ Ψ) :
    ∃ η : crystalValues Ψ ≅ crystalValues Φ,
      ∀ M, (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (η.hom.app M) := by
  obtain ⟨j⟩ := nonempty_colourPullback_iso t
  exact ⟨Functor.isoWhiskerLeft (toSheafColours _) (Functor.isoWhiskerRight j.symm (sheafValues _)),
    fun _ => isHomLift_sheafValues_map _⟩

/-- The values of inverse images of crystals. -/
theorem hoPull_crystalValues (Φ : P.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    crystalValues (Φ.comp g) = hoPull (deRhamMap g) ⋙ crystalValues Φ := by
  have e : toSheafColours Z.deRham ⋙ colourPullback (deRhamMap (Φ.comp g)) ⋙ sheafValues _ =
      mapHo (Prestack.underlyingPullback (deRhamMap g)) ⋙ toSheafColours Y.deRham ⋙
        colourPullback (deRhamMap Φ) ⋙ sheafValues _ :=
    (congrArg (· ⋙ toSheafColours Z.deRham ⋙ colourPullback (deRhamMap (Φ.comp g)) ⋙
      sheafValues _) (FreeSections.mapHo_id _).symm).trans
        ((mapHo_underlyingPullback_sheafValues (𝟙 _) (deRhamMap Φ) (deRhamMap g)
          (deRhamMap_comp_eq _ _)).symm.trans (congrArg (mapHo · ⋙ toSheafColours Y.deRham ⋙
            colourPullback (deRhamMap Φ) ⋙ sheafValues _) (Category.id_comp _)))
  exact e

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)}
  [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ σ : Operation π} (o : ρ ⟶ σ)

/-- The values of crystals along maps of operations. -/
theorem crystalValues_pullImaged
    (a : (imagedPrestack q hlift hfac σ).toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    crystalValues a ⋙ pullImaged (hlift := hlift) (hfac := hfac) o =
      crystalValues ((imagedAlong o).comp a) := by
  refine (congrArg (· ⋙ pullImaged o) (toSheafColours_colourPullback_sheafValues _)).trans
    (Eq.trans ?_ (toSheafColours_colourPullback_sheafValues _).symm)
  refine (SegalFibration.mapHo_comp _ _).symm.trans (congrArg mapHo ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (pullValues_comp_pullValues _ _).trans (congrArg pullValues (deRhamMap_comp_eq _ _))

variable {o} {a : (imagedPrestack q hlift hfac σ).toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {𝒜 : Type*} [Category* 𝒜] (𝒦 : 𝒜 ⥤ StableHomotopy (isStableCategory_qcoh Z.deRham))

/-- Values of crystals along maps of operations, up to isomorphism. -/
theorem exists_pullImaged_iso
    {Φ : (imagedPrestack q hlift hfac ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (t : Φ ⟶ (imagedAlong o).comp a) :
    ∃ η : (𝒦 ⋙ crystalValues a) ⋙ pullImaged (hlift := hlift) (hfac := hfac) o ≅
        𝒦 ⋙ crystalValues Φ,
      ∀ A, (imagedIndex hlift hfac ρ).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (η.hom.app A) := by
  obtain ⟨η, hη⟩ := exists_crystalValues_iso t
  have e : (𝒦 ⋙ crystalValues a) ⋙ pullImaged (hlift := hlift) (hfac := hfac) o =
    𝒦 ⋙ crystalValues ((imagedAlong o).comp a) := congrArg (𝒦 ⋙ ·) (crystalValues_pullImaged o a)
  rw [e]
  exact ⟨Functor.isoWhiskerLeft 𝒦 η, fun A => hη (𝒦.obj A)⟩

/-- The same for inverse images of the crystals. -/
theorem exists_pullImaged_hoPull_iso
    {Φ : (imagedPrestack q hlift hfac ρ).toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (t : Φ.comp g ⟶ (imagedAlong o).comp a) :
    ∃ η : (𝒦 ⋙ crystalValues a) ⋙ pullImaged (hlift := hlift) (hfac := hfac) o ≅
        (𝒦 ⋙ hoPull (deRhamMap g)) ⋙ crystalValues Φ,
      ∀ A, (imagedIndex hlift hfac ρ).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (η.hom.app A) := by
  have e : (𝒦 ⋙ hoPull (deRhamMap g)) ⋙ crystalValues Φ = 𝒦 ⋙ crystalValues (Φ.comp g) :=
    congrArg (𝒦 ⋙ ·) (hoPull_crystalValues Φ g).symm
  rw [e]
  exact exists_pullImaged_iso 𝒦 t

end Sheaves

section Letters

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

/-- Letters of representations, by any functor that gives their sheaves. -/
theorem nonempty_letterKernels (z : RepresentationsAlone hχ S) {n : ℕ}
    (hR : (z.readings (satakeReadings hS hG hL hA hlift hfac hF)).IsRead)
    {c : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} n)) ⥤
      ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    (hc : ∀ {A B} (f : A ⟶ B), (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (c.map f))
    (j : toColours hm _ ⋙ c ≅ mapHo (fromSpreadSheaves X BG n ≫ (fibre _ _).ι))
    (hj : ∀ M, (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (j.hom.app M))
    {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin (n + 1) → _)).deRham)}
    (h𝒦 : IsActionKernel hS.choose hG id 𝒦) {𝒟 : Type*} [Category* 𝒟]
    {𝒦' : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤ 𝒟}
    {Ω : 𝒟 ⥤ ((truncation 2).obj (ImagedTuples hlift hfac
      (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory}
    (h : ∃ η : (𝒦 ⋙ crystalValues (imagedAction hG hF id)) ⋙
        pullImaged (ModuleOperation.toOperation.map (toWholeAction n)) ≅ 𝒦' ⋙ Ω,
      ∀ A, (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (η.hom.app A)) :
    Nonempty (LetterKernels (z.readings (satakeReadings hS hG hL hA hlift hfac hF)) c 𝒦' Ω) :=
  have h' := exists_iso_trans_over (exists_letters_kernel hS hG hL hA hF hm z hR hc j hj h𝒦) h
  ⟨⟨hc, h'.choose, h'.choose_spec⟩⟩

end Letters

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) {n : ℕ}
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The letters of the first group.** -/
theorem nonempty_letterKernels_source (z : RepresentationsAlone hχ' S')
    (hR : (z.readings (sourceSatakeReadings i hS' hG hM hL' hA')).IsRead)
    {c : ColoursQCoh hm (spreadPrestack X BM (Labels.{u} n)) ⥤
      ((truncation 2).obj (representationFamily X BM)).HomotopyCategory}
    (hc : ∀ {A B} (f : A ⟶ B), (indexFunctor (representationFamily.proj X BM)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (c.map f))
    (j : toColours hm _ ⋙ c ≅ mapHo (fromSpreadSheaves X BM n ≫ (fibre _ _).ι))
    (hj : ∀ M, (indexFunctor (representationFamily.proj X BM)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (j.hom.app M))
    {𝒦 : sheafColours (spreadPrestack X BM (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → _)).deRham)}
    (h𝒦 : IsActionKernel hS'.choose hM id 𝒦) :
    Nonempty (LetterKernels (z.readings (sourceSatakeReadings i hS' hG hM hL' hA')) c 𝒦
      (kernelSheaves i hG hM n)) :=
  (_root_.MainEquivalence.nonempty_imagedCurve_transport i hG hM (toWholeAction n)).elim fun t =>
    nonempty_letterKernels hS' hM hL' hA' rfl hm z hR hc j hj h𝒦
      (exists_pullImaged_iso 𝒦 (Φ := stepCurve i hG hM n) t)

/-- **The letters of the second group** are the inverse images of its kernels on the chains for the
first group. -/
theorem nonempty_letterKernels_induced (z : RepresentationsAlone hχ S)
    (hR : (z.readings (inducedSatakeReadings i hS hG hM hL hA)).IsRead)
    {c : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} n)) ⥤
      ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    (hc : ∀ {A B} (f : A ⟶ B), (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (c.map f))
    (j : toColours hm _ ⋙ c ≅ mapHo (fromSpreadSheaves X BG n ≫ (fibre _ _).ι))
    (hj : ∀ M, (indexFunctor (representationFamily.proj X BG)).IsHomLift
      (𝟙 (heckeObject.{u + 1} n).points) (j.hom.app M))
    {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin (n + 1) → _)).deRham)}
    (h𝒦 : IsActionKernel hS.choose hG id 𝒦) :
    Nonempty (LetterKernels (z.readings (inducedSatakeReadings i hS hG hM hL hA)) c
      (𝒦 ⋙ hoPull (deRhamMap (inducedFibre i _))) (kernelSheaves i hG hM n)) :=
  (_root_.MainEquivalence.nonempty_imagedCurve_transport i hG hM (toWholeAction n)).elim fun t =>
    (_root_.MainEquivalence.nonempty_imagedCurve_inducedFibre i hG hM _).elim fun t' =>
      nonempty_letterKernels hS hG hL hA (PairedChain.toSecond_comp _) hm z hR hc j hj h𝒦
        (exists_pullImaged_hoPull_iso 𝒦 (Φ := stepCurve i hG hM n) (g := inducedFibre i _)
          (BasedCategory.whiskerRight t (inducedFibre i _) ≫ BasedCategory.whiskerLeft _ t'))

end SatakeTheory.MainEquivalence

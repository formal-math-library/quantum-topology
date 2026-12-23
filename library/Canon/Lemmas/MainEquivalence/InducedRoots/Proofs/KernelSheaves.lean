import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedTuples
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LetterKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingSteps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals on chains as sheaves on induced pairs

Let `M → G` be a map of groups.  A pair of a chain for `M`, by which one colour acts, and the chain
for `G` that it induces is given by the chain for `M`, and the colour acts at all labels of the
module.  So crystals on the chains for `M` are sheaves on these pairs, with the same maps.  The same
holds on the chains that lose a given degree.

## Main definitions

* `SatakeTheory.MainEquivalence.stepCurve`: the chain for `M` of a pair by which one colour acts.
* `SatakeTheory.MainEquivalence.kernelSheaves`: crystals on the chains for `M`, as sheaves on pairs.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_toWholeAction`: a colour acts at all labels.
* `SatakeTheory.MainEquivalence.isIso_map_crystalValues_iff`,
  `SatakeTheory.MainEquivalence.map_crystalValues_eq_iff`: maps of crystals and of their values.
* `SatakeTheory.MainEquivalence.isKernelFunctor_kernelSheaves`: maps of crystals are maps of sheaves.
* `SatakeTheory.MainEquivalence.isIso_restrict_kernelSheaves_iff`: a map of crystals is an isomorphism
  on the chains that lose a degree if and only if the map of sheaves is.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke
  SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι restrictPointsLift)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.ModuleFibre (mapOperation)
open _root_.MainEquivalence (imagedPairs imagedCurve losesDegreeι losesStep restrictPairsι
  toWholeAction isPointEquivalence_imagedCurve)

namespace SatakeTheory.MainEquivalence

section Values

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {M N : sheafColours Y}

/-- Values of maps of sheaves are maps in one position. -/
theorem isHomLift_sheafValues_map (f : M ⟶ N) :
    (valuePositions Y).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) ((sheafValues Y).map f) :=
  ((valueColours Y).map f).2

/-- **Maps of values in one position are maps of sheaves.** -/
theorem existsUnique_sheafValues_map_eq {f : (sheafValues Y).obj M ⟶ (sheafValues Y).obj N}
    (hf : (valuePositions Y).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) f) :
    ∃! g : M ⟶ N, (sheafValues Y).map g = f := by
  let T := valueColours Y
  refine ⟨T.preimage ⟨f, hf⟩, congrArg Subtype.val (T.map_preimage ⟨f, hf⟩), fun g hg => ?_⟩
  exact T.map_injective (Subtype.ext (hg.trans
    (congrArg Subtype.val (T.map_preimage ⟨f, hf⟩)).symm))

instance : (sheafValues Y).Faithful where
  map_injective {_ _ _ g} h :=
    (existsUnique_sheafValues_map_eq (isHomLift_sheafValues_map g)).unique h rfl

instance : (sheafValues Y).ReflectsIsomorphisms where
  reflects f _ := by
    have := isHomLift_sheafValues_map f
    obtain ⟨g, hg, -⟩ := existsUnique_sheafValues_map_eq (f := inv ((sheafValues Y).map f))
      inferInstance
    exact ⟨g, (sheafValues Y).map_injective (by simp [hg]),
      (sheafValues Y).map_injective (by simp [hg])⟩

end Values

section Images

variable {k : Type u} [Field k] [CharZero k] {P Z S T : ClassicalPrestack k}
  {Φ : P.toBasedCategory ⥤ᵇ Z.toBasedCategory}

variable (Φ) in
/-- The values of inverse images of crystals. -/
abbrev crystalValues : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤
    ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory :=
  toSheafColours _ ⋙ colourPullback (deRhamMap Φ) ⋙ sheafValues _

/-- Inverse images of crystals along an equivalence are an equivalence. -/
theorem isEquivalence_toSheafColours_comp (hΦ : IsPointEquivalence Φ) :
    (toSheafColours Z.deRham ⋙ colourPullback (deRhamMap Φ)).IsEquivalence := by
  have := (isStableCategory_qcoh Z.deRham).quasicategory
  have : (toSheafColours Z.deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Z.deRham)
  have := isEquivalence_colourPullback hΦ.isPointwiseEquivalence
  infer_instance

/-- **Maps of the values in one position are maps of crystals**, for an equivalence. -/
theorem existsUnique_crystalValues_map_eq (hΦ : IsPointEquivalence Φ)
    {M N : StableHomotopy (isStableCategory_qcoh Z.deRham)}
    {f : (crystalValues Φ).obj M ⟶ (crystalValues Φ).obj N}
    (hf : (valuePositions _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) f) :
    ∃! g : M ⟶ N, (crystalValues Φ).map g = f := by
  let E := toSheafColours Z.deRham ⋙ colourPullback (deRhamMap Φ)
  have : E.IsEquivalence := isEquivalence_toSheafColours_comp hΦ
  obtain ⟨g, hg, hu⟩ := existsUnique_sheafValues_map_eq hf
  exact ⟨E.preimage g, (congrArg _ (E.map_preimage g)).trans hg,
    fun g' hg' => E.map_injective ((hu _ hg').trans (E.map_preimage g).symm)⟩

variable {j : S.toBasedCategory ⥤ᵇ P.toBasedCategory} {ι : T.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {r : S.toBasedCategory ⥤ᵇ T.toBasedCategory} (α : j.comp Φ ⟶ r.comp ι)

include α in
/-- **Inverse images of values** are the values of inverse images. -/
theorem nonempty_crystalValues_comp_iso :
    Nonempty (crystalValues Φ ⋙ SegalFibration.mapHo (pullValues (deRhamMap j)) ≅
      hoPull (deRhamMap ι) ⋙ (toSheafColours _ ⋙ colourPullback (deRhamMap r)) ⋙
        sheafValues _) := by
  obtain ⟨a⟩ := nonempty_colourPullback_iso α
  have c {A B C : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
      (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) : colourPullback (deRhamMap (F.comp G)) =
        colourPullback (deRhamMap G) ⋙ colourPullback (deRhamMap F) :=
    (congrArg colourPullback (deRhamMap_comp' F G)).trans (colourPullback_comp rfl)
  let e : toSheafColours Z.deRham ⋙ colourPullback (deRhamMap Φ) ⋙ colourPullback (deRhamMap j) ≅
      hoPull (deRhamMap ι) ⋙ toSheafColours _ ⋙ colourPullback (deRhamMap r) :=
    Functor.isoWhiskerLeft _ (eqToIso (c j Φ).symm ≪≫ a ≪≫ eqToIso (c r ι)) ≪≫
      Functor.isoWhiskerRight (toSheafColoursIso (deRhamMap ι)).symm
        (colourPullback (deRhamMap r))
  exact ⟨eqToIso (congrArg ((toSheafColours _ ⋙ colourPullback (deRhamMap Φ)) ⋙ ·)
    (sheafValues_pull _).symm) ≪≫ Functor.isoWhiskerRight e (sheafValues _)⟩

variable (hr : IsPointEquivalence r) {M N : StableHomotopy (isStableCategory_qcoh Z.deRham)}
  {f g : M ⟶ N}

include α hr

/-- **Maps of crystals are isomorphisms on a part** if and only if their values are. -/
theorem isIso_map_crystalValues_iff :
    IsIso ((SegalFibration.mapHo (pullValues (deRhamMap j))).map ((crystalValues Φ).map f)) ↔
      IsIso ((hoPull (deRhamMap ι)).map f) := by
  obtain ⟨e⟩ := nonempty_crystalValues_comp_iso α
  have := isEquivalence_toSheafColours_comp hr
  exact (NatIso.isIso_map_iff e f).trans (isIso_iff_of_reflects_iso _
    ((toSheafColours T.deRham ⋙ colourPullback (deRhamMap r)) ⋙ sheafValues _))

/-- **Maps of crystals agree on a part** if and only if their values do. -/
theorem map_crystalValues_eq_iff :
    (SegalFibration.mapHo (pullValues (deRhamMap j))).map ((crystalValues Φ).map f) =
        (SegalFibration.mapHo (pullValues (deRhamMap j))).map ((crystalValues Φ).map g) ↔
      (hoPull (deRhamMap ι)).map f = (hoPull (deRhamMap ι)).map g := by
  obtain ⟨e⟩ := nonempty_crystalValues_comp_iso α
  have := isEquivalence_toSheafColours_comp hr
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    ((toSheafColours T.deRham ⋙ colourPullback (deRhamMap r)) ⋙ sheafValues _).map_injective.eq_iff
  · exact (NatIso.naturality_1 e f).symm.trans
      ((congrArg (e.inv.app M ≫ · ≫ e.hom.app N) h).trans (NatIso.naturality_1 e g))
  · exact (NatIso.naturality_2 e f).symm.trans
      ((congrArg (e.hom.app M ≫ · ≫ e.inv.app N) h).trans (NatIso.naturality_2 e g))

end Images

section Parts

variable {k : Type u} [CommRing k] {P Z : ClassicalPrestack k}
  {Φ : P.toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- **Equivalences on parts.** -/
theorem isPointEquivalence_restrictPoints (hΦ : IsPointEquivalence Φ) {S : ObjectProperty P.obj}
    {hS : ∀ {x y : P.obj}, (x ⟶ y) → S x → S y} {T : ObjectProperty Z.obj}
    {hT : ∀ {x y : Z.obj}, (x ⟶ y) → T x → T y} (h : ∀ x, S x ↔ T (Φ.obj x)) :
    IsPointEquivalence (restrictPointsLift (hP := hT) ((restrictPointsι P S hS).comp Φ)
      fun z => (h z.obj).1 z.property) := by
  refine isPointEquivalence_restrictPointsLift (fun _ _ => ⟨fun _ _ e =>
    ObjectProperty.hom_ext _ ((hΦ.1 _ _).1 e), fun m => ?_⟩) _ fun y hy => ?_
  · obtain ⟨f, hf⟩ := (hΦ.1 _ _).2 m
    exact ⟨ObjectProperty.homMk f, hf⟩
  · obtain ⟨x, φ, hφ⟩ := hΦ.2 y
    have : IsIso φ := LanglandsTheory.BunPicard.isIso_of_isHomLift_id Z (R := Z.p.obj y) φ
    exact ⟨⟨x, (h x).2 (hT (inv φ) hy)⟩, φ, hφ⟩

end Parts

section Whole

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ)

/-- **Chains over the Hecke map** are those by which the colour acts at all labels of the module. -/
theorem isPointEquivalence_toWholeAction :
    IsPointEquivalence (rootedCurveTransport L (toWholeAction n)) := by
  have h := isStep_colourAction.{u} (id : Fin (n + 1) → Fin (n + 1))
  have h₁ : IsPointEquivalence (chainEnds L h) := (isPointEquivalence_chainRoots L h).comp
    (IsPointEquivalence.fiberProductFst (rootedModificationPoints L)
      ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩)
  exact .of_comp_hom h₁ (isPointEquivalence_chainEnds L n) (invTransformation
    (chainEndsTransport L h (isStep_heckeMap n) (start_eq_lift (toWholeAction n) fun _ => rfl)
      (finish_eq_lift (toWholeAction n) fun _ => rfl) fun _ => rfl))

end Whole

section Kernels

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) (n : ℕ)

/-- The chain for the first group on the curve, by which one colour acts. -/
abbrev stepCurve : (imagedPairs i hG hM (mapOperation (heckeMap n))).toBasedCategory ⥤ᵇ
    (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).toBasedCategory :=
  (imagedCurve i hG hM _).comp (rootedCurveTransport L' (toWholeAction n))

/-- **The sheaves of kernels**: crystals on the chains for the first group are read where a colour
acts. -/
abbrev kernelSheaves : StableHomotopy
      (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).deRham) ⥤
    ((truncation 2).obj (ImagedTuples (InducedPair.exists_isHomLift (i := i) hG hM)
      (InducedPair.existsUnique_factor (i := i) hG hM)
        (mapOperation (heckeMap.{u + 1} n)).toOperationObj)).HomotopyCategory :=
  toSheafColours _ ⋙ colourPullback (deRhamMap (stepCurve i hG hM n)) ⋙ sheafValues _

omit [CharZero k] in
/-- Chains by which one colour acts are chains on the curve. -/
theorem isPointEquivalence_stepCurve : IsPointEquivalence (stepCurve i hG hM n) :=
  (isPointEquivalence_imagedCurve i hG hM _).comp (isPointEquivalence_toWholeAction L' n)

/-- **Maps of the sheaves of kernels are maps of kernels.** -/
theorem isKernelFunctor_kernelSheaves : IsKernelFunctor (kernelSheaves i hG hM n) where
  isHomLift_map _ := isHomLift_sheafValues_map _
  existsUnique hf := existsUnique_crystalValues_map_eq (isPointEquivalence_stepCurve i hG hM n) hf

variable {n}

/-- **A map of kernels is an isomorphism where a degree is lost** if and only if its sheaf is. -/
theorem isIso_restrict_kernelSheaves_iff (W : FDComod.{u, u} k H') (w : ℤ)
    {M N : StableHomotopy
      (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).deRham)}
    {f : M ⟶ N} :
    IsIso ((restrictImaged (restrictPairsι i hG hM (losesStep L' n W w) losesStep.of_hom)).map
      ((kernelSheaves i hG hM n).map f)) ↔
        IsIso ((hoPull (deRhamMap (losesDegreeι L' id W w))).map f) :=
  isIso_map_crystalValues_iff (Φ := stepCurve i hG hM n)
    (j := restrictPairsι i hG hM (losesStep L' n W w) losesStep.of_hom)
    (ι := losesDegreeι L' id W w) (𝟙 _)
    (isPointEquivalence_restrictPoints
      (hS := fun m => losesStep.of_hom ((imagedCurve i hG hM (mapOperation (heckeMap n))).map m))
      (isPointEquivalence_stepCurve i hG hM n) fun _ => Iff.rfl)

end Kernels

end SatakeTheory.MainEquivalence

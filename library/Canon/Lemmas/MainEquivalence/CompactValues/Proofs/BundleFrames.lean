import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.TruncatedCharts
import Canon.Lemmas.MainEquivalence.CurveBundle.Proofs.QuasiCompactTwist
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.EvaluationFrames
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.FramePairs
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees

/-!
# Half-twisted crystals on frames

Let `U` be an open part, with finitely many charts, of the square roots of a line bundle on the
stack of the bundles of a reductive group on a curve.  On the frames of a vector bundle the
truncations of compact half-twisted crystals become compact over `U`, and every crystal on the
square roots is built from direct images from the frames.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_chartRestriction_restrictCrystals`
* `SatakeTheory.MainEquivalence.exists_frames`: the frames.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  ClassicalLanglands LanglandsStatement HopfAlgebra SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **The restriction of a crystal to a part** is compact at a point if the crystal is. -/
theorem factorsFiniteSums_chartRestriction_restrictCrystals {k : Type u} [Field k] [CharZero k]
    {W : ClassicalPrestack k} {O : ObjectProperty W.obj} (hO : ∀ {a b : W.obj}, (a ⟶ b) → O a → O b)
    (z : (restrictPoints W O hO).obj) {M : StableHomotopy (isStableCategory_qcoh W.deRham)}
    (hM : factorsFiniteSums.{u} _ ((chartRestriction z.obj).obj M)) :
    factorsFiniteSums.{u} _ ((chartRestriction z).obj ((restrictCrystals O hO).obj M)) := by
  let Φ := restrictPointsι W O hO
  let e := 𝟙 (pointSpec z)
  let e' : (algSpec (CommRingCat.of k)).obj (Opposite.op (W.p.obj (Φ.obj z))) ⟶ pointSpec z := e
  have : IsIso e' := inferInstanceAs (IsIso e)
  have h : InfinityCat.AreNaturallyEquivalent
      (Prestack.underlyingPullback (deRhamMap Φ) ≫ Frame.pointRestriction _ z)
      (Frame.pointRestriction W z.obj) :=
    Frame.areNaturallyEquivalent_pointFunctor_comp Φ e e'
      ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W.deRham)
    (hD := isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at i
  exact (factorsFiniteSums.{u} _).prop_of_iso (i.app M).symm hM

/-- **Frames on which half-twisted crystals are compact**: over an open part with finitely many
charts the truncations of compact half-twisted crystals become compact on the frames of a vector
bundle. -/
theorem exists_frames {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hG : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
    {U : ObjectProperty (squareRootGerbe L).obj} (hU : (squareRootGerbe L).IsOpenPart U)
    (hU' : (squareRootGerbe L).IsQuasiCompactPart U) :
    ∃ (F : (squareRootGerbe L).obj ⥤ Type u) (l : List ℤ),
      Prestack.HasPointwisePushforward (deRhamMap (elementsProj (squareRootGerbe L) F)) ∧
      (∀ d ∈ l, 0 < d) ∧
      HasIteratedFibres (ofHalfTwisted L ⋙ pullbackCrystals (elementsProj (squareRootGerbe L) F))
        l ∧
      ∀ K, factorsFiniteSums.{u} _ K → ∀ b : ℤ, factorsFiniteSums.{u} _
        ((restrictCrystals (X := (squareRootGerbe L).elementsPrestack F)
          (fun a => U ((elementsProj (squareRootGerbe L) F).obj a))
          fun f => hU.of_hom ((elementsProj (squareRootGerbe L) F).map f)).obj
          ((pullbackCrystals (elementsProj (squareRootGerbe L) F)).obj
            ((ofHalfTwisted L).obj (((halfTwistedTStructure hG L).truncGE b).obj K)))) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨⟨n, c, σ, hc, hσ, hdet, htop⟩, -, ⟨μ, hμ⟩, _⟩ := hG.exists_representation
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨m, hm⟩ := exists_forall_surjective_cech hG C hc L hU hU'
  obtain ⟨a, ha⟩ := Joint.exists_isFrameLength C.toTwoChartCurve hc hdet hμ htop (m + 1)
  have hUP : U ≤ vanishingPart C L (m + 1) c := fun y hy => by
    simpa only [vanishingPart, add_sub_cancel_right] using hm y hy
  let d := (2 * (m + 1)).toNat + 1
  have hd : 2 * (m + 1) < d := by omega
  have := finite_quotient_span_s_pow C.toTwoChartCurve d
  let V := (evaluationBundle C hc (Ideal.span {C.toTwoChartCurve.s ^ d})).onGerbe L
  obtain ⟨l, hl, hV⟩ := StackBundle.exists_hasIteratedFibres_prod
    (hasSmoothCharts_squareRootGerbe hG L) V (rootBundle L)
  refine ⟨FunctorToTypes.prod V.frames (rootBundle L).frames, l,
    hasPointwisePushforward_elementsProj
      (V.hasSmoothElements_frames.prod (rootBundle L).hasSmoothElements_frames), hl, ?_,
    fun K hK b => factorsFiniteSums_restrict_elements (vanishingPart_of_hom C hc L (m + 1))
      hU.of_hom (hU.cutOut fun a _ => exists_finiteType_squareRootGerbe hG L a) hUP
      (factorsFiniteSums_evaluationFrames C hc L ha hσ hμ htop hd fun z hz hz' => ?_)⟩
  · simpa using (HasIteratedFibres.of_fullyFaithful (ofHalfTwisted L)).comp _ hV
  · exact factorsFiniteSums_chartRestriction_restrictCrystals _ z
      (factorsFiniteSums_chartRestriction_truncGE hG ⟨z.obj, hz, hz'⟩ hK
        (isReadOn_halfTwistedTStructure hG L) b)

end SatakeTheory.MainEquivalence

end

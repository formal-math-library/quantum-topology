/-
The signed count of the strips of a regular family, modulo two.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport.Sanity
import Canon.Lemmas.FloerTheory.Naturality.ContinuationRegular
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Finiteness
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Models.StatementNotions.SignedPerturbation.ConstantFamily

/-!
# Signed counts modulo two

Every strip of index zero of a regular family has a sign for a coherent system of orientations.  On
an admissible diagram the strips that miss the basepoint are finitely many, so their signed count
reduces to the count modulo two.

## Main results

* `StatementNotions.ConstantStrips.exists_setOf_hasStripSign`: the signs.
* `StatementNotions.ConstantStrips.signedStripCount_mod_two`: the counts.
-/

open scoped Manifold ContDiff ENNReal
open FarFloer.ContactIndependence FloerAnalysis FloerAnalysis.Continuation HeegaardFloer Metric Set
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace StatementNotions.ConstantStrips

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}

/-- The paths of a transverse family are a transverse family. -/
theorem isTransverseStripFamily_familyPaths
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K)
    (h : IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :
    IsTransverseStripFamily (fun s t => familyPaths K J t s) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) := by
  intro x hx y hy φ u hu
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu
  obtain ⟨r, hr, hm, hl, hs⟩ := h x hx y hy φ u ⟨hK.1, hW, hφ, hsm, fun z hz => by
    have h1 := heq z hz
    simpa only [familyPaths, if_pos (MultiplicityPositive.stripCoordinate_mem_Icc hz)] using h1⟩
  have hop := familyOperator_familyPaths r K J
  refine ⟨r, hr, hm, fun ξ hξ p hp => ?_, hop ▸ hs⟩
  rw [hop]
  simpa only [familyPaths, if_pos (Ioo_subset_Icc_self hp.1), pathInChart] using hl ξ hξ p hp

/-- **Every strip of index zero of a transverse family has a sign.** -/
theorem exists_setOf_hasStripSign (hd : 0 < D.genus + 1 - 1) (o : D.Orientations)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (htr : IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) :
    ∃ σ : ℤˣ, {ε : ℤ | HasStripSign o J K T φ u ε} = {(σ : ℤ)} := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h := isPathJoining_familyPaths hK
  have hP : ∀ t, (data D hd).IsPath (familyPaths K J t) := isPath_familyPaths hK
  have hS : IsStraightJoining (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd))
      (familyPaths K J) (|T| + 1) := ⟨isTamedJoining_familyPaths hK,
    fun t _ hz => TorusChart.exists_straightening_lower (data D hd).toNearlySymmetricData (hP t) hz,
    fun t _ hz => TorusChart.exists_straightening_upper (data D hd).toNearlySymmetricData (hP t) hz⟩
  have hu' := mem_discs_familyPaths hK hu
  have hm := FloerTheory.ContinuationEdge.isRegularMember_of_isTransverseStripFamily (p := 3)
    (data D hd) hp hp' h hP hS (isTransverseStripFamily_familyPaths hK htr) x y hu'
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hm
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds (data D hd) h hP hu'
  have hf := isDecayingSection_rep hc hsm hends hξ
  have hbij := bijective_fderiv_equation_of_isRegularMember h hP hp hp' hu' hm
    (fun _ _ _ _ _ _ hc _ hξ hs =>
      (finrank_ker_of_surjective h hP hp hp' hu' hc hξ hs hφ).imp id Nat.cast_eq_zero.1) hc hξ
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori_of_analyticDiagram D
  obtain ⟨r, hr, he⟩ : ∃ r : StripRep (D.genus + 1 - 1) D.SymProduct,
      FarFloer.Signs.IsMemberRep (familyPaths K J) φ u 0 r ∧
      (Orientation.noBorder _).IsFraming (familyOperator r fun s t => familyPaths K J t s)
        (stripSections _) (stripTargets _) (stripForms _) := by
    have hr := FarFloer.Signs.isMemberRep_chartMember (τ := 0) hS hc hu' hf (by
      rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
    simp only [add_zero] at hr
    have he := hS.isFraming_memberRep_noBorder hp hp' hF hc hu'.2.choose hf
      (fun q hq => hξ.2 q hq) hbij
    rw [← Orientation.familyOperator_eq_fieldOperator] at he
    exact ⟨_, hr, he⟩
  have hop := familyOperator_familyPaths r K J
  have hl : IsFamilyLinearization r K := fun η hη q hq => by
    have h := hr.linearization η hη q hq
    simp only [add_zero] at h
    rw [hop] at h
    simpa only [familyPaths, if_pos (Ioo_subset_Icc_self hq.1), pathInChart] using h
  obtain ⟨⟨ε, hε, huniq⟩, hone⟩ := FloerTheory.OrientationTransport.existsUnique_hasStripSign (o := o)
    hK hJ hu hr.isOver (fun q hq => by
      rw [hr.map_eq q hq, add_zero, Transverse.diskExtension_stripPoint]) hl
    ((Orientation.eq_noBorder rfl rfl : emptyBorder _ = Orientation.noBorder _) ▸ hop ▸ he)
  have hset : {ε : ℤ | HasStripSign o J K T φ u ε} = {ε} :=
    eq_singleton_iff_unique_mem.2 ⟨hε, huniq⟩
  rcases hone ε hε with rfl | rfl
  exacts [⟨1, hset⟩, ⟨-1, hset⟩]

/-- **The signed count reduces to the count modulo two** of the strips that miss the basepoint, for
a regular family on an admissible diagram. -/
theorem signedStripCount_mod_two (hadm : D.IsAdmissible) (o : D.Orientations)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hR : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) (x y : D.Generator) :
    (signedStripCount D.basepoint o J K T x y 0 : ZMod 2) =
      continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1 y.1 0 := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · rw [signedStripCount_of_eq_zero hd _ _ _ o hJ,
      FloerTheory.ContinuationEdge.continuationCount_of_eq_zero hd, if_pos rfl, if_pos rfl,
      Int.cast_one]
  refine OrientationTransportSanity.signedStripCount_mod_two D.basepoint o J K T x y 0 ?_
    fun φ hφ u hu => exists_setOf_hasStripSign hd o hK hJ hR.1 ((hφ.1 0).2 rfl) hu
  have hι := D.isDiagram.complexStructure
  have hadm' : (pointed D hd).IsAdmissible := by
    refine Diag.isAdmissibleDiagram_of_image hι.isEmbedding ?_
    rw [image_univ, hι.range_eq, ← range_comp]
    rwa [show range (D.inclusion ∘ fun _ : Fin 1 => D.basepoint) = {D.inclusion D.basepoint} from
      range_const]
  have hfin := finite_classes_of_isAdmissible (A := data D hd) (isPathJoining_familyPaths hK)
    (isPath_familyPaths hK) hadm' x y
  refine (hfin.biUnion (t := fun φ => {u | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
    u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ}) fun φ _ => ?_).subset ?_
  · by_cases h0 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0
    · exact (hR.2 x.1 x.2 y.1 y.2 φ h0).subset fun u hu => hu.2
    · exact finite_empty.subset fun u hu => h0 hu.1
  · rintro u ⟨φ, hφ, hu⟩
    exact mem_biUnion ⟨fun _ => hφ.2, u, mem_discs_familyPaths hK hu⟩ ⟨(hφ.1 0).2 rfl, hu⟩

end StatementNotions.ConstantStrips

end

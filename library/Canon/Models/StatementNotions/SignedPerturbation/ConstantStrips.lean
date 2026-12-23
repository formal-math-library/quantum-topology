/-
The constant strip at a generator has the sign one for every family.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.StripSignUnique
import Canon.Lemmas.FloerApplications.Signs.MemberLinearisation
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FloerTheory.ContinuationTests.ConstantFamily
import Canon.Lemmas.FloerTheory.OrientationTransport.StripSign
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Models.StatementNotions.SignedPerturbation.LowDiscs

/-!
# Constant strips of families

The constant strip at a generator lies in the moduli space of every family of almost complex
structures.  Its linearised operator is that of a constant strip for one path, so its sign for a
coherent system of orientations is one.

## Main results

* `StatementNotions.ConstantStrips.hasStripSign_const`: the sign of the constant strip.
* `StatementNotions.ConstantStrips.signedStripCount_eq_ite`: the signed count for a family whose
  strips of index zero are constant.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Continuation FloerAnalysis.TR

noncomputable section

namespace StatementNotions.ConstantStrips

section Chart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {x : X} {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
  (h0 : (0 : Fin d → ℂ) ∈ G.source)
  (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target)
  (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)

include h0 hGt hG hG' in
/-- Along the constant strip the frame of the turned chart does not depend on time. -/
theorem fibreDeriv_turnedChart (s t t' : ℝ) :
    GLUB.fibreDeriv (turnedChart x G) ((s, t), 0) =
      GLUB.fibreDeriv (turnedChart x G) ((s, t'), 0) := by
  let c : (ℝ × ℝ) × (Fin d → ℂ) := ((0, t' - t), 0)
  have hs : turnedChart x G = turnedChart x G ∘ fun q => q + c := funext fun q => by
    simp [turnedChart, c]
  have hq : ((s, t), (0 : Fin d → ℂ)) + c = ((s, t'), 0) := by simp [c]
  have hm : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) (turnedChart x G)
      (((s, t), (0 : Fin d → ℂ)) + c) :=
    (turnedChart_facts hGt hG hG' (by rw [hq]; simpa using h0)).1.mdifferentiableAt (by simp)
  have hd : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))
      (fun q => q + c) ((s, t), (0 : Fin d → ℂ)) (ContinuousLinearMap.id ℝ _) :=
    ((hasFDerivAt_id _).add_const c).hasMFDerivAt
  have h := HasMFDerivAt.comp (f := fun q => q + c) ((s, t), (0 : Fin d → ℂ)) hm.hasMFDerivAt hd
  rw [← hs] at h
  unfold GLUB.fibreDeriv GLUB.flatDeriv
  rw [h.mfderiv, hq]
  rfl

include h0 hGt hG hG' in
/-- Along the constant strip the term of order zero is the same for all paths. -/
theorem chartPotential_turnedChart (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (p : ℝ × ℝ) :
    Transverse.chartPotential (turnedChart x G) J (fun _ => 0) p =
      CR.diagTerm (fun k _ => halfAngles d k) (0, 0) := by
  have hz : quarterTurn d p.1 0 ∈ G.source := by simpa using h0
  have hev : (fun v => GLUB.chartB (turnedChart x G) J (p, v)) =ᶠ[𝓝 (0 : Fin d → ℂ)]
      CR.diagTerm (fun k _ => halfAngles d k) (0, 0) := by
    filter_upwards [(G.open_source.preimage (quarterTurn d p.1).continuous).mem_nhds hz] with v hv
    exact (turnedChart_coefficients hGt hG hG' (J := J) (q := (p, v)) hv).1
  unfold Transverse.chartPotential
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]
  ext v
  simp

end Chart

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- A representative of the constant strip. -/
theorem exists_static_rep (x : D.Generator) {J₀} (hJ₀ : A.IsPath J₀) :
    ∃ r : StripRep D.d (SymmetricProductSpace D.Surface D.d),
      (∀ p, r.map p = x.1) ∧
      (∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧ r.frame p = r.frame (p.1, t) ∧
        r.coframe p = r.coframe (p.1, t) ∧ r.potential p = r.potential (p.1, t)) ∧
      ∀ K T, IsStraightJoining (lowerTorus D) (upperTorus D) K T → (∀ t, A.IsPath (K t)) →
        (∀ hW : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 x.1 (ContinuousMap.const _ x.1),
          r.IsOver (Quot.mk _ ⟨_, hW⟩ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 x.1)) ∧
        IsFamilyLinearization r (fun s t => K t s) ∧
        (noBorder D.d).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
          (stripSections D.d) (stripTargets D.d) (stripForms D.d) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h2 : (2 : ℝ≥0∞) < 4 := by norm_num
  have h4 : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨G, h0, hG0, hGt, hG, hG', hα, hβ, htame⟩ := exists_tamedCoordinates A x hJ₀
  obtain ⟨Ψ, V, W, ρ, hchart, -, hzero⟩ :=
    exists_isDiscChart_turnedChart h0 hG0 hGt hG hG' hα hβ
  set Φ := turnedChart x.1 G
  have hr : ∀ K, memberRep Φ K (fun _ => 0) = memberRep Φ (fun _ => J₀) fun _ => 0 := fun K => by
    unfold memberRep
    congr 3
    exact funext fun p => (chartPotential_turnedChart h0 hGt hG hG' _ p).trans
      (chartPotential_turnedChart h0 hGt hG hG' _ p).symm
  have hrep : CR.rep (0 : StripSections D.d 4) = fun _ => 0 := funext fun q => by simp
  have hf : IsDecayingSection ρ fun _ : ℝ × ℝ => (0 : Fin D.d → ℂ) :=
    ⟨HasUniformDerivBounds.of_const (C := 0) fun _ => by simp, ⟨0, hchart.radius_pos, by simp⟩,
      fun _ _ _ _ => rfl, 1, one_pos, 0, by simp⟩
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  refine ⟨memberRep Φ (fun _ => J₀) fun _ => 0, hzero, fun p t => ?_, fun K T hS hK => ?_⟩
  · have hd := fibreDeriv_turnedChart h0 hGt hG hG' p.1 p.2 t
    refine ⟨(hzero _).trans (hzero _).symm, hd, congrArg ContinuousLinearMap.inverse hd, ?_⟩
    exact (chartPotential_turnedChart h0 hGt hG hG' _ _).trans
      (chartPotential_turnedChart h0 hGt hG hG' _ _).symm
  rw [← hr K]
  have hu : ∀ q ∈ HeegaardFloer.strip, stripForm (ContinuousMap.const _ x.1) q = Φ (q, 0) :=
    fun q _ => (hzero q).symm ▸ by simp [stripForm, diskExtension]
  have hW : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 x.1 (ContinuousMap.const _ x.1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  refine ⟨fun hW => hS.isOver hchart hf hW hu,
    FarFloer.Signs.isFamilyLinearization_chartMember hS.toIsTamedJoining hchart hf fun p hp => ?_,
    ?_⟩
  · have hB := (turnedChart_coefficients hGt hG hG' (J := K p.2) (q := (p, (0 : Fin D.d → ℂ)))
      (by simpa using h0)).1
    rw [hB]
    simp
    rfl
  · have hbij := (isRegularZero_turnedChart (K := K) h0 hGt hG hG' h2 h4
      ((by norm_num : (0 : ℝ) ≤ 0 + 1).trans (le_max_left _ T)) (hS.isStripCoeff hchart)
      fun t => htame (K t) (hK t)).2
    have := hS.isFraming_memberRep_noBorder h2 h4 hF hchart hW (ξ := 0) (hrep ▸ hf)
      (by rw [hrep]; exact hu) hbij
    rw [hrep] at this
    exact this

section Diagram

open FarFloer.ContactIndependence
open FloerAnalysis.AnalyticBridge (pointed data)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {om : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram om}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}

/-- The paths of a family of nearly symmetric structures are nearly symmetric. -/
theorem isPath_familyPaths
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (t : ℝ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (familyPaths K J t) := by
  refine ⟨⟨fun s hs p v => ?_, ?_⟩, fun s hs x hx v => ?_, fun s hs p hp v w hv he => ?_⟩
  · simp only [familyPaths, if_pos hs]
    exact hK.1.1 s hs t p v
  · exact (hK.1.2.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk
      contMDiff_snd).contMDiffOn fun a ha => ⟨⟨ha.1, mem_univ t⟩, mem_univ _⟩).congr
      fun a ha => by simp only [familyPaths, if_pos ha.1, Function.comp_apply]
  · simp only [familyPaths, if_pos hs]
    exact (hK.2 s hs t).1.1.2.2.1 0 (left_mem_Icc.2 zero_le_one) x hx v
  · simp only [familyPaths, if_pos hs] at he
    exact (hK.2 s hs t).1.1.2.2.2 0 (left_mem_Icc.2 zero_le_one) p hp v w hv he

/-- The representative of the constant strip at a generator of a diagram. -/
theorem exists_static_rep_diagram (hd : 0 < D.genus + 1 - 1)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (x : D.Generator) :
    ∃ r : StripRep (D.genus + 1 - 1) D.SymProduct, (∀ p, r.map p = x.1) ∧
      (∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧ r.frame p = r.frame (p.1, t) ∧
        r.coframe p = r.coframe (p.1, t) ∧ r.potential p = r.potential (p.1, t)) ∧
      ∀ L S, IsTamedJoining (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) L S →
        (∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric (L t)) →
        (∀ hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
          (ContinuousMap.const _ x.1), r.IsOver (Quot.mk _ ⟨_, hW⟩ :
            WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)) ∧
        IsFamilyLinearization r (fun s t => L t s) ∧
        (emptyBorder (D.genus + 1 - 1)).IsFraming (familyOperator r fun s t => L t s)
          (stripSections _) (stripTargets _) (stripForms _) := by
  let A := (data D hd).toNearlySymmetricData
  obtain ⟨r, hmap, hst, hr⟩ := exists_static_rep A x hJ
  refine ⟨r, hmap, hst, fun L S hL hp => ?_⟩
  obtain ⟨hover, hlin, hfr⟩ := hr L S ⟨hL,
    fun t _ hz => TorusChart.exists_straightening_lower A (hp t) hz,
    fun t _ hz => TorusChart.exists_straightening_upper A (hp t) hz⟩ hp
  rw [← familyOperator_eq_fieldOperator] at hfr
  exact ⟨hover, hlin, (eq_noBorder rfl rfl : emptyBorder _ = noBorder _) ▸ hfr⟩

/-- **The constant strip at a generator has the sign one**, for every family. -/
theorem hasStripSign_const (hd : 0 < D.genus + 1 - 1) (o : D.Orientations)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {x : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1}
    (hu : ContinuousMap.const _ x.1 ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 φ) :
    HasStripSign o J K T φ (ContinuousMap.const _ x.1) 1 := by
  have hP := isPath_familyPaths hK
  have hL := isTamedJoining_familyPaths hK
  obtain ⟨r, hmap, hst, hr⟩ := exists_static_rep_diagram hd hJ x
  obtain ⟨-, hW, rfl, -⟩ := id hu
  obtain ⟨hover, hlin, hfr⟩ := hr _ _ hL hP
  have hfJ : (emptyBorder _).IsFraming (r.operator J) (stripSections _) (stripTargets _)
    (stripForms _) := (hr _ _ ((D.isTamedPath hJ).isTamedJoining 0) fun _ => hJ).2.2
  have hcut : ∀ τ, (emptyBorder _).IsFraming (familyOperator r (cutPath K T τ)) (stripSections _)
      (stripTargets _) (stripForms _) := fun τ => by
    have h := (hr _ _ (isTamedJoining_cutClock hL (sweepTime T τ)) fun _ => hP _).2.2
    convert h using 1
    funext ξ p
    simp only [familyOperator, StripRep.operator, cutPath, cutFamily, cutClock]
    split
    · next hp => simp only [familyPaths, if_pos hp.1]
    · rfl
  have hop := familyOperator_familyPaths r K J
  obtain ⟨σ, hσ⟩ := FloerTheory.OrientationTransport.exists_transportSign_cutPath hK (hover hW)
    (emptyBorder _) (emptyBorder _)
  have hσ1 : σ = 1 := by
    have hD : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : sectionSubmodule (D.genus + 1 - 1) =>
        familyOperator r (cutPath K T τ) u := fun τ hτ => (hσ.1 τ hτ).isLinearMap
    have hσ' : TransportSign (fun τ => familyOperator r (cutPath K T τ))
        (sectionSubmodule (D.genus + 1 - 1) : Set _) (targetSubmodule (D.genus + 1 - 1))
        (stripForms _) (emptyBorder _) (emptyBorder _) σ := hσ
    have h1 := FarFloer.Taubes.transportSign_eq_mul hD hσ'
      (hσ'.isUnit hD (hcut 0) (hcut 1)).ne_zero rfl fun τ _ => hcut τ
    have h2 : ∀ τ ∈ Icc (0 : ℝ) 1, relSign (familyOperator r (cutPath K T τ))
        (sectionSubmodule (D.genus + 1 - 1) : Set _) (targetSubmodule (D.genus + 1 - 1))
        (stripForms _) (emptyBorder _) (emptyBorder _) = 1 := fun τ hτ =>
      relSign_self (hcut τ) (sectionSubmodule _).zero_mem (targetSubmodule _).zero_mem
        (hD τ hτ).map_zero
    rw [h1, h2 0 (left_mem_Icc.2 zero_le_one), h2 1 (right_mem_Icc.2 zero_le_one), one_mul]
  refine ⟨hJ, hu, r, emptyBorder _, σ, hover hW, fun p _ => ?_, ?_, hop ▸ hfr, hfJ, hσ, ?_⟩
  · rw [hmap]
    simp [diskExtension]
  · intro ξ hξ p hp
    have h := hlin ξ hξ p hp
    rw [hop] at h
    simpa only [familyPaths, if_pos (Ioo_subset_Icc_self hp.1), pathInChart] using h
  · rw [hσ1, one_mul]
    exact (sign_noBorder o hJ (hover hW) hst hfJ).symm

/-- **A family whose strips of index zero are constant counts the identity.** -/
theorem signedStripCount_eq_ite (hd : 0 < D.genus + 1 - 1) (o : D.Orientations)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {G : Set D.Generator} (hconst : ∀ x ∈ G, ∀ y ∈ G,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ c, u c = x.1)
    [DecidableEq G] (x y : G) (n : ℤ) :
    signedStripCount D.basepoint o J K T x.1 y.1 n = if y = x ∧ n = 0 then 1 else 0 := by
  classical
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hz := fun j => DiagramClasses.basepoint_notMem D.isDiagram
    (a := D.lower) (b := D.upper) (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint)
    (fun _ => rfl) 0 j
  -- the constant strip and its class
  set c : C(closedBall (0 : ℂ) 1, D.SymProduct) := ContinuousMap.const _ x.1.1
  have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 x.1.1 c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.1.2.1, fun _ _ _ => x.1.2.2⟩
  set ι : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 x.1.1 :=
    Quot.mk _ ⟨c, hW⟩
  have hrefl := CPT.classEquiv_mk_of_forall_eq x.1.2 hW fun _ => rfl
  have hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      ι 0 := by
    have h := MaslovSplice.maslovIndex_refl ha hb hab x.1.2
    rwa [(Equiv.symm_apply_eq _).2 hrefl.symm] at h
  have hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint ι 0 :=
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (fun k => (hz k).1) x.1.2 hrefl
  have hu : ∀ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1}
      {u}, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 φ → y = x ∧ u = c := fun h0 hu =>
    have h := hconst x x.2 y y.2 _ h0 _ hu
    ⟨Subtype.ext (Subtype.ext ((hu.2.choose.2.1 StripPath.topPoint rfl).symm.trans (h _))),
      ContinuousMap.ext h⟩
  unfold signedStripCount
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hev : ∀ w ∈ ball (0 : ℂ) 1, diskExtension c w = y.1.1 := fun w hw => by
      simp [c, diskExtension, dif_pos (ball_subset_closedBall hw)]
    have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1.1 y.1.1 ι := by
      refine ⟨hK.1, hW, rfl, contMDiffOn_const.congr hev, fun w hw => ?_⟩
      rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hev).mfderiv_eq, mfderiv_const]
      exact (map_zero (K (stripCoordinate w) (stripTime w) _)).symm
    refine (finsum_eq_single _ ι fun φ hφ => ?_).trans ((if_pos ⟨fun μ => ⟨fun h' =>
      (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique h' hμ, fun e => e ▸ hμ⟩,
      fun m => ⟨fun h' => DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1)
        (fun k => (hz k).2) h' hm, fun e => e ▸ hm⟩⟩).trans ?_)
    · refine ite_eq_right_iff.2 fun hφP => finsum_mem_eq_zero_of_forall_eq_zero fun u hu' => ?_
      obtain ⟨-, rfl⟩ := hu ((hφP.1 0).2 rfl) hu'
      exact absurd (hu'.2.choose_spec.1.symm.trans hmem.2.choose_spec.1) hφ
    · rw [eq_singleton_iff_unique_mem.2 ⟨hmem, fun u hu' => (hu hμ hu').2⟩, finsum_mem_singleton]
      have h1 := hasStripSign_const hd o hK hJ hmem
      exact (congrArg (fun S : Set ℤ => ∑ᶠ ε ∈ S, ε) (eq_singleton_iff_unique_mem.2 ⟨h1, fun ε hε =>
        hasStripSign_unique hK hε h1⟩)).trans finsum_mem_singleton
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ite_eq_right_iff.2 fun hφ =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu' => ?_
    obtain ⟨rfl, rfl⟩ := hu ((hφ.1 0).2 rfl) hu'
    obtain ⟨-, _, rfl, -⟩ := hu'
    exact absurd ⟨rfl, ((hφ.2 0).1 hm).symm⟩ h

end Diagram

end StatementNotions.ConstantStrips

end

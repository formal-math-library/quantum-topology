import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.RegionChart

/-!
# The regions off a pants decomposition are pairs of pants

A region off a pants decomposition with at least two curves has exactly three ends: with one end
its curve would bound a disc, with two its curves would be one curve or cobound an annulus, and
with four or more a circle of its chart round two of the holes would bound neither a disc nor an
annulus with one of the curves. So it is the interior of a round disc with two round holes.

## Main definitions

* `Canon.pantsHoles`: the centres of the holes of the standard pair of pants.

## Main results

* `Canon.CappedRegion.numEnds_eq_three`: every region has three ends;
* `Canon.SimpleDiagram.IsPantsDecomposition.exists_pantsChart`: the chart of a region.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- The unit vector of the first axis of the plane. -/
def planeAxis : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Points of the axis are as far apart as their abscissas. -/
lemma dist_smul_planeAxis (a b : ℝ) : dist (a • planeAxis) (b • planeAxis) = |a - b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, planeAxis, PiLp.norm_single]
  simp

/-- A point of the axis has the absolute value of its abscissa as norm. -/
lemma dist_smul_planeAxis_zero (a : ℝ) : dist (a • planeAxis) 0 = |a| := by
  simpa using dist_smul_planeAxis a 0

/-- The centres of the two holes of the standard pair of pants. -/
def pantsHoles : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i =>
  (![3 / 2, -3 / 2] i : ℝ) • planeAxis

/-- The holes lie in the disc of radius three, well apart. -/
lemma pantsHoles_separated : (∀ i, ball (pantsHoles i) 1 ⊆ ball 0 3) ∧
    Pairwise (Disjoint on fun i => ball (pantsHoles i) (1 : ℝ)) := by
  refine ⟨fun i => ball_subset_ball' ?_, fun i j hij => ball_disjoint_ball ?_⟩
  · rw [pantsHoles, dist_smul_planeAxis_zero]
    fin_cases i <;> norm_num [abs_of_pos, abs_of_neg]
  · rw [pantsHoles, pantsHoles, dist_smul_planeAxis]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [abs_of_pos, abs_of_neg]

/-- One of `m + 1` indices and an enumeration of the others. -/
lemma exists_range_eq_compl {n m : ℕ} (h : n = m + 1) :
    ∃ (k : Fin n) (others : Fin m → Fin n), Injective others ∧ Set.range others = {k}ᶜ := by
  subst h
  exact ⟨0, Fin.succ, Fin.succ_injective _, Fin.range_succ _⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] {P : SimpleDiagram (𝓡 2) F} {x : F}

namespace CappedRegion

variable (C : CappedRegion P (connectedComponentIn P.supportᶜ x))

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A region whose curves are both sides of one curve, or which has no end, leaves no room for
another curve. -/
theorem false_of_isClopen [ConnectedSpace F] (hn : 1 < P.numComponents) (hx : x ∉ P.support)
    (j : Set (Fin P.numComponents)) (hj : j.Subsingleton)
    (hc : IsClopen (connectedComponentIn P.supportᶜ x ∪ ⋃ i ∈ j, (P.component i).range)) :
    False := by
  have huniv := hc.eq_univ ⟨x, .inl (mem_connectedComponentIn hx)⟩
  have hall : ∀ i, i ∈ j := fun i => by
    rcases huniv.ge (mem_univ (P.component i 0)) with h | h
    · exact (connectedComponentIn_subset _ _ h (mem_iUnion.2 ⟨i, 0, rfl⟩)).elim
    · obtain ⟨l, hl, hil⟩ := mem_iUnion₂.1 h
      obtain rfl : i = l := by_contra fun hne => disjoint_left.1 (P.disjoint hne) ⟨0, rfl⟩ hil
      exact hl
  have := congrArg Fin.val (hj (hall ⟨0, by omega⟩) (hall ⟨1, hn⟩))
  simp at this

/-- A region with four or more ends contradicts maximality. -/
theorem not_three_le {m : ℕ} (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    (k : Fin C.numEnds) {others : Fin m → Fin C.numEnds} (hoi : Injective others)
    (hor : Set.range others = {k}ᶜ) : ¬ 3 ≤ m := by
  intro hm
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set d : ℝ := 6 / m with hd
  have hd0 : 0 < d := by positivity
  have hd2 : d ≤ 2 := by rw [hd, div_le_iff₀ (by linarith)]; linarith
  have hdm : d * m = 6 := div_mul_cancel₀ _ (by linarith)
  set a : Fin m → ℝ := fun i => -3 + d / 2 + i.val * d with ha
  set q : Fin m → EuclideanSpace ℝ (Fin 2) := fun i => a i • planeAxis
  have hai : ∀ i, |a i| + d / 2 ≤ 3 := fun i => by
    have h1 : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right h1 hd0.le
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> simp only [ha] <;> nlinarith
  have hsep : ∀ i j : Fin m, i ≠ j → d ≤ |a i - a j| := fun i j hij => by
    have h : (1 : ℝ) ≤ |((i.val : ℝ)) - (j.val : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
      · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
      · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    rw [show a i - a j = ((i.val : ℝ) - (j.val : ℝ)) * d by simp only [ha]; ring, abs_mul,
      abs_of_pos hd0]
    exact le_mul_of_one_le_left hd0.le h
  have hqd : Pairwise (Disjoint on fun i => ball (q i) (3 * d / 16)) := fun i j hij =>
    ball_disjoint_ball (by rw [dist_smul_planeAxis]; linarith [hsep i j hij])
  obtain ⟨e, he⟩ := C.exists_regionChart hP o k hoi hor q (R := d / 8) (r := 3 * d / 16)
    (by positivity) (by linarith) (fun i => ball_subset_ball' (by
      rw [dist_smul_planeAxis_zero]; linarith [hai i])) hqd
  -- the circle round the first two holes
  set c : EuclideanSpace ℝ (Fin 2) := (-3 + d) • planeAxis
  set ρ := 3 * d / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hc3 : dist c 0 ≤ 3 - d := by
    rw [dist_smul_planeAxis_zero, abs_of_nonpos (by linarith)]; linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin m, i.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i : Fin m, i.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hdist : ∀ i, dist (q i) c = |(i.val : ℝ) * d - d / 2| := fun i => by
    rw [dist_smul_planeAxis]; congr 1; simp only [ha]; ring
  have hin : ∀ i : Fin m, i.val < 2 → dist (q i) c + d / 4 ≤ ρ := fun i hi => by
    rw [hdist, hρ]
    have h1 : (i.val : ℝ) * d ≤ 1 * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i.val ≤ 1)) hd0.le
    have h0 : 0 ≤ (i.val : ℝ) * d := by positivity
    linarith [show |(i.val : ℝ) * d - d / 2| ≤ d / 2 from
      abs_le.2 ⟨by linarith, by linarith⟩]
  have hfar : ∀ i : Fin m, 2 ≤ i.val → 3 * d / 2 ≤ dist (q i) c := fun i hi => by
    have : (2 : ℝ) * d ≤ i.val * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd0.le
    rw [hdist]
    exact le_trans (by linarith) (le_abs_self _)
  set O := openHoledDisc q (d / 8)
  have hsph : sphere c ρ ⊆ O := fun z hz => by
    rw [mem_sphere] at hz
    refine ⟨mem_ball.2 (lt_of_le_of_lt (dist_triangle z c 0) (by linarith)), fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [mem_closedBall] at hi
    have h1 := dist_triangle z (q i) c
    have h2 := dist_triangle (q i) z c
    rw [dist_comm (q i) z] at h2
    rcases lt_or_ge i.val 2 with h | h
    · linarith [hin i h]
    · linarith [hfar i h]
  -- the circle as a curve of the region
  obtain ⟨γ, hγ⟩ := SimpleClosedCurve.exists_range_eq_image_sphere (f := id)
    (Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph injective_id c hρ0
  rw [image_id] at hγ
  have hholed : O ⊆ holedDisc q (d / 8) := sdiff_subset_sdiff ball_subset_closedBall
    (iUnion_mono fun i => ball_subset_closedBall)
  obtain ⟨δ, hδ⟩ := γ.exists_range_eq_image (f := e)
    (fun z hz => he.isLocalDiffeomorphAt z (hholed (hsph (hγ ▸ hz))))
    (he.injOn.mono (hγ ▸ hsph))
  rw [hγ] at hδ
  have hδR : δ.range ⊆ connectedComponentIn P.supportᶜ x :=
    hδ ▸ (image_mono hsph).trans he.image.le
  obtain ⟨f, U, hf, hδU, hUδ, hends⟩ := C.exists_edge hP δ hδR
  -- the two pieces
  have hpart : ∀ V : Set (EuclideanSpace ℝ (Fin 2)), Disjoint V (sphere c ρ) →
      e '' (V ∩ O) ⊆ connectedComponentIn P.supportᶜ x \ δ.range := by
    rintro V hV _ ⟨z, ⟨hzV, hzO⟩, rfl⟩
    refine ⟨he.image.le (mem_image_of_mem e hzO), ?_⟩
    rw [hδ]
    rintro ⟨w, hw, hwz⟩
    exact disjoint_left.1 hV hzV (he.injOn (hsph hw) hzO hwz ▸ hw)
  have hcont : ContinuousOn e O := fun z hz =>
    (he.isLocalDiffeomorphAt z (hholed hz)).contMDiffAt.continuousAt.continuousWithinAt
  have hpre : ∀ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V → IsPreconnected V → V ⊆ ball 0 3 →
      (∀ i, ball (q i) (3 * d / 16) ⊆ V ∨ Disjoint (closedBall (q i) (d / 8)) V) →
      IsPreconnected (e '' (V ∩ O)) := fun V hV hVc hV3 hVq => by
    refine IsPreconnected.image ?_ e (hcont.mono inter_subset_right)
    rw [show V ∩ O = V \ ⋃ i, closedBall (q i) (d / 8) by
      rw [show O = ball 0 3 \ ⋃ i, closedBall (q i) (d / 8) from rfl, ← inter_sdiff_assoc,
        inter_eq_left.2 hV3]]
    exact isPreconnected_diff_closedBalls hV hVc (by positivity) (by linarith) hVq hqd
  set V₁ := ball c ρ
  set V₂ := ball (0 : EuclideanSpace ℝ (Fin 2)) 3 \ closedBall c ρ
  have hV₂o : IsOpen V₂ := isOpen_ball.sdiff isClosed_closedBall
  have hV₁3 : V₁ ⊆ ball 0 3 := ball_subset_ball' (by linarith)
  have hS₁ : IsPreconnected (e '' (V₁ ∩ O)) :=
    hpre V₁ isOpen_ball (convex_ball c ρ).isPreconnected hV₁3 fun i => by
      rcases lt_or_ge i.val 2 with h | h
      · exact .inl (ball_subset_ball' (by linarith [hin i h]))
      · exact .inr (closedBall_disjoint_ball (by linarith [hfar i h]))
  have hS₂ : IsPreconnected (e '' (V₂ ∩ O)) :=
    hpre V₂ hV₂o (isPreconnected_diff_closedBall isOpen_ball (convex_ball 0 3).isPreconnected
      hρ0 (show ρ < 7 * d / 8 by linarith) (ball_subset_ball' (by linarith)))
      sdiff_subset fun i => by
        rcases lt_or_ge i.val 2 with h | h
        · exact .inr (disjoint_left.2 fun z hz hz' => hz'.2
            (closedBall_subset_closedBall' (by linarith [hin i h]) hz))
        · refine .inl fun z hz => ⟨ball_subset_ball' (by
            rw [dist_smul_planeAxis_zero]; linarith [hai i]) hz, fun hz' => ?_⟩
          exact disjoint_left.1 (ball_disjoint_closedBall (δ := 3 * d / 16) (ε := ρ)
            (by linarith [hfar i h])) hz hz'
  have hd₁ : Disjoint V₁ (sphere c ρ) :=
    disjoint_left.2 fun z hz hz' => (mem_ball.1 hz).ne (mem_sphere.1 hz')
  have hd₂ : Disjoint V₂ (sphere c ρ) :=
    disjoint_left.2 fun z hz hz' => hz.2 (sphere_subset_closedBall hz')
  have hend : ∀ i V, IsOpen V → ball (q i) (3 * d / 16) ⊆ V →
      ContainsEnd (C.band (others i)) (e '' (V ∩ O)) := fun i V hV hsub =>
    he.end_inner i V hV ((sphere_subset_closedBall.trans
      (closedBall_subset_ball (by linarith))).trans hsub)
  have hout : ContainsEnd (C.band k) (e '' (V₂ ∩ O)) := by
    obtain ⟨ε, hε, hsub⟩ := he.end_outer (closedBall c ρ)ᶜ isClosed_closedBall.isOpen_compl
      fun z hz hz' => (mem_sphere.1 hz).not_lt
        ((dist_triangle z c 0).trans_lt (by linarith [mem_closedBall.1 hz']))
    exact ⟨ε, hε, hsub.trans (image_mono fun z hz => ⟨⟨hz.2.1, hz.1⟩, hz.2⟩)⟩
  -- a point of the disc or annulus next to the circle
  obtain ⟨z, hz, hz0⟩ := hδU ⟨0, rfl⟩
  have hRo : IsOpen (connectedComponentIn P.supportᶜ x) := by
    rw [← he.image]
    exact isOpen_image_of_planeCharts
      (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
      (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
      (isOpen_openHoledDisc q _) hcont he.injOn
  obtain ⟨y, hyR, hyU⟩ := mem_closure_iff.1
    (hz0 ▸ hf.subset_closure_image (mem_image_of_mem f (frontier_subset_closure hz)))
    _ hRo (hδR ⟨0, rfl⟩)
  obtain ⟨w, hw, rfl⟩ := he.image.ge hyR
  have hwc : w ∉ sphere c ρ := fun h => disjoint_left.1 hf.disjoint_edge hyU
    (hδU (hδ ▸ mem_image_of_mem e h))
  by_cases hwV : w ∈ V₁
  · refine hends _ hS₁ (hpart _ hd₁) ⟨e w, mem_image_of_mem e ⟨hwV, hw⟩, hyU⟩
      (others i₀) (others i₁) (fun h => ?_) (hend i₀ _ isOpen_ball ?_) (hend i₁ _ isOpen_ball ?_)
    · exact absurd (congrArg Fin.val (hoi h)) (by omega)
    exacts [ball_subset_ball' (by linarith [hin i₀ (by omega)]),
      ball_subset_ball' (by linarith [hin i₁ (by omega)])]
  · have hw₂ : w ∈ V₂ := ⟨hw.1, fun h => by
      rw [← ball_union_sphere] at h
      exact h.elim hwV hwc⟩
    refine hends _ hS₂ (hpart _ hd₂) ⟨e w, mem_image_of_mem e ⟨hw₂, hw⟩, hyU⟩
      k (others i₂) (fun h => hor.le (mem_range_self i₂) h.symm) hout (hend i₂ _ hV₂o ?_)
    refine fun z hz => ⟨ball_subset_ball' (by
      rw [dist_smul_planeAxis_zero]; linarith [hai i₂]) hz, fun hz' => ?_⟩
    exact disjoint_left.1 (ball_disjoint_closedBall (δ := 3 * d / 16) (ε := ρ)
      (by linarith [hfar i₂ hi₂.ge])) hz hz'

/-- A region with one end shows that its curve bounds a disc. -/
theorem false_of_one_end (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    (k : Fin C.numEnds) {others : Fin 0 → Fin C.numEnds} (hor : Set.range others = {k}ᶜ) :
    False := by
  have hoi : Injective others := fun i => i.elim0
  obtain ⟨e, he⟩ := C.exists_regionChart hP o k hoi hor Fin.elim0 one_pos one_lt_two
    (fun i => i.elim0) fun i => i.elim0
  have hK : ∀ v : ℂ, v ∈ closedBall (0 : ℂ) 1 →
      (3 : ℝ) • Complex.orthonormalBasisOneI.repr v ∈ holedDisc (Fin.elim0 : Fin 0 → _) 1 := by
    intro v hv
    simp only [holedDisc, iUnion_of_empty, sdiff_empty, mem_closedBall_zero_iff, norm_smul,
      LinearIsometryEquiv.norm_map] at hv ⊢
    norm_num
    linarith
  refine P.not_boundsDisc (C.curve k) (SimpleClosedCurve.boundsDisc_of_isDiscMap
    (F := fun v => e ((3 : ℝ) • Complex.orthonormalBasisOneI.repr v)) ⟨?_, ?_⟩ ?_)
  · exact fun v hv => ((he.isLocalDiffeomorphAt _ (hK v hv)).contMDiffAt.continuousAt.comp
      (f := fun v : ℂ => (3 : ℝ) • Complex.orthonormalBasisOneI.repr v)
      (Continuous.continuousAt (by fun_prop))).continuousWithinAt
  · exact (he.injOn_holedDisc (fun i => i.elim0) fun i => i.elim0).comp
      ((smul_right_injective _ three_ne_zero).comp
        Complex.orthonormalBasisOneI.repr.injective).injOn hK
  · rw [← he.image_outer, ← image_image e]
    congr 1
    rw [← image_image (fun v : EuclideanSpace ℝ (Fin 2) => (3 : ℝ) • v),
      LinearIsometryEquiv.image_sphere, map_zero, image_smul, smul_sphere' three_ne_zero,
      smul_zero]
    norm_num

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- A region with an end at each side of a curve is open together with that curve. -/
theorem isOpen_union_curve {k l : Fin C.numEnds} (hkl : k ≠ l) (hcur : C.curve k = C.curve l) :
    IsOpen (connectedComponentIn P.supportᶜ x ∪ (P.component (C.curve k)).range) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hband : Set.range (C.band k) ⊆
      connectedComponentIn P.supportᶜ x ∪ (P.component (C.curve k)).range := by
    rintro _ ⟨⟨t, s⟩, rfl⟩
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · refine .inl ?_
      rw [show C.band k (t, s) = C.band l (t, -s) by rw [C.band_neg k _ hkl hcur, neg_neg]]
      exact C.band_mem _ (neg_pos.2 hs)
    · exact .inr ⟨t, (C.band_core k t).symm⟩
    · exact .inl (C.band_mem _ hs)
  rw [show connectedComponentIn P.supportᶜ x ∪ (P.component (C.curve k)).range =
      connectedComponentIn P.supportᶜ x ∪ Set.range (C.band k) from
    Subset.antisymm (union_subset_union_right _ (by
      rintro _ ⟨t, rfl⟩
      exact ⟨(t, 0), C.band_core k t⟩)) (union_subset subset_union_left hband)]
  exact (P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn).union
    (C.isAnnularBand_band k).isLocalDiffeomorph.isOpen_range

/-- **A region off a pants decomposition with at least two curves has three ends.** -/
theorem numEnds_eq_three [ConnectedSpace F] (hP : P.IsPantsDecomposition)
    (o : ManifoldOrientation (𝓡 2) F) (hn : 1 < P.numComponents) (hx : x ∉ P.support) :
    C.numEnds = 3 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hRo : IsOpen (connectedComponentIn P.supportᶜ x) :=
    P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn
  have hclosed : ∀ j : Set (Fin P.numComponents), (∀ l, C.curve l ∈ j) →
      IsClosed (connectedComponentIn P.supportᶜ x ∪ ⋃ i ∈ j, (P.component i).range) :=
    fun j hj => isClosed_of_closure_subset <| by
      rw [closure_union, ((toFinite j).isCompact_biUnion fun i _ =>
        (P.component i).isCompact_range).isClosed.closure_eq]
      exact union_subset (C.closure_subset.trans (union_subset_union_right _
        (iUnion_subset fun l =>
          subset_biUnion_of_mem (u := fun i => (P.component i).range) (hj l))))
        subset_union_right
  obtain ⟨m, hm⟩ : ∃ m, C.numEnds = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have : IsEmpty (Fin C.numEnds) := h0 ▸ inferInstance
    refine false_of_isClopen hn hx ∅ subsingleton_empty ⟨hclosed ∅ isEmptyElim, ?_⟩
    simpa using hRo
  obtain ⟨k, others, hoi, hor⟩ := exists_range_eq_compl hm
  have hge := C.not_three_le hP o k hoi hor
  suffices h2 : 2 ≤ m by omega
  by_contra hlt
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · -- one end: the curve bounds a disc
    exact C.false_of_one_end hP o k hor
  · -- two ends: one curve, or two cobounding an annulus
    by_cases hcur : C.curve (others 0) = C.curve k
    · refine false_of_isClopen hn hx {C.curve k} subsingleton_singleton ⟨?_, ?_⟩
      · exact hclosed _ fun l => by
          rcases eq_or_ne l k with rfl | hl
          · rfl
          · obtain ⟨i, rfl⟩ := hor.ge hl
            rw [Subsingleton.elim i 0, hcur]
            rfl
      · simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
        exact C.isOpen_union_curve (fun h => hor.le (mem_range_self 0) h.symm) hcur.symm
    · obtain ⟨e, he⟩ := C.exists_regionChart hP o k hoi hor (fun _ => 0) one_pos one_lt_two
        (fun _ => ball_subset_ball (by norm_num)) fun i j h => (h (Subsingleton.elim i j)).elim
      set L := Complex.orthonormalBasisOneI.repr
      set a : Circle × unitInterval → EuclideanSpace ℝ (Fin 2) := fun p =>
        (1 + 2 * (p.2 : ℝ)) • L p.1
      have hnorm : ∀ p, ‖a p‖ = 1 + 2 * (p.2 : ℝ) := fun p => by
        rw [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith [p.2.2.1])]
      have hmem : ∀ p, a p ∈ holedDisc (fun _ : Fin 1 => 0) 1 := fun p => by
        simp only [holedDisc, iUnion_const, Set.mem_sdiff, mem_closedBall_zero_iff,
          mem_ball_zero_iff, hnorm]
        exact ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩
      have hai : Injective a := fun p p' h => by
        have h2 : (p.2 : ℝ) = p'.2 := by linarith [hnorm p, hnorm p', congrArg norm h]
        refine Prod.ext (Subtype.ext (L.injective ?_)) (Subtype.ext h2)
        simp only [a, h2] at h
        exact smul_right_injective _ (by linarith [p'.2.2.1]) h
      have hinj := he.injOn_holedDisc (fun i => by rwa [Subsingleton.elim i 0])
        fun i j _ => Subsingleton.elim i j
      have hac : Continuous a := by fun_prop
      refine (hP.2.1 hcur) ⟨e ∘ a, ((continuous_iff_continuousAt.2 fun p =>
        (he.isLocalDiffeomorphAt _ (hmem p)).contMDiffAt.continuousAt.comp
          hac.continuousAt).isClosedEmbedding
        fun p p' h => hai (hinj (hmem p) (hmem p') h)).isEmbedding, ?_, ?_⟩
      all_goals
        first
          | rw [← he.image_inner 0, image_comp]
          | rw [← he.image_outer, image_comp]
        refine congrArg _ (Subset.antisymm ?_ fun v hv => ?_)
        · rintro _ ⟨p, hp, rfl⟩
          simp only [mem_sphere_zero_iff_norm, hnorm, show p.2 = _ from hp]
          norm_num
        · rw [mem_sphere_zero_iff_norm] at hv
          refine ⟨(⟨L.symm ((‖v‖)⁻¹ • v), mem_sphere_zero_iff_norm.2 (by
            rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (by linarith)])⟩, _), rfl, ?_⟩
          simp only [a]
          rw [L.apply_symm_apply, smul_smul, hv]
          norm_num

end CappedRegion

/-- **Pants charts.** On a closed connected oriented surface each component of the complement of
a pants decomposition with at least two curves is the interior of a round disc with two round
holes, mapped one to one, whose circles go one to one onto curves of the decomposition. -/
theorem SimpleDiagram.IsPantsDecomposition.exists_pantsChart [ConnectedSpace F]
    (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F) (hn : 1 < P.numComponents)
    (hx : x ∉ P.support) :
    ∃ (e : EuclideanSpace ℝ (Fin 2) → F) (outer : Fin P.numComponents)
      (inner : Fin 2 → Fin P.numComponents),
      (∀ z ∈ holedDisc pantsHoles (1 / 2), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e z) ∧
      InjOn e (openHoledDisc pantsHoles (1 / 2)) ∧
      e '' openHoledDisc pantsHoles (1 / 2) = connectedComponentIn P.supportᶜ x ∧
      e '' sphere 0 3 = (P.component outer).range ∧ InjOn e (sphere 0 3) ∧
      (∀ i, e '' sphere (pantsHoles i) (1 / 2) = (P.component (inner i)).range ∧
        InjOn e (sphere (pantsHoles i) (1 / 2))) ∧
      ¬(inner 0 = outer ∧ inner 1 = outer) := by
  obtain ⟨C⟩ := P.nonempty_cappedRegion o (by omega) hx
  obtain ⟨k, others, hoi, hor⟩ := exists_range_eq_compl
    (C.numEnds_eq_three hP o hn hx)
  obtain ⟨e, he⟩ := C.exists_regionChart hP o k hoi hor pantsHoles (R := 1 / 2) (r := 1)
    (by norm_num) (by norm_num) pantsHoles_separated.1 pantsHoles_separated.2
  refine ⟨e, C.curve k, C.curve ∘ others, he.isLocalDiffeomorphAt, he.injOn, he.image,
    he.image_outer, he.injOn_outer, fun i => ⟨he.image_inner i, he.injOn_inner i⟩, ?_⟩
  rintro ⟨h0, h1⟩
  have hne : ∀ i, k ≠ others i := fun i h => hor.le (mem_range_self i) h.symm
  have hband : C.band (others 0) (0, 1) = C.band (others 1) (0, 1) :=
    (C.band_neg k _ (hne 0) h0.symm 0 1).trans (C.band_neg k _ (hne 1) h1.symm 0 1).symm
  set v : EuclideanSpace ℝ (Fin 2) := turnPolar (0, 1)
  have hv : v ≠ 0 := fun h => by simpa [v, norm_turnPolar] using congrArg norm h
  have hmem : ∀ i, C.chart (others i) v ∈ (Set.range fun l => C.chart l 0)ᶜ := by
    rintro i ⟨l, hl⟩
    rcases eq_or_ne l (others i) with rfl | hne'
    · exact hv (C.injective_chart _ hl).symm
    · exact disjoint_left.1 (C.disjoint_chart hne') ⟨0, hl⟩ (mem_range_self v)
  have hpt : ∀ i, C.toRegion (C.chart (others i) v) = C.band (others i) (0, 1) := fun i => by
    rw [C.toRegion_chart _ _ hv, (C.isAnnularBand_band _).bandPolar_turnPolar one_pos]
  have := C.injOn_toRegion (hmem 0) (hmem 1) (by rw [hpt, hpt, hband])
  exact disjoint_left.1 (C.disjoint_chart fun h => absurd (hoi h) (by decide))
    ⟨v, this⟩ (mem_range_self v)

end Canon

end

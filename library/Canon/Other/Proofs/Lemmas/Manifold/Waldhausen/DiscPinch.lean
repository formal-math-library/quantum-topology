import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CornerSphere
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SphereBall

/-!
# Filling the pinch of two discs by the ball that they bound

Two discs with a common rim at a crossing are a pinch of depth the distance from the rim. When
their sphere bounds a ball on the side of the quarter of the tube between them, coning over the
lens between the two graphs fills the pinch by the ball. Otherwise a strip of the second set
beyond the rim lies in the ball.

## Main definitions

* `Canon.Crossing.DiscPair.pinch`

## Main results

* `Canon.Crossing.DiscPair.exists_filling_or_strip`
-/

noncomputable section

open Set Metric Function Topology Filter

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The solid between the graph of zero and that of the distance from the rim of the unit disc,
cut off at `1 / 8`. -/
def discLens : Set (ℂ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ 1 / 8 ∧ ‖q.1‖ + q.2 ≤ 1}

theorem mem_discLens_iff {q : ℂ × ℝ} :
    q ∈ discLens ↔ ‖q.1‖ ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ min (1 / 8) (1 - ‖q.1‖) :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, h1, le_min h2 (by linarith)⟩,
    fun ⟨_, h2, h3⟩ => ⟨h2, h3.trans (min_le_left _ _),
      by linarith [h3.trans (min_le_right _ _)]⟩⟩

theorem convex_discLens : Convex ℝ discLens := by
  intro q hq r hr a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · nlinarith [hq.1, hr.1]
  · nlinarith [hq.2.1, hr.2.1]
  · have h := norm_add_le (a • q.1) (b • r.1)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
    nlinarith [hq.2.2, hr.2.2]

theorem isCompact_discLens : IsCompact discLens := by
  refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1 / 8))).of_isClosed_subset ?_ fun q hq => ⟨mem_closedBall_zero_iff.2
      (by linarith [hq.1, hq.2.2]), hq.1, hq.2.1⟩
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_fst.norm.add continuous_snd) continuous_const))

theorem mem_interior_discLens {q : ℂ × ℝ} :
    q ∈ interior discLens ↔ 0 < q.2 ∧ q.2 < 1 / 8 ∧ ‖q.1‖ + q.2 < 1 := by
  have hsub : {r : ℂ × ℝ | 0 < r.2 ∧ r.2 < 1 / 8 ∧ ‖r.1‖ + r.2 < 1} ⊆ discLens :=
    fun r hr => ⟨hr.1.le, hr.2.1.le, hr.2.2.le⟩
  refine ⟨fun h => ?_, fun h => interior_maximal hsub
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt (continuous_fst.norm.add continuous_snd) continuous_const))) h⟩
  have hc : ContinuousAt (fun t : ℝ => (q.1, q.2 + t)) 0 := by fun_prop
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    (hc.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds h))
  have h1 : (q.1, q.2 + ε / 2) ∈ discLens := (hb (show ε / 2 ∈ ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]; linarith))
  have h2 : (q.1, q.2 + -(ε / 2)) ∈ discLens := (hb (show -(ε / 2) ∈ ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (half_pos hε).le]; linarith))
  obtain ⟨-, h12, h13⟩ := h1
  obtain ⟨h21, -, -⟩ := h2
  simp only at h12 h13 h21
  exact ⟨by linarith, by linarith, by linarith⟩

theorem mem_frontier_discLens {q : ℂ × ℝ} :
    q ∈ frontier discLens ↔ q ∈ discLens ∧ (q.2 = 0 ∨ q.2 = min (1 / 8) (1 - ‖q.1‖)) := by
  rw [frontier, isCompact_discLens.isClosed.closure_eq, Set.mem_sdiff, mem_interior_discLens]
  refine and_congr_right fun hq => ?_
  rw [mem_discLens_iff] at hq
  constructor
  · intro h
    by_contra! hne
    have h2 : q.2 < min (1 / 8) (1 - ‖q.1‖) := hq.2.2.lt_of_ne hne.2
    exact h ⟨hq.2.1.lt_of_ne' hne.1, h2.trans_le (min_le_left _ _),
      by linarith [h2.trans_le (min_le_right (1 / 8 : ℝ) (1 - ‖q.1‖))]⟩
  · rintro (h | h) ⟨h1, h2, h3⟩
    · linarith
    · linarith [lt_min h2 (show q.2 < 1 - ‖q.1‖ by linarith)]

variable {X : Type} [TopologicalSpace X] {S T O : Set X} {C : Crossing S T O}

namespace Crossing.DiscPair

variable (P : C.DiscPair)

theorem crossRight_rim (u : Circle) (a : Ioo (-1 : ℝ) 1) :
    (C.crossRight (P.fst.rim u, a) : X) = C.swap.crossLeft (P.snd.rim u, a) :=
  (P.tube_rim u ⟨0, by simp⟩ a).symm

open scoped Classical in
/-- The pairing of the first disc with the second, continued along the tube. -/
def pair (y : (S ∩ O : Set X)) : (T ∩ O : Set X) :=
  if h : y ∈ C.crossLeft '' (range P.fst.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < 1 / 4}) then
    C.crossRight h.choose
  else P.snd.disc (invFunOn P.fst.disc (closedBall 0 1) y)

theorem pair_crossLeft {p} (hp : p ∈ range P.fst.rim) {b : Ioo (-1 : ℝ) 1}
    (hb : |(b : ℝ)| < 1 / 4) : P.pair (C.crossLeft (p, b)) = C.crossRight (p, b) := by
  have h : C.crossLeft (p, b) ∈
      C.crossLeft '' (range P.fst.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < 1 / 4}) :=
    ⟨(p, b), ⟨hp, hb⟩, rfl⟩
  rw [pair, dif_pos h, C.injective_crossLeft h.choose_spec.2]

theorem pair_disc {v : ℂ} (hv : ‖v‖ ≤ 1) : P.pair (P.fst.disc v) = P.snd.disc v := by
  by_cases h : P.fst.disc v ∈
      C.crossLeft '' (range P.fst.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < 1 / 4})
  · obtain ⟨⟨p, b⟩, ⟨⟨u, rfl⟩, hb⟩, e⟩ := h
    have hb0 : 0 ≤ (b : ℝ) := (P.fst.crossLeft_mem_iff u b).1
      (e ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv))
    have hb' : |(b : ℝ)| < 1 / 4 := hb
    have hr : (1 - (b : ℝ)) ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨by linarith [le_abs_self (b : ℝ)], by linarith⟩
    have hbc : halfClamp (1 - (1 - (b : ℝ))) = b :=
      Subtype.ext (by rw [sub_sub_cancel]; exact halfClamp_of_abs_le (by linarith))
    have hv' : v = (1 - (b : ℝ)) • (u : ℂ) := by
      refine P.fst.isDiscMap.injOn (mem_closedBall_zero_iff.2 hv) ?_ ?_
      · rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith [hr.1])]
        exact hr.2
      · rw [P.fst.disc_smul u _ hr, hbc, e]
    rw [← e, P.pair_crossLeft (mem_range_self u) hb', hv', P.snd.disc_smul u _ hr, hbc]
    exact Subtype.ext (P.crossRight_rim u b)
  · rw [pair, dif_neg h, P.fst.isDiscMap.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hv)]

variable [T2Space X] (hY : HasPlaneCharts (S ∩ O : Set X))

/-- The pinch of the two discs. -/
def pinch : C.Pinch where
  rim := range P.fst.rim
  isClopen_rim := C.isClopen_range_circle hY P.fst.continuous_rim P.fst.injective_rim
  width := 1 / 4
  width_pos := by norm_num
  width_le := by norm_num
  part := P.fst.disc '' closedBall 0 1
  isCompact_part := P.fst.isDiscMap.isCompact_image
  pair := P.pair
  continuousOn_pair := by
    set Bd := C.crossLeft '' (range P.fst.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < 1 / 4})
    have hrim := C.isClopen_range_circle hY P.fst.continuous_rim P.fst.injective_rim
    have hBo : IsOpen Bd := C.isOpenEmbedding_crossLeft.isOpenMap _
      (hrim.isOpen.prod (isOpen_lt (by fun_prop) continuous_const))
    have hband : ContinuousOn P.pair Bd := by
      have : Nonempty ((S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1) :=
        ⟨(P.fst.rim 1, ⟨0, by simp⟩)⟩
      let e := C.isOpenEmbedding_crossLeft.toOpenPartialHomeomorph C.crossLeft
      refine (C.continuous_crossRight.comp_continuousOn (e.continuousOn_symm.mono ?_)).congr ?_
      · rintro _ ⟨q, -, rfl⟩
        simp [e]
      · rintro _ ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩
        rw [P.pair_crossLeft hp hb, comp_apply]
        refine congrArg C.crossRight (?_ : (p, b) = e.symm (C.crossLeft (p, b)))
        exact (C.isOpenEmbedding_crossLeft.toOpenPartialHomeomorph_left_inv C.crossLeft).symm
    have hpart : ContinuousOn P.pair (P.fst.disc '' closedBall 0 1) := by
      refine ((P.snd.isDiscMap.continuousOn.comp (continuousOn_invFunOn (isCompact_closedBall _ _)
        P.fst.isDiscMap.continuousOn P.fst.isDiscMap.injOn) fun y hy => invFunOn_mem hy)).congr ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [P.pair_disc (mem_closedBall_zero_iff.1 hv), comp_apply,
        P.fst.isDiscMap.injOn.leftInvOn_invFunOn hv]
    intro y hy
    by_cases hyb : y ∈ Bd
    · exact (hband.continuousAt (hBo.mem_nhds hyb)).continuousWithinAt
    · obtain ⟨v, hv, rfl⟩ := hy.resolve_right hyb
      refine (hpart.continuousAt (mem_of_superset ((P.fst.isDiscMap.isOpen_image_ball hY).mem_nhds
        (mem_image_of_mem _ ?_)) (image_mono ball_subset_closedBall))).continuousWithinAt
      rw [mem_closedBall_zero_iff] at hv
      refine mem_ball_zero_iff.2 (hv.lt_of_ne fun h1 => hyb ?_)
      refine ⟨(P.fst.rim (circleDir v), ⟨0, by simp⟩), ⟨mem_range_self _, by simp⟩, ?_⟩
      rw [P.fst.disc_eq ⟨by rw [h1]; norm_num, hv⟩, h1, sub_self, halfClamp_zero]
  injOn_pair := by
    have hkey : ∀ p ∈ range P.fst.rim, ∀ b : Ioo (-1 : ℝ) 1, |(b : ℝ)| < 1 / 4 →
        ∀ v ∈ closedBall (0 : ℂ) 1, C.crossRight (p, b) = P.snd.disc v →
          C.crossLeft (p, b) = P.fst.disc v := by
      rintro _ ⟨u, rfl⟩ b hb v hv e
      have e' : C.swap.crossLeft (P.snd.rim u, b) = P.snd.disc v :=
        Subtype.ext ((P.crossRight_rim u b).symm.trans (congrArg Subtype.val e))
      have hb0 : 0 ≤ (b : ℝ) := (P.snd.crossLeft_mem_iff u b).1 ⟨v, hv, e'.symm⟩
      have hr : (1 - (b : ℝ)) ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨by linarith [le_abs_self (b : ℝ)], by linarith⟩
      have hbc : halfClamp (1 - (1 - (b : ℝ))) = b :=
        Subtype.ext (by rw [sub_sub_cancel]; exact halfClamp_of_abs_le (by linarith))
      have hv' : v = (1 - (b : ℝ)) • (u : ℂ) := by
        refine P.snd.isDiscMap.injOn hv ?_ ?_
        · rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
            Real.norm_of_nonneg (by linarith [hr.1])]
          exact hr.2
        · rw [P.snd.disc_smul u _ hr, hbc, e']
      rw [hv', P.fst.disc_smul u _ hr, hbc]
    rintro y (⟨v, hv, rfl⟩ | ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩) z
      (⟨w, hw, rfl⟩ | ⟨⟨p', b'⟩, ⟨hp', hb'⟩, rfl⟩) h
    · rw [P.pair_disc (mem_closedBall_zero_iff.1 hv),
        P.pair_disc (mem_closedBall_zero_iff.1 hw)] at h
      rw [P.snd.isDiscMap.injOn hv hw h]
    · rw [P.pair_disc (mem_closedBall_zero_iff.1 hv), P.pair_crossLeft hp' hb'] at h
      exact (hkey p' hp' b' hb' v hv h.symm).symm
    · rw [P.pair_crossLeft hp hb, P.pair_disc (mem_closedBall_zero_iff.1 hw)] at h
      exact hkey p hp b hb w hw h
    · rw [P.pair_crossLeft hp hb, P.pair_crossLeft hp' hb'] at h
      rw [C.injective_crossRight h]
  pair_crossLeft _ hp _ hb := P.pair_crossLeft hp hb
  mem_part_iff := by
    rintro _ ⟨u, rfl⟩ b -
    exact P.fst.crossLeft_mem_iff u b
  frontier_part := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := P.fst.isDiscMap.isCompact_image.isClosed.frontier_subset hy
    rw [mem_closedBall_zero_iff] at hv
    rcases hv.lt_or_eq with hlt | heq
    · exact absurd (interior_maximal (image_mono ball_subset_closedBall)
        (P.fst.isDiscMap.isOpen_image_ball hY) (mem_image_of_mem _ (mem_ball_zero_iff.2 hlt))) hy.2
    · refine ⟨(P.fst.rim (circleDir v), ⟨0, by simp⟩), ⟨mem_range_self _, rfl⟩, ?_⟩
      rw [P.fst.disc_eq ⟨by rw [heq]; norm_num, hv⟩, heq, sub_self, halfClamp_zero]
  pair_mem := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [mem_closedBall_zero_iff] at hv hw
    rw [P.pair_disc hv] at h
    obtain ⟨hn, rfl⟩ := P.eq_of_disc_eq hw hv h.symm
    refine ⟨(P.fst.rim (circleDir w), ⟨0, by simp⟩), ⟨mem_range_self _, rfl⟩, ?_⟩
    rw [P.fst.disc_eq ⟨by rw [hn]; norm_num, hw⟩, hn, sub_self, halfClamp_zero]

theorem depth_pinch_disc {v : ℂ} (hv : ‖v‖ ≤ 1) :
    (P.pinch hY).depth (P.fst.disc v) = min (1 / 8) (1 - ‖v‖) := by
  have hw : (P.pinch hY).width = 1 / 4 := rfl
  by_cases h : 3 / 4 < ‖v‖
  · have hr : ‖v‖ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hv⟩
    have hb : (halfClamp (1 - ‖v‖) : ℝ) = 1 - ‖v‖ :=
      halfClamp_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [P.fst.disc_eq hr, (P.pinch hY).depth_crossLeft (mem_range_self _)
      (by rw [hb, abs_of_nonneg (by linarith), hw]; linarith), hb, hw]
    norm_num
    linarith
  · have hnb : P.fst.disc v ∉ (P.pinch hY).band := by
      rintro ⟨⟨p, b⟩, ⟨⟨u, rfl⟩, hb⟩, e⟩
      have hb' : |(b : ℝ)| < 1 / 4 := hb
      have hb0 : 0 ≤ (b : ℝ) := (P.fst.crossLeft_mem_iff u b).1
        (e ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv))
      rw [abs_of_nonneg hb0] at hb'
      have hn : ‖(1 - (b : ℝ)) • (u : ℂ)‖ = 1 - b := by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
      have hv' : v = (1 - (b : ℝ)) • (u : ℂ) := by
        refine P.fst.isDiscMap.injOn (mem_closedBall_zero_iff.2 hv)
          (mem_closedBall_zero_iff.2 (by rw [hn]; linarith)) ?_
        rw [P.fst.disc_smul u _ ⟨by linarith, by linarith⟩, ← e]
        congr 2
        exact Subtype.ext (by
          rw [sub_sub_cancel, halfClamp_of_abs_le (by rw [abs_of_nonneg hb0]; linarith)])
      rw [hv', hn] at h
      linarith
    simp only [Pinch.depth, dif_neg hnb,
      if_pos (show P.fst.disc v ∈ (P.pinch hY).part from
        mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv)), hw]
    rw [min_eq_left (by linarith)]
    norm_num

variable [ChartedSpace E3 X]

include hY in
/-- The ball that two discs bound fills their pinch, or it contains a strip of the second set
beyond the rim. -/
theorem exists_filling_or_strip {f : closedBall (0 : E3) 1 → X} (hf : IsEmbedding f)
    (hfO : range f ⊆ O) (hfS : f '' {p | ‖(p : E3)‖ = 1} = range fun x => P.bicollar (x, 0)) :
    (∃ (Q : C.Pinch) (h : (S ∩ O : Set X) × ℝ → X), Q.IsFilling h ∧ h '' Q.region = range f) ∨
      ∃ η > 0, ∀ u (a : Ioo (-1 : ℝ) 1), |(a : ℝ)| < η →
        (C.crossRight (P.fst.rim u, a) : X) ∈ range f := by
  classical
  have hX : HasSpaceChartsOn O := fun x _ => ⟨chartAt E3 x, mem_chart_source E3 x⟩
  obtain ⟨δ, hδ, hδ8, hi, -, ho⟩ := P.exists_bicollar hX isOpen_univ
    fun v _ => ⟨mem_univ _, mem_univ _⟩
  obtain ⟨σ, hσ, -, hin⟩ := exists_sides_of_ball hδ P.continuous_bicollar.continuousOn hi ho hf hfS
  have hmid : ∀ v : ℂ, ‖v‖ ≤ 1 → (P.fst.disc v : X) ∈ range f ∧ (P.snd.disc v : X) ∈ range f :=
    fun v hv => by
      have hsub := (image_subset_range f _).trans' hfS.ge
      rw [P.range_bicollar_zero] at hsub
      exact ⟨hsub (.inl ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩),
        hsub (.inr ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)⟩
  rcases hσ with rfl | rfl
  · -- the negative side is inside, and with it a strip of the second set
    refine .inr ⟨δ, hδ, fun u a ha => ?_⟩
    rcases le_or_gt 0 (a : ℝ) with ha0 | ha0
    · obtain ⟨w, hw, e⟩ := (P.snd.crossLeft_mem_iff u a).2 ha0
      rw [P.crossRight_rim, ← e]
      exact (hmid w (mem_closedBall_zero_iff.1 hw)).2
    · obtain ⟨w, hw, he⟩ := P.fst.exists_collar_eq_tube u (t := a) (b := 0)
        (ha.le.trans hδ8) ha0.le (by norm_num)
      obtain ⟨x, hx, hx0⟩ := exists_spherePlane_eq hw 1 (.inl rfl)
      have := hin x a ha (by linarith)
      rw [P.bicollar_fst (by rw [hx0]; positivity), hx, he, halfClamp_zero,
        show halfClamp (a : ℝ) = a from Subtype.ext (halfClamp_of_abs_le (by linarith))] at this
      exact this
  · -- the lens is carried onto the ball
    left
    let L : (ℂ × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_prod, Complex.finrank_real_complex])
    set B : Set E3 := L '' discLens with hB
    have hBc : IsCompact B := isCompact_discLens.image L.continuous
    have hBfr : frontier B = L '' frontier discLens :=
      (L.toHomeomorph.image_frontier discLens).symm
    obtain ⟨φ, hφ⟩ := exists_homeomorph_closedBall_of_convex
      (convex_discLens.linear_image L.toLinearMap) hBc.isClosed
      (by
        refine ⟨L (0, 1 / 16), ?_⟩
        refine (L.toHomeomorph.image_interior discLens).le ?_
        exact mem_image_of_mem _ (mem_interior_discLens.2 ⟨by norm_num, by norm_num, by norm_num⟩))
      hBc.isBounded
    let β₀ : ℂ × ℝ → X := fun q =>
      if q.2 = 0 then (P.fst.disc q.1 : X) else P.snd.disc q.1
    have hβ₀ : ∀ q ∈ frontier discLens, q.2 = min (1 / 8) (1 - ‖q.1‖) →
        β₀ q = P.snd.disc q.1 := fun q hq h => by
      by_cases h0 : q.2 = 0
      · have hn : ‖q.1‖ = 1 := by
          rcases min_choice (1 / 8 : ℝ) (1 - ‖q.1‖) with e | e <;> rw [e] at h <;> linarith
        simp only [β₀, if_pos h0, P.disc_eq_of_norm_eq_one hn]
      · simp only [β₀, if_neg h0]
    have hL1 : ∀ q ∈ frontier discLens, ‖q.1‖ ≤ 1 := fun q hq =>
      (mem_discLens_iff.1 (mem_frontier_discLens.1 hq).1).1
    have hβc : ContinuousOn β₀ (frontier discLens) := by
      refine ContinuousOn.mono (ContinuousOn.union_of_isClosed (f := β₀) ?_ ?_
        (isClosed_frontier.inter (isClosed_eq continuous_snd continuous_const))
        (isClosed_frontier.inter (isClosed_eq continuous_snd (g := fun q : ℂ × ℝ =>
          min (1 / 8) (1 - ‖q.1‖)) (by fun_prop)))) fun q hq =>
        (mem_frontier_discLens.1 hq).2.imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩
      · exact ((continuous_subtype_val.comp_continuousOn (P.fst.isDiscMap.continuousOn.comp
          continuousOn_fst fun q hq => mem_closedBall_zero_iff.2 (hL1 q hq.1))).congr
            fun q hq => if_pos hq.2)
      · exact ((continuous_subtype_val.comp_continuousOn (P.snd.isDiscMap.continuousOn.comp
          continuousOn_fst fun q hq => mem_closedBall_zero_iff.2 (hL1 q hq.1))).congr
            fun q hq => hβ₀ q hq.1 hq.2)
    have hβi : InjOn β₀ (frontier discLens) := fun q hq r hr h => by
      have hq1 := hL1 q hq
      have hr1 := hL1 r hr
      rcases (mem_frontier_discLens.1 hq).2 with a | a <;>
        rcases (mem_frontier_discLens.1 hr).2 with b | b
      · simp only [β₀, if_pos a, if_pos b] at h
        exact Prod.ext (P.fst.isDiscMap.injOn (mem_closedBall_zero_iff.2 hq1)
          (mem_closedBall_zero_iff.2 hr1) (Subtype.ext h)) (a.trans b.symm)
      · rw [hβ₀ r hr b] at h
        simp only [β₀, if_pos a] at h
        obtain ⟨hn, e⟩ := P.eq_of_disc_eq hq1 hr1 h
        exact Prod.ext e (by rw [a, b, ← e, hn]; norm_num)
      · rw [hβ₀ q hq a] at h
        simp only [β₀, if_pos b] at h
        obtain ⟨hn, e⟩ := P.eq_of_disc_eq hr1 hq1 h.symm
        exact Prod.ext e.symm (by rw [a, b, ← e, hn]; norm_num)
      · rw [hβ₀ q hq a, hβ₀ r hr b] at h
        have e := P.snd.isDiscMap.injOn (mem_closedBall_zero_iff.2 hq1)
          (mem_closedBall_zero_iff.2 hr1) (Subtype.ext h)
        exact Prod.ext e (by rw [a, b, e])
    have hβr : β₀ '' frontier discLens = f '' {p | ‖(p : E3)‖ = 1} := by
      rw [hfS, P.range_bicollar_zero]
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases (mem_frontier_discLens.1 hq).2 with a | a
        · exact .inl ⟨q.1, mem_closedBall_zero_iff.2 (hL1 q hq), (if_pos a).symm⟩
        · exact .inr ⟨q.1, mem_closedBall_zero_iff.2 (hL1 q hq), (hβ₀ q hq a).symm⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> rw [mem_closedBall_zero_iff] at hv
        · exact ⟨(v, 0), mem_frontier_discLens.2 ⟨⟨le_rfl, by norm_num, by simpa using hv⟩,
            .inl rfl⟩, if_pos rfl⟩
        · have hm : 0 ≤ min (1 / 8 : ℝ) (1 - ‖v‖) := le_min (by norm_num) (by linarith)
          have hq : (v, min (1 / 8 : ℝ) (1 - ‖v‖)) ∈ frontier discLens :=
            mem_frontier_discLens.2 ⟨mem_discLens_iff.2 ⟨hv, hm, le_rfl⟩, .inr rfl⟩
          exact ⟨_, hq, hβ₀ _ hq rfl⟩
    obtain ⟨H, hHc, hHi, hHr, hHβ⟩ := exists_ballMap hBc φ hφ (β := fun x => β₀ (L.symm x))
      (hβc.comp L.symm.continuous.continuousOn fun x hx => by
        rw [hBfr] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        simpa using hq)
      (fun x hx y hy h => by
        rw [hBfr] at hx hy
        obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨r, hr, rfl⟩ := hy
        simp only [L.symm_apply_apply] at h
        rw [hβi hq hr h])
      hf (by rw [hBfr, image_image]; simpa using hβr.symm)
    set Q := P.pinch hY
    let k : (S ∩ O : Set X) × ℝ → ℂ × ℝ := fun y => (invFunOn P.fst.disc (closedBall 0 1) y.1, y.2)
    have hk : ∀ v : ℂ, ‖v‖ ≤ 1 → ∀ z, k (P.fst.disc v, z) = (v, z) := fun v hv z =>
      Prod.ext (P.fst.isDiscMap.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hv)) rfl
    have hreg : ∀ y ∈ Q.region, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ y.1 = P.fst.disc v ∧ (v, y.2) ∈ discLens := by
      intro y hy
      obtain ⟨v, hv, e⟩ := Q.mem_part_of_mem_region hy
      rw [mem_closedBall_zero_iff] at hv
      obtain ⟨h1, h2⟩ := hy
      rw [← e, P.depth_pinch_disc hY hv] at h2
      exact ⟨v, hv, e.symm, mem_discLens_iff.2 ⟨hv, h1, h2⟩⟩
    have hkm : ∀ y ∈ Q.region, L (k y) ∈ B := fun y hy => by
      obtain ⟨v, hv, e, hL⟩ := hreg y hy
      rw [← Prod.mk.eta (p := y), e, hk v hv]
      exact mem_image_of_mem L hL
    have himg : (fun y => H (L (k y))) '' Q.region = range f := by
      rw [← hHr]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact mem_image_of_mem H (hkm y hy)
      · rintro _ ⟨_, ⟨⟨v, z⟩, hq, rfl⟩, rfl⟩
        obtain ⟨hv, h0, h1⟩ := mem_discLens_iff.1 hq
        refine ⟨(P.fst.disc v, z), ⟨h0, ?_⟩, by simp only [hk v hv]⟩
        rwa [P.depth_pinch_disc hY hv]
    refine ⟨Q, fun y => H (L (k y)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, himg⟩
    · refine hHc.comp ?_ hkm
      exact L.continuous.comp_continuousOn (((continuousOn_invFunOn (isCompact_closedBall _ _)
        P.fst.isDiscMap.continuousOn P.fst.isDiscMap.injOn).comp continuousOn_fst
          fun y hy => Q.mem_part_of_mem_region hy).prodMk continuousOn_snd)
    · intro y hy z hz h
      have h' := L.injective (hHi (hkm y hy) (hkm z hz) h)
      obtain ⟨v, hv, e, -⟩ := hreg y hy
      obtain ⟨w, hw, e', -⟩ := hreg z hz
      rw [← Prod.mk.eta (p := y), e, ← Prod.mk.eta (p := z), e', hk v hv, hk w hw] at h'
      have hvw : v = w := congrArg Prod.fst h'
      exact Prod.ext (by rw [e, e', hvw]) (congrArg Prod.snd h' :)
    · exact fun y hy => hfO (himg.le (mem_image_of_mem _ hy))
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      have hq : (v, (0 : ℝ)) ∈ frontier discLens :=
        mem_frontier_discLens.2 ⟨⟨le_rfl, by norm_num, by simpa using hv⟩, .inl rfl⟩
      rw [hk v hv, hHβ (hBfr ▸ mem_image_of_mem L hq)]
      simp [β₀]
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      have hm : 0 ≤ min (1 / 8 : ℝ) (1 - ‖v‖) := le_min (by norm_num) (by linarith)
      have hq : (v, min (1 / 8 : ℝ) (1 - ‖v‖)) ∈ frontier discLens :=
        mem_frontier_discLens.2 ⟨mem_discLens_iff.2 ⟨hv, hm, le_rfl⟩, .inr rfl⟩
      rw [P.depth_pinch_disc hY hv, hk v hv, hHβ (hBfr ▸ mem_image_of_mem L hq)]
      show β₀ (L.symm (L _)) = (P.pair (P.fst.disc v) : X)
      rw [L.symm_apply_apply, hβ₀ _ hq rfl, P.pair_disc hv]
    · rintro _ ⟨v, hv, rfl⟩ hd
      rw [mem_closedBall_zero_iff] at hv
      rw [P.depth_pinch_disc hY hv, lt_min_iff] at hd
      filter_upwards [P.fst.eventually_exists_collar_eq_left (show ‖v‖ < 1 by linarith [hd.2]),
        Ioo_mem_nhdsGT hδ] with t ht htδ
      obtain ⟨w, hw, e⟩ := ht
      obtain ⟨x, hx, hx0⟩ := exists_spherePlane_eq hw 1 (.inl rfl)
      have := hin x t ((abs_of_pos htδ.1).trans_lt htδ.2) (by linarith [htδ.1])
      rw [P.bicollar_fst (by rw [hx0]; positivity), hx, e] at this
      rwa [himg]
    · rintro _ ⟨v, hv, rfl⟩ hd
      rw [mem_closedBall_zero_iff] at hv
      rw [P.depth_pinch_disc hY hv, lt_min_iff] at hd
      filter_upwards [P.snd.eventually_exists_collar_eq_left (show ‖v‖ < 1 by linarith [hd.2]),
        Ioo_mem_nhdsGT hδ] with t ht htδ
      obtain ⟨w, hw, e⟩ := ht
      obtain ⟨x, hx, hx0⟩ := exists_spherePlane_eq hw (-1) (.inr rfl)
      have := hin x t ((abs_of_pos htδ.1).trans_lt htδ.2) (by linarith [htδ.1])
      rw [P.bicollar_snd (by rw [hx0]; linarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2)]), hx, e] at this
      rw [himg, show Q.pair (P.fst.disc v) = P.snd.disc v from P.pair_disc hv]
      exact this

end Crossing.DiscPair

end Canon

end

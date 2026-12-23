/-
Handle slides and births in the level of an attaching link.
-/
import Canon.Lemmas.Published5.Cerf.BirthChart
import Canon.Lemmas.Published5.Cerf.BirthCore
import Canon.Lemmas.Published5.Cerf.RingSlide
import Canon.Published5.Cerf.HandleMove

/-!
# Examples of handle slides and births

A ring in a solid torus in the level slides over another one, and cancelling pairs of handles can be
born near every point outside the solid tori.

## Main results

* `Published5.Cerf.Rings.IsRingSlide.isSlideAlong`: slides of rings.
* `Published5.Cerf.AttachingLink.exists_isBirthTwoThree`: births of a 2-handle and a 3-handle.
* `Published5.Cerf.AttachingLink.exists_isBirthOneTwo`: births of a 1-handle and a 2-handle.
* `Published5.Cerf.AttachingLink.IsBirthOneTwo.exists_birthCore`: the new component and the chart.
* `Published5.Cerf.AttachingLink.IsBirthOneTwo.exists_critical`: the two new critical points.
-/

open Manifold Metric Set
open scoped Manifold ContDiff Topology

namespace Published5.Cerf.AttachingLink

open Rings

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The first ring slides over the second one. -/
theorem _root_.Published5.Cerf.Rings.IsRingSlide.isSlideAlong {L L' : AttachingLink M}
    {Ψ : ℝ × ℝ × ℝ → M} {e : Fin L.numTubes ≃ Fin L'.numTubes} {i j : Fin L.numTubes}
    (h : IsRingSlide L L' Ψ e i j) : L.IsSlideAlong L' e i j fun q => Ψ (halfAnnuli q) where
  ne := h.ne
  cut_eq := h.cut_eq
  tube_eq k hk := ⟨1 / 4, by norm_num, by norm_num, fun t w _ => h.tube_eq k hk t w⟩
  contMDiff := h.isRingChart.contMDiff_comp contDiff_halfAnnuli
  injOn := h.injOn_halfAnnuli
  mfderiv_injective _ hp := h.mfderiv_halfAnnuli_injective hp
  cut_apply _ _ := h.isRingChart.apply_eq_zero _
  apply_ne_tube _ hp _ hk t _ hw := h.halfAnnuli_ne_tube hp hk t hw
  left _ hp _ _ hu := h.eq_zero_of_halfAnnuli_eq hp hu
  right _ hp _ _ hu := h.eq_one_of_halfAnnuli_eq hp hu
  isBandSum _ _ _ hu hw hw' := h.isBandSum hu hw hw'

/-- In every patch of the level that the solid tori do not meet, an unknotted ring with its plane
framing is born together with a 3-handle. -/
theorem ring_isBirthTwoThree (L : AttachingLink M) {φ : ℂ × ℝ → M} (hφ : IsPatch L.cut φ)
    (hne : ∀ i (s t : ℝ) (w w' : ℂ), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → φ (ring (s, w)) ≠ L.tube i (t, w'))
    (hne' : ∀ z i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → φ (z, 0) ≠ L.tube i (t, w)) :
    L.IsBirthTwoThree (L.addTube (hφ.isTubeFamily isSolidTori_ring) hne) := by
  refine ⟨rfl, (finSuccEquiv _).symm, fun z => φ (z, 0), fun k t w _ => rfl,
    hφ.contMDiff_comp (contDiff_id.prodMk contDiff_const), fun z _ z' _ h =>
      congrArg Prod.fst (hφ.2.1 h), fun z _ => hφ.mfderiv_plane_injective z,
    fun z _ => ⟨hφ.2.2.2 _, hne' z⟩, fun t => congrArg φ (ring_core t), fun t u hu => ?_⟩
  obtain ⟨z, hz, hzt⟩ := exists_ring_eq t hu.1
  exact ⟨z, hz, (congrArg φ hzt).symm⟩

/-- A 2-handle and a 3-handle can be born near every point of the level outside the solid tori. -/
theorem exists_isBirthTwoThree (L : AttachingLink M) {x : M} (hx : L.cut x = 0)
    (hx' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) : ∃ L', L.IsBirthTwoThree L' := by
  obtain ⟨U, hU, hUT⟩ := exists_nhds_notMem_tube L hx'
  obtain ⟨φ, hφ, -, hφU⟩ := exists_isPatch L.contMDiff_cut hx (L.isRegularValue_cut x hx).2 hU
  exact ⟨_, ring_isBirthTwoThree L hφ
    (fun i s t w w' _ hw' h => hUT i t w' hw' (h ▸ hφU (mem_range_self _)))
    fun z i t w hw h => hUT i t w hw (h ▸ hφU (mem_range_self _))⟩

/-- A 1-handle and a 2-handle can be born near every point of the level outside the solid tori. -/
theorem exists_isBirthOneTwo (L : AttachingLink M) {x : M} (hx : L.cut x = 0)
    (hx' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) : ∃ L', L.IsBirthOneTwo L' := by
  obtain ⟨r, ρ, c, h, -⟩ := exists_isBirthChart L hx hx'
  have h1 := birthSize_pos h.pos
  have h2 := Oval.ridge_pos h1
  refine ⟨h.attachingLink, (finSuccEquiv _).symm, c, ρ, 2 * ρ, birthSize ρ,
    Oval.ridge (birthSize ρ) ^ 2 / 2, h.path, h.mem_maximalAtlas, by linarith [h.pos],
    h.closedBall_subset, h1, by positivity, fun k t w hw => ⟨?_, ?_⟩, h.contMDiff_path,
    h.path_birthSize, rfl, fun s _ x hx => h.path_of_notMem s hx, fun s _ x hx => ?_,
    fun s hs x hx hc => h.norm_le_of_isCriticalPoint hs hx hc, fun t w hw =>
      ⟨Oval.oval (birthSize ρ) (t, w), mem_ball_zero_iff.2 (h.norm_oval_lt _), rfl, ?_, ?_⟩⟩
  · show L.tube k (t, tame h.one_lt w) = _
    rw [tame_of_norm_le h.one_lt hw]
  · rintro ⟨x, hx, hxt⟩
    exact h.tube_notMem k t w (hw.trans h.one_lt.le)
      (hxt ▸ c.map_target (h.closedBall_subset hx))
  · have hx' := mem_closedBall_zero_iff.1 hx
    rw [h.path_symm s (h.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith [h.pos]))),
      cutBirth_of_norm_le h.pos s hx']
  · simp [Oval.oval, tame_of_norm_le one_lt_two hw]
  · simp [Oval.oval, tame_of_norm_le one_lt_two hw]

/-- The new component after the birth of a 1-handle and a 2-handle, with the chart of the birth.
There were no critical points in the ball before, and near the other critical points the function
does not change. -/
theorem IsBirthOneTwo.exists_birthCore {L L' : AttachingLink M} (h : L.IsBirthOneTwo L') :
    ∃ (e : Option (Fin L.numTubes) ≃ Fin L'.numTubes) (c : _) (r η δ : ℝ),
      (∀ (k : Fin L.numTubes) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        L'.tube (e (some k)) (t, w) = L.tube k (t, w)) ∧
      0 < δ ∧ BirthCore L' (e none) c r η δ ∧
      (∀ x ∈ c.symm '' closedBall 0 r, ¬ IsCriticalPoint (𝓡 4) L.cut x) ∧
      ∀ x ∉ c.symm '' closedBall 0 r, IsCriticalPoint (𝓡 4) L.cut x ∨
        IsCriticalPoint (𝓡 4) L'.cut x → L'.cut =ᶠ[𝓝 x] L.cut := by
  obtain ⟨e, c, r, R, η, δ, f, hc, hr, hR, hη, hδ, hkeep, hf, hf0, hf1, hout, hmodel, hcrit,
    htube⟩ := h
  have hrR := closedBall_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) hr.le
  have h0 : -η ∈ Icc (-η) η := left_mem_Icc.2 (by linarith)
  have h1 : η ∈ Icc (-η) η := right_mem_Icc.2 (by linarith)
  have h : BirthCore L' (e none) c r η δ :=
    ⟨hc, hrR.trans hR, fun x hx => by rw [← hf1, hmodel _ h0 x hx], htube⟩
  refine ⟨e, c, r, η, δ, fun k t w hw => (hkeep k t w hw).1, hδ, h, ?_, fun x hx hx' => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h2
    rw [isCriticalPoint_symm_iff L.contMDiff_cut hc ((Real.sqrt_nonneg η).trans_lt h.sqrt_lt)
      (hrR.trans hR) (fun y hy => by rw [← hf0, hmodel _ h1 y hy]) hx] at h2
    nlinarith [sq_nonneg (x 0), h2.1]
  · have h2 : x ∉ c.symm '' closedBall 0 R := by
      rintro ⟨y, hy, rfl⟩
      refine hx ⟨y, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rcases hx' with h2 | h2
      · exact hcrit η h1 y hy (hf0 ▸ h2)
      · exact hcrit (-η) h0 y hy (hf1 ▸ h2)
    have h3 : IsClosed (c.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) R) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hR)).isClosed
    filter_upwards [h3.isOpen_compl.mem_nhds h2] with z hz
    exact hf1 ▸ hout _ h0 z hz

/-- At the birth of a 1-handle and a 2-handle exactly two critical points appear, one of index one
below the level and one of index two above it, and near the other critical points the function does
not change. -/
theorem IsBirthOneTwo.exists_critical {L L' : AttachingLink M} (h : L.IsBirthOneTwo L') :
    ∃ p q, (L'.cut p < 0 ∧ IsNondegenerateCriticalPointB (𝓡 4) L'.cut p ∧
        morseIndexB (𝓡 4) L'.cut p = 1) ∧
      (0 < L'.cut q ∧ IsNondegenerateCriticalPointB (𝓡 4) L'.cut q ∧
        morseIndexB (𝓡 4) L'.cut q = 2) ∧
      ¬ IsCriticalPoint (𝓡 4) L.cut p ∧ ¬ IsCriticalPoint (𝓡 4) L.cut q ∧
      (∀ x, IsCriticalPoint (𝓡 4) L'.cut x ↔ x = p ∨ x = q ∨ IsCriticalPoint (𝓡 4) L.cut x) ∧
      ∀ x, IsCriticalPoint (𝓡 4) L.cut x → L'.cut =ᶠ[𝓝 x] L.cut := by
  obtain ⟨e, c, r, η, δ, -, -, h, h1, h2⟩ := h.exists_birthCore
  have h0 := h.pos
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ 3 * a ^ 2 = η :=
    ⟨√(η / 3), Real.sqrt_pos.2 (by positivity), by rw [Real.sq_sqrt (by positivity)]; ring⟩
  have h3 := pow_pos ha0 3
  have hr : 0 < r := (Real.sqrt_nonneg η).trans_lt h.sqrt_lt
  have hmem {b : ℝ} (hb : 3 * b ^ 2 = η) : EuclideanSpace.single 0 b ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) r := by
    refine mem_closedBall_zero_iff.2 (le_trans ?_ h.sqrt_lt.le)
    rw [PiLp.norm_single, Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
  have ha' : 3 * (-a) ^ 2 = η := by rw [neg_sq, ha]
  obtain ⟨h4, h5, h6⟩ := h.nondegenerate_and_index ha
  obtain ⟨h7, h8, h9⟩ := h.nondegenerate_and_index ha'
  refine ⟨c.symm (EuclideanSpace.single 0 a), c.symm (EuclideanSpace.single 0 (-a)),
    ⟨by rw [h4]; linarith, h5, h6.trans (ncard_of_pos ha0)⟩,
    ⟨by rw [h7]; linarith, h8, h9.trans (ncard_of_neg (neg_neg_of_pos ha0))⟩,
    h1 _ (mem_image_of_mem _ (hmem ha)), h1 _ (mem_image_of_mem _ (hmem ha')), fun x => ?_,
    fun x hx => h2 x (fun hx' => h1 x hx' hx) (.inl hx)⟩
  by_cases hx : x ∈ c.symm '' closedBall 0 r
  · rw [or_iff_left (h1 x hx)]
    obtain ⟨y, hy, rfl⟩ := hx
    have hinj {b : ℝ} (hb : 3 * b ^ 2 = η) :
        c.symm y = c.symm (EuclideanSpace.single 0 b) ↔ y = EuclideanSpace.single 0 b :=
      c.symm.injOn.eq_iff (h.closedBall_subset hy) (h.closedBall_subset (hmem hb))
    rw [isCriticalPoint_symm_iff L'.contMDiff_cut h.mem_maximalAtlas hr h.closedBall_subset
      h.cut_symm hy, hinj ha, hinj ha']
    constructor
    · rintro ⟨e0, e1, e2, e3⟩
      have hy' {b : ℝ} (hb : y 0 = b) : y = EuclideanSpace.single 0 b := by
        ext j
        fin_cases j
        · simpa using hb
        · simpa using e1
        · simpa using e2
        · simpa using e3
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)).imp hy' hy'
    · rintro (rfl | rfl) <;> simp [ha]
  · have hne {b : ℝ} (hb : 3 * b ^ 2 = η) : x ≠ c.symm (EuclideanSpace.single 0 b) :=
      fun hxb => hx (hxb ▸ mem_image_of_mem _ (hmem hb))
    rw [or_iff_right (hne ha), or_iff_right (hne ha')]
    exact ⟨fun h3 => (isCriticalPoint_congr_of_eventuallyEq (h2 x hx (.inr h3))).1 h3,
      fun h3 => (isCriticalPoint_congr_of_eventuallyEq (h2 x hx (.inl h3))).2 h3⟩

end Published5.Cerf.AttachingLink

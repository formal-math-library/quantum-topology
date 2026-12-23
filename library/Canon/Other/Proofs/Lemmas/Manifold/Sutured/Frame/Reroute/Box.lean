import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Tube

/-!
# The box about the patches of a rerouting

Near the patches the tube gives coordinates: the height `b` above the foot in the level `b = 0`,
and the foot. In them the disc, the part that stays, the patches and what is swept read in the
height and the level of the foot.

## Main definitions

* `Canon.Sutured.Frame.RerouteBox`
* `Canon.Sutured.Frame.RerouteBox.foot`

## Main results

* `Canon.Sutured.Frame.IsReroute.exists_box`
* `Canon.Sutured.Frame.RerouteBox.reading_orbit`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- A tube so thin that everything reads in the height and the level. -/
structure RerouteBox (F : Frame O P) (b : N → ℝ) (s : ℝ) (D B G X : Set N) extends
    RerouteTube F b s G where
  /-- The feet of the box proper. -/
  inner : Set N
  /-- The feet of a larger box. -/
  outer : Set N
  isCompact_inner : IsCompact inner
  isCompact_outer : IsCompact outer
  subset_inner : G ⊆ interior inner
  inner_subset : inner ⊆ interior outer
  outer_subset : outer ⊆ dom
  mem_flat_outer : ∀ p ∈ outer, level p = 0 → p ∈ flat
  /-- The cutoff between the two boxes. -/
  cut : N → ℝ
  contMDiff_cut : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ cut
  cut_mem : ∀ p, cut p ∈ Icc (0 : ℝ) 1
  cut_inner : ∀ p ∈ inner, cut p = 1
  cut_outer : ∀ p ∉ interior outer, cut p = 0
  /-- Half the height of the box. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ radius
  reading : ∀ p ∈ outer, ∀ t, |t| ≤ width → flow t p ∈ P.side →
    (flow t p ∈ discSet P F.core F.disc ↔ level (flow t p) = 0) ∧
      (level (flow t p) = 0 → flow t p ∈ D ∧ (flow t p ∈ B ↔ 0 ≤ b (flow t p))) ∧
      (b (flow t p) = 0 → (flow t p ∈ G ↔ 0 ≤ level (flow t p))) ∧
      (flow t p ∈ X ↔ b (flow t p) ≤ 0 ∧ 0 ≤ level (flow t p))

variable {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Where the real part is positive, a unit with angle zero is one, and conversely. -/
private theorem arg_eq_zero_iff_eq_one {z : ℂ} (hn : ‖z‖ = 1) :
    Complex.arg z = 0 ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [h, hn] at this
  simpa using this.symm

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The angle has the sign of the imaginary part. -/
private theorem mul_arg_nonneg_iff (hs : s = 1 ∨ s = -1) {z : ℂ} (hre : 0 < z.re) :
    0 ≤ s * Complex.arg z ↔ 0 ≤ s * z.im := by
  rcases hs with rfl | rfl
  · simp [Complex.arg_nonneg_iff]
  · simp only [neg_mul, one_mul, neg_nonneg]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h.lt_or_eq with h | h
      · exact (Complex.arg_neg_iff.1 h).le
      · exact (Complex.arg_eq_zero_iff.1 h).2.le
    · rcases h.lt_or_eq with h | h
      · exact (Complex.arg_neg_iff.2 h).le
      · exact (Complex.arg_eq_zero_iff.2 ⟨hre.le, h⟩).le

omit [SigmaCompactSpace N] in
/-- Near the patches everything reads in `b` and the level. -/
private theorem IsReroute.eventually_reading (h : F.IsReroute b s D B G X)
    (τ : F.RerouteTube b s G) {x : N} (hx : x ∈ G) :
    ∀ᶠ y in 𝓝 x, y ∈ P.side →
      (y ∈ discSet P F.core F.disc ↔ τ.level y = 0) ∧
      (τ.level y = 0 → y ∈ D ∧ (y ∈ B ↔ 0 ≤ b y)) ∧
      (b y = 0 → (y ∈ G ↔ 0 ≤ τ.level y)) ∧ (y ∈ X ↔ b y ≤ 0 ∧ 0 ≤ τ.level y) := by
  have hDd := F.subset_discSet h.mem_discs
  by_cases hxB : x ∈ B
  · have hxd := hDd (h.subset_disc hxB)
    have hre : ∀ᶠ y in 𝓝 x, 0 < (F.disc y).re :=
      continuousAt_const.eventually_lt
        (Complex.continuous_re.comp F.contMDiff.continuous).continuousAt
        (by simp [show F.disc x = 1 from hxd.2])
    have hk : ∀ᶠ y in 𝓝 x, ∀ i, F.core i y < 0 := eventually_all.2 fun i =>
      (F.continuous_core i).continuousAt.eventually_lt continuousAt_const (h.core_neg x (.inr hx) i)
    filter_upwards [τ.eventually_level x hxd, hre, hk,
      F.eventually_mem_of_mem_discs h.mem_discs (h.subset_disc hxB),
      h.eventually_kept_arcs x ⟨hxB, hx⟩, h.eventually_patches_arcs x ⟨hxB, hx⟩,
      h.eventually_swept_arcs x ⟨hxB, hx⟩] with y hq hre hk hD hkept hG hX hy
    have hoff : y ∈ offCores P F.core := ⟨hy, fun i => (hk i).le⟩
    have hn := F.norm_eq_one y hoff
    have hd : y ∈ discSet P F.core F.disc ↔ τ.level y = 0 := by
      rw [hq, mul_eq_zero, or_iff_right (by rcases h.sign_eq with rfl | rfl <;> norm_num),
        arg_eq_zero_iff_eq_one hn]
      exact ⟨fun h => h.2, fun h => ⟨hoff, h⟩⟩
    have hsg : 0 ≤ τ.level y ↔ 0 ≤ s * (F.disc y).im := by
      rw [hq]; exact mul_arg_nonneg_iff h.sign_eq hre
    refine ⟨hd, fun h0 => ⟨hD (hd.2 h0), hkept (hD (hd.2 h0))⟩, fun hb => ?_, ?_⟩
    · rw [hG hy, hsg]
      exact and_iff_right hb
    · rw [hX hy, hsg]
  · have hxd : x ∉ discSet P F.core F.disc := fun hd => hxB (h.inter_discSet ⟨hx, hd⟩)
    filter_upwards [F.isCompact_discSet.isClosed.isOpen_compl.mem_nhds hxd,
      τ.contMDiff_level.continuous.continuousAt.eventually_const_lt (τ.level_pos x hx hxd),
      h.eventually_patches x ⟨hx, hxB⟩, h.eventually_swept_patches x ⟨hx, hxB⟩]
      with y hd hq hG hX hy
    exact ⟨iff_of_false hd hq.ne', fun h0 => absurd h0 hq.ne',
      fun hb => iff_of_true ((hG hy).2 hb) hq.le, (hX hy).trans (and_iff_left hq.le).symm⟩

/-- The box exists in any neighbourhood of the patches. -/
theorem IsReroute.exists_box (h : F.IsReroute b s D B G X) {U : Set N} (hU : IsOpen U)
    (hGU : G ⊆ U) :
    ∃ β : F.RerouteBox b s D B G X,
      ∀ p ∈ β.outer, ∀ t, |t| ≤ β.width → β.flow t p ∈ U := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨τ⟩ := h.nonempty_tube
  let W : Set N := interior {y | y ∈ P.side →
      (y ∈ discSet P F.core F.disc ↔ τ.level y = 0) ∧
      (τ.level y = 0 → y ∈ D ∧ (y ∈ B ↔ 0 ≤ b y)) ∧
      (b y = 0 → (y ∈ G ↔ 0 ≤ τ.level y)) ∧ (y ∈ X ↔ b y ≤ 0 ∧ 0 ≤ τ.level y)}
  obtain ⟨K₀, hK₀, hGK₀, hK₀V⟩ := exists_compact_between h.isCompact_patches
    (τ.isOpen_dom.inter ((isOpen_interior.inter hU).inter
      ((isOpen_ne_fun τ.contMDiff_level.continuous continuous_const).union τ.isOpen_flat)))
    (show G ⊆ τ.dom ∩ (W ∩ U ∩ ({y | τ.level y ≠ 0} ∪ τ.flat)) from fun x hx =>
      ⟨τ.subset_dom hx, ⟨mem_interior_iff_mem_nhds.2 (h.eventually_reading τ hx), hGU hx⟩,
        (em (τ.level x = 0)).symm.imp id (τ.mem_flat x hx)⟩)
  obtain ⟨K₁, hK₁, hGK₁, hK₁K₀⟩ :=
    exists_compact_between h.isCompact_patches isOpen_interior hGK₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hK₀.eventually_forall_of_forall_eventually (P := fun (t : ℝ) p => τ.flow t p ∈ W ∩ U)
      fun p hp => τ.contMDiff_flow.continuous.continuousAt.eventually_mem
        ((isOpen_interior.inter hU).mem_nhds (show τ.flow ((0 : ℝ), p).1 ((0 : ℝ), p).2 ∈ W ∩ U by
          simpa [τ.flow_zero] using (hK₀V hp).2.1)))
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hK₁.isClosed
    (disjoint_left.2 fun x hx hxS => hx (hK₁K₀ hxS))
  have hin : ∀ p ∈ K₀, ∀ t, |t| ≤ min (r / 2) τ.radius → τ.flow t p ∈ W ∩ U :=
    fun p hp t ht => hball (y := t) (by
      rw [Real.dist_eq, sub_zero]
      linarith [ht.trans (min_le_left _ _)]) p hp
  exact ⟨{
    toRerouteTube := τ
    inner := K₁
    outer := K₀
    isCompact_inner := hK₁
    isCompact_outer := hK₀
    subset_inner := hGK₁
    inner_subset := hK₁K₀
    outer_subset := fun x hx => (hK₀V hx).1
    mem_flat_outer := fun p hp h0 => (hK₀V hp).2.2.resolve_left (not_not.2 h0)
    cut := χ
    contMDiff_cut := χ.contMDiff
    cut_mem := hχI
    cut_inner := fun p hp => hχ1 hp
    cut_outer := fun p hp => hχ0 hp
    width := min (r / 2) τ.radius
    width_pos := lt_min (half_pos hr) τ.radius_pos
    width_le := min_le_right _ _
    reading := fun p hp t ht => interior_subset (hin p hp t ht).1 },
    fun p hp t ht => (hin p hp t ht).2⟩

namespace RerouteBox

variable (β : F.RerouteBox b s D B G X)

/-- The point of the level below or above a point. -/
def foot (x : N) : N := β.flow (-b x) x

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The foot depends smoothly on the point. -/
theorem contMDiff_foot (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ β.foot :=
  β.contMDiff_flow.comp (hb.neg.prodMk contMDiff_id)

/-- The foot depends continuously on the point. -/
theorem continuous_foot (hb : Continuous b) : Continuous β.foot :=
  β.contMDiff_flow.continuous.comp (hb.neg.prodMk continuous_id)

/-- A point of the level is its own foot. -/
theorem foot_of_eq_zero {x : N} (hx : b x = 0) : β.foot x = x := by
  simp [foot, hx, β.flow_zero]

/-- Each point lies over its foot at its height. -/
@[simp]
theorem flow_foot (x : N) : β.flow (b x) (β.foot x) = x := by
  rw [foot, ← β.flow_add, add_neg_cancel, β.flow_zero]

/-- The foot of a point of the box is in the level. -/
theorem b_foot {x : N} (hx : |b x| ≤ β.width) (hp : β.foot x ∈ β.outer) : b (β.foot x) = 0 := by
  have := β.b_flow _ (β.outer_subset hp) (b x) (hx.trans β.width_le)
  rw [β.flow_foot] at this
  linarith

variable {p : N} {t : ℝ} (hp : p ∈ β.outer) (hbp : b p = 0) (ht : |t| ≤ β.width)
include hp ht

/-- An orbit keeps to one side of the edge. -/
theorem height_orbit : (0 ≤ P.height (β.flow t p) ↔ 0 ≤ P.height p) ∧
    (P.height (β.flow t p) = 0 ↔ P.height p = 0) :=
  β.height_flow p (β.outer_subset hp) t (ht.trans β.width_le)

/-- An orbit keeps off the cores and the sutures. -/
theorem off_orbit : (∀ i, F.core i (β.flow t p) < 0) ∧ β.flow t p ∉ P.sutures :=
  β.off p (β.outer_subset hp) t (ht.trans β.width_le)

include hbp

/-- The height along an orbit. -/
theorem b_orbit : b (β.flow t p) = t := by
  rw [β.b_flow p (β.outer_subset hp) t (ht.trans β.width_le), hbp, zero_add]

/-- The foot along an orbit. -/
theorem foot_orbit : β.foot (β.flow t p) = p := by
  rw [foot, β.b_orbit hp hbp ht, ← β.flow_add, neg_add_cancel, β.flow_zero]

/-- What is read along an orbit in the piece. -/
theorem reading_orbit (hs : β.flow t p ∈ P.side) :
    (β.flow t p ∈ discSet P F.core F.disc ↔ β.level p = 0) ∧
      (β.level p = 0 → β.flow t p ∈ D ∧ (β.flow t p ∈ B ↔ 0 ≤ t)) ∧
      (p ∈ G ↔ 0 ≤ β.level p) ∧ (β.flow t p ∈ X ↔ t ≤ 0 ∧ 0 ≤ β.level p) := by
  obtain ⟨h1, h2, -, h4⟩ := β.reading p hp t ht hs
  obtain ⟨e1, e2⟩ := β.level_flow p (β.outer_subset hp) t (ht.trans β.width_le)
  rw [β.b_orbit hp hbp ht] at h2 h4
  have h3 := (β.reading p hp 0 (by simpa using β.width_pos.le) (by
    rw [β.flow_zero]; exact (β.height_orbit hp ht).1.1 hs)).2.2.1
  rw [β.flow_zero] at h3
  refine ⟨h1.trans e2, fun hz => ?_, h3 hbp, ?_⟩
  · obtain ⟨a, a'⟩ := h2 (e2.2 hz)
    exact ⟨a, a'⟩
  · rw [h4]
    refine and_congr_right' ?_
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, e1, eq_comm, e2, eq_comm]

end RerouteBox

end Canon.Sutured.Frame

end

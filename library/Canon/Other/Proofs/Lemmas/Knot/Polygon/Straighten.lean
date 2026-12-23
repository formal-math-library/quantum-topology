import Canon.Other.Proofs.Lemmas.Knot.Polygon.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Corner
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Straightening a smoothed polygon

An embedded polygon can be run through at constant speed, so that at each vertex the bend either
vanishes or is independent of the velocity before it. For all small widths one injective piecewise
affine map then carries the chords of the smoothed curve between given times onto the chords of
the polygon itself, as soon as the times include those where each rounded corner starts, is
centred and ends.

## Main results

* `Canon.Polygon.IsEmbedded.exists_isTimed_bend`
* `Canon.Polygon.IsEmbedded.exists_straightening`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Polygon

variable {m : ℕ}

namespace IsTimed

section Module

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {p : ℕ → F} {τ : ℕ → ℝ} (h : IsTimed m p τ)
include h

omit [AddCommGroup F] [Module ℝ F] in
/-- Every time of the half-open unit interval is on one edge. -/
theorem exists_time_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ i < m, τ i ≤ t ∧ t < τ (i + 1) := by
  classical
  have hlast : t < τ (m - 1 + 1) := by rw [Nat.sub_add_cancel h.pos, h.time_last]; exact ht.2
  have hex : ∃ i, t < τ (i + 1) := ⟨m - 1, hlast⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hlast).trans_lt (Nat.sub_lt h.pos one_pos), ?_,
    Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, h.time_zero]; exact ht.1
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel h0] at this
    exact not_lt.1 this

/-- The vertex that ends an edge, with the velocity that arrives there and its time, which is
counted one period back for the last edge. -/
theorem exists_next {i : ℕ} (hi : i < m) :
    ∃ j < m, p j = p (i + 1) ∧ velocity m p τ (j + (m - 1)) = velocity m p τ i ∧
      ∃ n : ℤ, (n = 0 ∨ n = 1) ∧ τ (i + 1) = n + τ j := by
  rcases Nat.lt_or_ge (i + 1) m with hlt | hge
  · exact ⟨i + 1, hlt, rfl, by rw [show i + 1 + (m - 1) = i + m by omega, velocity_add_self], 0,
      .inl rfl, by simp⟩
  · obtain rfl : m = i + 1 := by omega
    exact ⟨0, h.pos, h.closed.symm, by rw [Nat.zero_add, Nat.add_sub_cancel], 1, .inr rfl,
      by simp [h.time_zero, h.time_last]⟩

/-- On the straight part of an edge the curve is the motion along it, for every shape of hinge. -/
theorem curve_eq_of_straight {r : ℝ → ℝ} {δ : ℝ} (hr : IsHinge r δ) (hδ : 0 < δ) {i : ℕ}
    (hi : i < m) {t : ℝ} (ht : τ i + δ ≤ t) (ht' : t ≤ τ (i + 1) - δ) :
    curve m p τ r t = p i + (t - τ i) • velocity m p τ i := by
  have h0 := h.time_mem hi.le
  have h1 := h.time_mem (j := i + 1) hi
  rw [curve, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, h.hinged_eq_corner hr hi.le
    (fun k hk => by linarith [h.time_le hk.le hi.le])
    (fun k hk hk' => by linarith [h.time_le (show i + 1 ≤ k from hk) hk'])]
  rw [corner, hr.eq_self _ (by linarith), bend]
  module

/-- The plain curve is at each vertex at its time. -/
theorem curve_max_time {j : ℕ} (hj : j ≤ m) : curve m p τ (max · 0) (τ j) = p j := by
  have key : ∀ k < m, curve m p τ (max · 0) (τ k) = p k := fun k hk => by
    simpa using h.curve_max_eq hk (x := 0) le_rfl (sub_pos.2 (h.time_lt k hk)) 0
  rcases hj.lt_or_eq with hlt | rfl
  · exact key j hlt
  · rw [h.time_last, h.closed, ← key 0 h.pos, h.time_zero]
    simp [curve]

/-- On a closed edge the plain curve is the motion along it. -/
theorem curve_max_eq_of_mem_Icc {i : ℕ} (hi : i < m) {t : ℝ} (ht : t ∈ Icc (τ i) (τ (i + 1))) :
    curve m p τ (max · 0) t = p i + (t - τ i) • velocity m p τ i := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · have e := h.curve_max_eq hi (x := t - τ i) (sub_nonneg.2 ht.1) (by linarith) 0
    rwa [Int.cast_zero, zero_add, add_sub_cancel] at e
  · rw [h.curve_max_time hi, ← h.edge_eq hi]

/-- Between two times of one closed edge the plain curve runs straight, inside that edge. -/
theorem curve_max_chord {i : ℕ} (hi : i < m) {a b : ℝ} (ha : τ i ≤ a) (hab : a ≤ b)
    (hb : b ≤ τ (i + 1)) :
    (∀ c ∈ Icc (0 : ℝ) 1, curve m p τ (max · 0) (a + c * (b - a)) = curve m p τ (max · 0) a +
        c • (curve m p τ (max · 0) b - curve m p τ (max · 0) a)) ∧
      segment ℝ (curve m p τ (max · 0) a) (curve m p τ (max · 0) b) ⊆
        segment ℝ (p i) (p (i + 1)) := by
  have hA := h.curve_max_eq_of_mem_Icc hi ⟨ha, hab.trans hb⟩
  have hB := h.curve_max_eq_of_mem_Icc hi ⟨ha.trans hab, hb⟩
  refine ⟨fun c hc => ?_, (convex_segment _ _).segment_subset ?_ ?_⟩
  · rw [h.curve_max_eq_of_mem_Icc hi ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩, hA, hB]
    module
  all_goals
    have g0 : 0 < τ (i + 1) - τ i := sub_pos.2 (h.time_lt i hi)
    rw [segment_eq_image']
  · exact ⟨(a - τ i) / (τ (i + 1) - τ i), ⟨div_nonneg (by linarith) g0.le,
      (div_le_one g0).2 (by linarith)⟩, by rw [hA, velocity_of_lt hi, smul_smul, div_eq_mul_inv]⟩
  · exact ⟨(b - τ i) / (τ (i + 1) - τ i), ⟨div_nonneg (by linarith) g0.le,
      (div_le_one g0).2 (by linarith)⟩, by rw [hB, velocity_of_lt hi, smul_smul, div_eq_mul_inv]⟩

end Module

end IsTimed

/-- An embedded polygon can be timed so that at each vertex the bend vanishes or is independent
of the velocity before it: run through it at constant speed. -/
theorem IsEmbedded.exists_isTimed_bend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ → F} (h : IsEmbedded m p) : ∃ τ, IsTimed m p τ ∧ ∀ j < m, bend m p τ j = 0 ∨
      LinearIndependent ℝ ![velocity m p τ (j + (m - 1)), bend m p τ j] := by
  set L := ∑ i ∈ Finset.range m, ‖p (i + 1) - p i‖
  have hpos : ∀ i < m, 0 < ‖p (i + 1) - p i‖ := fun i hi => norm_pos_iff.2 (h.edge_ne_zero hi)
  have hL : 0 < L := Finset.sum_pos (fun i hi => hpos i (Finset.mem_range.1 hi))
    (Finset.nonempty_range_iff.2 h.pos.ne')
  let τ : ℕ → ℝ := fun k => (∑ i ∈ Finset.range k, ‖p (i + 1) - p i‖) / L
  have hstep : ∀ k, τ (k + 1) - τ k = ‖p (k + 1) - p k‖ / L := fun k => by
    simp only [τ, Finset.sum_range_succ]; ring
  have hτ : IsTimed m p τ := ⟨h.pos, h.closed, by simp [τ], div_self hL.ne', fun k hk => by
    linarith [hstep k, div_pos (hpos k hk) hL]⟩
  have hspeed : ∀ k, ‖velocity m p τ k‖ = L := fun k => by
    have hk := hpos _ (Nat.mod_lt k h.pos)
    simp only [velocity, hstep, norm_smul, norm_inv, norm_div, Real.norm_eq_abs, abs_norm,
      abs_of_pos hL]
    field_simp
  refine ⟨τ, hτ, fun j hj => or_iff_not_imp_left.2 fun hb => ?_⟩
  set u := velocity m p τ (j + (m - 1)) with hu
  have hu0 : u ≠ 0 := fun e => hL.ne' (by rw [← hspeed (j + (m - 1)), ← hu, e, norm_zero])
  refine (LinearIndependent.pair_iff' hu0).2 fun c hc => ?_
  -- a dependent bend would turn the polygon straight back
  have hv : velocity m p τ j = (1 + c) • u := by
    rw [add_smul, one_smul, hc, bend, ← hu]; abel
  have hc' : |1 + c| = 1 := by
    have := hspeed j
    rw [hv, norm_smul, Real.norm_eq_abs, hspeed] at this
    exact mul_right_cancel₀ hL.ne' (by rw [this, one_mul])
  rcases abs_eq_abs.1 (hc'.trans (abs_one).symm) with hc1 | hc1
  · rw [show c = 0 by linarith, zero_smul] at hc
    exact hb hc.symm
  obtain ⟨i, hi, hij, hvi⟩ : ∃ i < m, p (i + 1) = p j ∧ u = velocity m p τ i := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact ⟨m - 1, Nat.sub_lt h.pos one_pos,
        by rw [show m - 1 + 1 = m by omega, h.closed], by rw [hu, Nat.zero_add]⟩
    · exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h0],
        by rw [hu, show j + (m - 1) = j - 1 + m by omega, velocity_add_self]⟩
  refine h.edge_ne_neg_smul hi hj hij (c := (τ (j + 1) - τ j) / (τ (i + 1) - τ i))
    (div_pos (sub_pos.2 (hτ.time_lt j hj)) (sub_pos.2 (hτ.time_lt i hi))) ?_
  rw [hτ.edge_eq hj, hv, hc1, hvi, velocity_of_lt hi, add_sub_cancel_left, smul_smul, smul_smul]
  congr 1
  field_simp

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {p : ℕ → E} {τ : ℕ → ℝ}

/-- One piecewise affine bijection of space onto its image straightens the polygon inscribed in a
smoothed polygon at the times `D` onto the polygon. -/
theorem IsEmbedded.exists_straightening (h : IsEmbedded m p) (hτ : IsTimed m p τ)
    (hbend : ∀ j < m, bend m p τ j = 0 ∨
      LinearIndependent ℝ ![velocity m p τ (j + (m - 1)), bend m p τ j]) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ D : Finset ℝ, (D : Set ℝ) ⊆ Icc 0 1 →
      (∀ j < m, τ j ∈ D ∧ τ j + δ ∈ D ∧ τ (j + 1) - δ ∈ D ∧ τ (j + 1) ∈ D) →
      ∃ G : E → E, IsPiecewiseAffineOn G univ ∧ Function.Injective G ∧
        ∀ a ∈ D, ∀ b ∈ D, a < b → (∀ s ∈ D, s ≤ a ∨ b ≤ s) → ∀ c ∈ Icc (0 : ℝ) 1,
          G (curve m p τ (smoothedMax δ) a +
              c • (curve m p τ (smoothedMax δ) b - curve m p τ (smoothedMax δ) a)) =
            curve m p τ (max · 0) a +
              c • (curve m p τ (max · 0) b - curve m p τ (max · 0) a) := by
  classical
  set u : ℕ → E := fun j => velocity m p τ (j + (m - 1))
  set β : ℕ → E := fun j => bend m p τ j
  set C := ∑ j ∈ Finset.range m, (‖u j‖ + 4 * ‖β j‖ + 6)
  have hC : ∀ j < m, ‖u j‖ + 4 * ‖β j‖ + 6 ≤ C := fun j hj =>
    Finset.single_le_sum (f := fun j => ‖u j‖ + 4 * ‖β j‖ + 6) (fun _ _ => by positivity)
      (Finset.mem_range.2 hj)
  -- widths so small that each corner keeps to its own vertex
  have hsep : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l ∈ Iio m, ∀ i ∈ Iio m,
      2 * δ < τ (i + 1) - τ i ∧ (p l ≠ p i → 2 * C * δ ≤ ‖p i - p l‖) ∧
        (p l ∉ segment ℝ (p i) (p (i + 1)) →
          ∀ z ∈ segment ℝ (p i) (p (i + 1)), C * δ ≤ ‖z - p l‖) := by
    refine (finite_Iio m).eventually_all.2 fun l _ => (finite_Iio m).eventually_all.2 fun i hi => ?_
    have lin : ∀ K ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * δ ≤ ε := fun K ε hε =>
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero K)).eventually_le_const hε
        |>.filter_mono nhdsWithin_le_nhds
    have hg : 0 < τ (i + 1) - τ i := sub_pos.2 (hτ.time_lt i hi)
    refine ((lin 2 _ (half_pos hg)).mono fun δ hδ => lt_of_le_of_lt hδ (half_lt_self hg)).and
      (Filter.Eventually.and ?_ ?_)
    · rcases eq_or_ne (p l) (p i) with e | e
      · exact Eventually.of_forall fun _ h => absurd e h
      · exact (lin _ _ (norm_pos_iff.2 (sub_ne_zero.2 e.symm))).mono fun _ hδ _ => hδ
    · by_cases hl : p l ∈ segment ℝ (p i) (p (i + 1))
      · exact Eventually.of_forall fun _ h => absurd hl h
      · have hK : IsClosed (segment ℝ (p i) (p (i + 1))) := by
          rw [← convexHull_pair]
          exact (((finite_singleton _).insert _).isCompact_convexHull (𝕜 := ℝ)).isClosed
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hl
        refine (lin C ε hε).mono fun δ hδ _ z hz => hδ.trans (not_lt.1 fun hlt => ?_)
        exact hball (Metric.mem_ball.2 (by rwa [dist_eq_norm])) hz
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsep
  refine ⟨δ₁, hδ₁, fun δ hδ D hD01 hD => ?_⟩
  have hsmall : ∀ l < m, ∀ i < m, _ := fun l hl i hi => hsub hδ l hl i hi
  obtain ⟨hδ0, -⟩ := hδ
  have hgap : ∀ i < m, 2 * δ < τ (i + 1) - τ i := fun i hi => (hsmall i hi i hi).1
  have hr := isHinge_smoothedMax hδ0
  set S : ℕ → Finset ℝ := fun j =>
    ((D ∪ D.image (· - 1)).image (· - τ j)).filter (· ∈ Icc (-δ) δ)
  have hS : ∀ j < m, (0 : ℝ) ∈ S j ∧ -δ ∈ S j ∧ δ ∈ S j := fun j hj => by
    have mem : ∀ x ∈ Icc (-δ) δ, τ j + x ∈ D ∪ D.image (· - 1) → x ∈ S j := fun x hx hxD =>
      Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hxD, add_sub_cancel_left _ _⟩, hx⟩
    refine ⟨mem 0 ⟨by linarith, hδ0.le⟩ (Finset.mem_union_left _ (by simpa using (hD j hj).1)),
      mem _ ⟨le_rfl, by linarith⟩ ?_,
      mem δ ⟨by linarith, le_rfl⟩ (Finset.mem_union_left _ (hD j hj).2.1)⟩
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine Finset.mem_union_right _ (Finset.mem_image.2
        ⟨τ (m - 1 + 1) - δ, (hD _ (Nat.sub_lt h.pos one_pos)).2.2.1, ?_⟩)
      rw [show m - 1 + 1 = m by omega, hτ.time_last, hτ.time_zero]
      ring
    · have := (hD (j - 1) (by omega)).2.2.1
      rw [Nat.sub_add_cancel h0] at this
      exact Finset.mem_union_left _ (by rwa [← sub_eq_add_neg])
  have hshear : ∀ j, ∃ g : E → E, IsPiecewiseAffineOn g univ ∧ Function.Injective g ∧
      (j < m → (∀ z, C * δ ≤ ‖z - p j‖ → g z = z) ∧
        (∀ x y : ℝ, δ ≤ |x| → g (p j + x • u j + y • β j) = p j + x • u j + y • β j) ∧
        ∀ x₀ ∈ S j, ∀ x₁ ∈ S j, x₀ ≤ x₁ → (∀ s ∈ S j, s ≤ x₀ ∨ x₁ ≤ s) → ∀ c ∈ Icc (0 : ℝ) 1,
          g (corner m p τ (smoothedMax δ) j x₀ + c • (corner m p τ (smoothedMax δ) j x₁ -
              corner m p τ (smoothedMax δ) j x₀)) =
            corner m p τ (max · 0) j x₀ +
              c • (corner m p τ (max · 0) j x₁ - corner m p τ (max · 0) j x₀)) := fun j => by
    by_cases hj : j < m
    · obtain ⟨g, hg, hginj, hfar, hax, hmap⟩ := PLDisc.exists_corner_shear (p j) (u j) (β j)
        (hbend j hj) hδ0 (r := smoothedMax δ)
        (fun x => by rw [abs_sub_comm]; exact abs_smoothedMax_sub_max_le hδ0 x)
        (hr.eq_zero _ le_rfl) (hr.eq_self _ le_rfl) (S := S j)
        (fun x hx => (Finset.mem_filter.1 hx).2) (hS j hj).1 (hS j hj).2.1 (hS j hj).2.2
      exact ⟨g, hg, hginj, fun _ => ⟨fun z hz => hfar z
        ((mul_le_mul_of_nonneg_right (hC j hj) hδ0.le).trans hz), hax, hmap⟩⟩
    · exact ⟨id, (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) univ).congr
        fun _ _ => rfl, Function.injective_id, fun hj' => absurd hj' hj⟩
  choose g hgPA hginj hg using hshear
  obtain ⟨G, hG, hGinj, hGfix, hGone⟩ : ∃ G : E → E, IsPiecewiseAffineOn G univ ∧
      Function.Injective G ∧ (∀ z, (∀ l < m, g l z = z) → G z = z) ∧
      ∀ j < m, ∀ z w, g j z = w → (∀ l < m, l ≠ j → g l z = z ∧ g l w = w) → G z = w := by
    suffices ∀ k, ∃ G : E → E, IsPiecewiseAffineOn G univ ∧ Function.Injective G ∧
        (∀ z, (∀ l < k, g l z = z) → G z = z) ∧
        ∀ j < k, ∀ z w, g j z = w → (∀ l < k, l ≠ j → g l z = z ∧ g l w = w) → G z = w from this m
    intro k
    induction k with
    | zero => exact ⟨id, (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E)
        univ).congr fun _ _ => rfl, Function.injective_id, fun _ _ => rfl,
        fun j hj => absurd hj j.not_lt_zero⟩
    | succ k ih =>
      obtain ⟨G, hG, hGi, hfix, hone⟩ := ih
      refine ⟨g k ∘ G, (hgPA k).comp hG (mapsTo_univ _ _), (hginj k).comp hGi, fun z hz => ?_,
        fun j hj z w hzw hoth => ?_⟩
      · rw [Function.comp_apply, hfix z fun l hl => hz l (hl.trans k.lt_succ_self),
          hz k k.lt_succ_self]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · rw [Function.comp_apply, hone j hlt z w hzw fun l hl hlj =>
            hoth l (hl.trans k.lt_succ_self) hlj]
          exact (hoth k k.lt_succ_self (Nat.ne_of_lt hlt).symm).2
        · rw [Function.comp_apply, hfix z fun l hl => (hoth l (hl.trans j.lt_succ_self) hl.ne).1,
            hzw]
  refine ⟨G, hG, hGinj, fun a ha b hb hab hgapD c hc => ?_⟩
  -- the chord of one corner
  have window : ∀ j < m, ∀ n : ℤ, (n = 0 ∨ n = 1) → a - n - τ j ∈ Icc (-δ) δ →
      b - n - τ j ∈ Icc (-δ) δ →
      G (curve m p τ (smoothedMax δ) a +
          c • (curve m p τ (smoothedMax δ) b - curve m p τ (smoothedMax δ) a)) =
        curve m p τ (max · 0) a +
          c • (curve m p τ (max · 0) b - curve m p τ (max · 0) a) := by
    intro j hj n hn hx₀ hx₁
    set x₀ := a - n - τ j with hx₀e
    set x₁ := b - n - τ j with hx₁e
    have hat : ∀ {r : ℝ → ℝ}, IsHinge r δ → ∀ t : ℝ, t - n - τ j ∈ Icc (-δ) δ →
        curve m p τ r t = corner m p τ r j (t - n - τ j) := fun hr' t ht => by
      obtain ⟨i, hi, e⟩ := hτ.exists_prev_gap hj
      have := hτ.curve_eq_corner hr' hj (x := t - n - τ j)
        ⟨by linarith [hgap i hi, ht.1], by linarith [hgap j hj, ht.2]⟩ n
      rwa [show (n : ℝ) + (τ j + (t - n - τ j)) = t by ring] at this
    rw [hat hr a hx₀, hat hr b hx₁, hat (isHinge_max hδ0.le) a hx₀,
      hat (isHinge_max hδ0.le) b hx₁]
    have memS : ∀ t ∈ D, t - n - τ j ∈ Icc (-δ) δ → t - n - τ j ∈ S j := fun t ht hxt => by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨t - n, ?_, rfl⟩, hxt⟩
      rcases hn with rfl | rfl
      · exact Finset.mem_union_left _ (by simpa using ht)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, ht, by simp⟩)
    have hgapS : ∀ s ∈ S j, s ≤ x₀ ∨ x₁ ≤ s := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hs).1
      have h01a := hD01 ha
      have h01b := hD01 hb
      rcases Finset.mem_union.1 ht with ht | ht
      · have h01 := hD01 ht
        rcases hn with rfl | rfl
        · exact (hgapD t ht).imp (fun e => by simp [x₀, e]) fun e => by simp [x₁, e]
        · refine .inr ?_
          simp only [x₁, Int.cast_one]
          linarith [h01.1, h01b.2]
      · obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
        have h01 := hD01 ht'
        rcases hn with rfl | rfl
        · refine .inl ?_
          simp only [x₀, Int.cast_zero]
          linarith [h01.2, h01a.1]
        · exact (hgapD t ht').imp (fun e => by simp [x₀, e]) fun e => by simp [x₁, e]
    refine hGone j hj _ _ ((hg j hj).2.2 x₀ (memS a ha hx₀) x₁ (memS b hb hx₁)
      (by simp only [x₀, x₁]; linarith) hgapS c hc) fun l hl hlj => ?_
    -- all this is too near `p j` for the other shears
    have hne : p l ≠ p j := fun e => hlj
      (h.injective l hl j hj 0 ⟨le_rfl, one_pos⟩ 0 ⟨le_rfl, one_pos⟩ (by simpa using e)).1
    have hfar := (hsmall l hl j hj).2.1 hne
    have near : ∀ {r : ℝ → ℝ}, (∀ x, |r x - max x 0| ≤ δ) → ∀ x ∈ Icc (-δ) δ,
        corner m p τ r j x ∈ Metric.closedBall (p j) (C * δ) := fun {r} hr' x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm, corner, add_assoc, add_sub_cancel_left]
      refine ((norm_add_le _ _).trans (add_le_add
        ((norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (abs_le.2 hx) (norm_nonneg _)))
        ((norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (?_ : ‖r x‖ ≤ 2 * δ)
          (norm_nonneg _))))).trans ?_
      · rw [Real.norm_eq_abs]
        have := abs_le.1 (hr' x)
        rw [abs_le]
        constructor <;> linarith [le_max_right x 0, max_le hx.2 hδ0.le]
      · nlinarith [hC j hj, norm_nonneg (u j), norm_nonneg (β j)]
    have hfix : ∀ z ∈ Metric.closedBall (p j) (C * δ), g l z = z := fun z hz => by
      refine (hg l hl).1 z ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have := norm_sub_le_norm_sub_add_norm_sub (p j) z (p l)
      rw [norm_sub_rev (p j) z] at this
      linarith
    have hmax : ∀ x : ℝ, |max x 0 - max x 0| ≤ δ := fun x => by simp [hδ0.le]
    constructor <;> refine hfix _ ((convex_closedBall _ _).add_smul_sub_mem ?_ ?_ hc)
    · exact near (abs_smoothedMax_sub_max_le hδ0) _ hx₀
    · exact near (abs_smoothedMax_sub_max_le hδ0) _ hx₁
    · exact near hmax _ hx₀
    · exact near hmax _ hx₁
  obtain ⟨i, hi, hia, hai⟩ := hτ.exists_time_mem ⟨(hD01 ha).1, hab.trans_le (hD01 hb).2⟩
  have hbi : b ≤ τ (i + 1) := (hgapD _ (hD i hi).2.2.2).resolve_left hai.not_ge
  rcases hgapD _ (hD i hi).2.1 with hδa | hbδ
  swap
  · exact window i hi 0 (.inl rfl) ⟨by simp; linarith, by simp; linarith⟩
      ⟨by simp; linarith, by simp; linarith⟩
  obtain ⟨j, hj, hpj, hvj, n, hn, hτn⟩ := hτ.exists_next hi
  rcases hgapD _ (hD i hi).2.2.1 with hδa' | hbδ'
  · exact window j hj n hn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  -- the straight part of an edge, which every shear fixes
  rw [hτ.curve_eq_of_straight hr hδ0 hi hδa (by linarith),
    hτ.curve_eq_of_straight hr hδ0 hi (by linarith) hbδ',
    hτ.curve_max_eq_of_mem_Icc hi ⟨hia, hai.le⟩, hτ.curve_max_eq_of_mem_Icc hi ⟨by linarith, hbi⟩]
  refine hGfix _ fun l hl => ?_
  rw [show p i + (a - τ i) • velocity m p τ i + c • (p i + (b - τ i) • velocity m p τ i -
    (p i + (a - τ i) • velocity m p τ i)) =
    p i + (a - τ i + c * (b - a)) • velocity m p τ i by module]
  set x := a - τ i + c * (b - a)
  have hx1 : δ ≤ x := by simp only [x]; nlinarith [hc.1]
  have hx2 : x ≤ τ (i + 1) - τ i - δ := by simp only [x]; nlinarith [hc.2]
  have hz : p i + x • velocity m p τ i ∈ segment ℝ (p i) (p (i + 1)) := by
    rw [segment_eq_image']
    refine ⟨x / (τ (i + 1) - τ i), ⟨div_nonneg (by linarith) (by linarith [hgap i hi]),
      (div_le_one (by linarith [hgap i hi])).2 (by linarith)⟩, ?_⟩
    rw [velocity_of_lt hi, smul_smul, div_eq_mul_inv]
  by_cases hlseg : p l ∈ segment ℝ (p i) (p (i + 1))
  swap
  · exact (hg l hl).1 _ ((hsmall l hl i hi).2.2 hlseg _ hz)
  rw [segment_eq_image'] at hlseg
  obtain ⟨c', hc', hpl⟩ := hlseg
  dsimp only at hpl
  rcases hc'.2.lt_or_eq with hlt | rfl
  · obtain ⟨rfl, -⟩ := h.injective l hl i hi 0 ⟨le_rfl, one_pos⟩ c' ⟨hc'.1, hlt⟩
      (by simpa using hpl.symm)
    rw [show p l + x • velocity m p τ l = p l + x • u l + x • β l by simp [u, β, bend, smul_sub]]
    exact (hg l hl).2.1 x x (hx1.trans (le_abs_self x))
  · obtain ⟨rfl, -⟩ := h.injective l hl j hj 0 ⟨le_rfl, one_pos⟩ 0 ⟨le_rfl, one_pos⟩
      (by simpa [hpj] using hpl.symm)
    rw [show p i + x • velocity m p τ i =
      p l + (x - (τ (i + 1) - τ i)) • u l + (0 : ℝ) • β l by
        simp only [u, hvj, hpj]; rw [hτ.edge_eq hi]; module]
    exact (hg l hl).2.1 _ 0 (by rw [abs_of_nonpos (by linarith)]; linarith)

end Canon.Polygon

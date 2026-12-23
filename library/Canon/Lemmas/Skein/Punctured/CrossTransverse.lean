/-
Two lifted simple closed curves of the once-punctured torus which meet transversally, at one
point only, cross once.
-/
import Canon.Lemmas.Skein.Punctured.CrossPeriod

/-!
# The smooth criterion for curves of the once-punctured torus which cross once

Let `c`, `c'` be lifts of simple closed curves of the once-punctured torus.  If the lifts
coincide modulo the lattice at the integer translates of one pair of parameters only, and their
velocities there are linearly independent, the two curves cross once.  The covering is injective
on a small ball about the common point; in this ball the points over each curve form a short
arc of its lift, and the smooth criterion of the plane applies.

## Main results

* `Skein.Punctured.IsPLoop.eventually_exists_sub_mem_lattice_iff`: near a point of a lift, the
  points of the plane lying over the curve are those of a short arc of the lift.
* `Skein.Punctured.crossOnce_pSet_of_transverse`: the smooth criterion.
-/

open scoped Manifold ContDiff Pointwise Topology

noncomputable section

namespace Skein.Punctured

open Set

/-- **The points over a curve near one of its points.**  Near a point `c s₀` of the lift of a
simple closed curve, the points of the plane which differ from a point of the lift by a lattice
vector are the points of the arc of the lift with parameters in `(s₀ - ε, s₀ + ε)`. -/
theorem IsPLoop.eventually_exists_sub_mem_lattice_iff {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (hc : IsPLoop c w) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (c s₀), (∃ s, y - c s ∈ lattice) ↔ y ∈ (fun σ => c (s₀ + σ)) '' Ioo (-ε) ε := by
  -- a short arc about `s₀` stays near `c s₀`
  obtain ⟨ε₁, hε₁, hε₁ε, hε₁half, hcont⟩ : ∃ ε₁ > 0, ε₁ ≤ ε ∧ ε₁ ≤ 1 / 2 ∧
      ∀ s, |s - s₀| < ε₁ → dist (c s) (c s₀) < 1 / 2 := by
    obtain ⟨δ₀, hδ₀, hδ₀c⟩ := Metric.continuous_iff.1 hc.1.continuous s₀ (1 / 2) (by norm_num)
    refine ⟨min δ₀ (min ε (1 / 2)), lt_min hδ₀ (lt_min hε (by norm_num)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun s hs => ?_⟩
    exact hδ₀c s (by rw [Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _))
  -- the rest of one turn of the lift, with its translates, stays away from `c s₀`
  have hT : IsClosed (c '' (Icc (s₀ - 1 / 2) (s₀ + 1 / 2) \ Ioo (s₀ - ε₁) (s₀ + ε₁)) +
      (lattice : Set (ℝ × ℝ))) :=
    StraightMove.isClosed_lattice.add_left_of_isCompact
      ((isCompact_Icc.diff isOpen_Ioo).image hc.1.continuous)
  have hxT : c s₀ ∉ c '' (Icc (s₀ - 1 / 2) (s₀ + 1 / 2) \ Ioo (s₀ - ε₁) (s₀ + ε₁)) +
      (lattice : Set (ℝ × ℝ)) := by
    rintro ⟨_, ⟨t, ⟨htI, htn⟩, rfl⟩, v, hv, hsum⟩
    have hsum' : c t + v = c s₀ := hsum
    have h1 : c s₀ - c t ∈ lattice := by
      have h2 : c s₀ - c t = v := by
        rw [← hsum']
        abel
      rw [h2]
      exact hv
    obtain ⟨k, hk⟩ := hc.2.2.2.2 s₀ t h1
    have hk0 : k = 0 := by
      have h3 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [htI.1, htI.2]
      have h4 : |k| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 h4
    apply htn
    rw [hk, hk0, Int.cast_zero, add_zero]
    exact ⟨by linarith, by linarith⟩
  filter_upwards [hT.isOpen_compl.mem_nhds hxT, Metric.ball_mem_nhds (c s₀) one_half_pos]
    with y hyT hyB
  constructor
  · rintro ⟨s, hs⟩
    -- the parameter of the same point in the turn about `s₀`
    obtain ⟨n, hn⟩ : ∃ n : ℤ, s - n ∈ Icc (s₀ - 1 / 2) (s₀ + 1 / 2) := by
      refine ⟨⌊s - s₀ + 1 / 2⌋, ?_, ?_⟩
      · linarith [Int.floor_le (s - s₀ + 1 / 2)]
      · linarith [Int.lt_floor_add_one (s - s₀ + 1 / 2)]
    have hcs : c s = c (s - n) + (n : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
      rw [← hc.apply_add_intCast (s - n) n, sub_add_cancel]
    have hv : y - c (s - n) ∈ lattice := by
      have h2 : y - c (s - n) = (y - c s) + (n : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
        rw [hcs]
        abel
      rw [h2]
      exact add_mem hs (intCast_smul_mem_lattice n w)
    have hmem : s - n ∈ Ioo (s₀ - ε₁) (s₀ + ε₁) := by
      by_contra hcon
      exact hyT ⟨c (s - n), ⟨s - n, ⟨hn, hcon⟩, rfl⟩, y - c (s - n), hv, add_sub_cancel _ _⟩
    have habs : |s - n - s₀| < ε₁ := by
      rw [abs_lt]
      constructor <;> linarith [hmem.1, hmem.2]
    have hv0 : y - c (s - n) = 0 := by
      refine eq_of_mem_lattice_of_dist_lt_one hv (zero_mem _) ?_
      rw [dist_zero_right, ← dist_eq_norm]
      calc dist y (c (s - n)) ≤ dist y (c s₀) + dist (c (s - n)) (c s₀) :=
            dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.1 hyB) (hcont _ habs)
        _ = 1 := by norm_num
    refine ⟨s - n - s₀, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, ?_⟩
    change c (s₀ + (s - n - s₀)) = y
    rw [add_sub_cancel, ← sub_eq_zero, ← hv0, ← neg_sub, hv0, neg_zero]
  · rintro ⟨σ, -, rfl⟩
    exact ⟨s₀ + σ, by simp⟩

/-- The smooth criterion for two lifts which pass through the same point of the plane. -/
theorem crossOnce_pSet_of_transverse_of_eq {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ}
    (hc : IsPLoop c w) (hc' : IsPLoop c' w') {s₀ t₀ : ℝ} (h₀ : c s₀ = c' t₀)
    (hu : ∀ s t, c s - c' t ∈ lattice → (∃ j : ℤ, s = s₀ + j) ∧ ∃ k : ℤ, t = t₀ + k)
    (hd : (deriv c s₀).1 * (deriv c' t₀).2 - (deriv c s₀).2 * (deriv c' t₀).1 ≠ 0) :
    Surface.CrossOnce (pSet ![c]) (pSet ![c']) := by
  have hoff := hc.2.2.2.1
  have hoff' := hc'.2.2.2.1
  -- a ball about the common point on which the covering is injective
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 StraightMove.isClosed_lattice.isOpen_compl (c s₀) (hoff s₀)
  obtain ⟨r, hr, hr2, hball⟩ : ∃ r > 0, r ≤ 1 / 2 ∧
      Metric.ball (c s₀) r ⊆ (lattice : Set (ℝ × ℝ))ᶜ :=
    ⟨min r₀ (1 / 2), lt_min hr₀ (by norm_num), min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀⟩
  have hballinj : ∀ q ∈ Metric.ball (c s₀) r, ∀ q' ∈ Metric.ball (c s₀) r,
      proj q = proj q' → q = q' := fun q hq q' hq' h => by
    have h1 := (proj_eq_proj_iff (hball hq) (hball hq')).1 h
    have h2 : dist (q - q') 0 < 1 := by
      rw [dist_zero_right, ← dist_eq_norm]
      calc dist q q' ≤ dist q (c s₀) + dist q' (c s₀) := dist_triangle_right _ _ _
        _ < r + r := add_lt_add (Metric.mem_ball.1 hq) (Metric.mem_ball.1 hq')
        _ ≤ 1 := by linarith
    exact sub_eq_zero.1 (eq_of_mem_lattice_of_dist_lt_one h1 (zero_mem _) h2)
  -- the points of the ball over the two curves
  set a : Set (ℝ × ℝ) := {q | q ∈ Metric.ball (c s₀) r ∧ ∃ s, q - c s ∈ lattice} with ha_def
  set b : Set (ℝ × ℝ) := {q | q ∈ Metric.ball (c s₀) r ∧ ∃ t, q - c' t ∈ lattice} with hb_def
  have hxa : c s₀ ∈ a := ⟨Metric.mem_ball_self hr, s₀, by simp⟩
  have hxb : c s₀ ∈ b := ⟨Metric.mem_ball_self hr, t₀, by simp [h₀]⟩
  have hab : a ∩ b = {c s₀} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hxa, hxb⟩)
    rintro q ⟨⟨hq, s, hs⟩, -, t, ht⟩
    have h1 : c s - c' t ∈ lattice := by
      have h2 : c s - c' t = (q - c' t) - (q - c s) := by abel
      rw [h2]
      exact sub_mem ht hs
    obtain ⟨⟨j, rfl⟩, -⟩ := hu s t h1
    have h3 : q - c s₀ ∈ lattice := by
      have h4 : q - c s₀ = (q - c (s₀ + j)) + (j : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
        rw [hc.apply_add_intCast]
        abel
      rw [h4]
      exact add_mem hs (intCast_smul_mem_lattice j w)
    have h5 : dist (q - c s₀) 0 < 1 := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact lt_of_lt_of_le (Metric.mem_ball.1 hq) (by linarith)
    exact sub_eq_zero.1 (eq_of_mem_lattice_of_dist_lt_one h3 (zero_mem _) h5)
  -- the two arcs
  have hf : HasStrictDerivAt (fun σ => c (s₀ + σ)) (deriv c s₀) 0 := by
    have h1 : HasStrictDerivAt c (deriv c s₀) (s₀ + 0) := by
      rw [add_zero]
      exact (hc.1.contDiffAt.hasStrictDerivAt (by simp))
    have h2 : HasStrictDerivAt (fun σ : ℝ => s₀ + σ) 1 0 := (hasStrictDerivAt_id 0).const_add s₀
    have h3 := h1.scomp 0 h2
    rw [one_smul] at h3
    exact h3
  have hg : HasStrictDerivAt (fun σ => c' (t₀ + σ)) (deriv c' t₀) 0 := by
    have h1 : HasStrictDerivAt c' (deriv c' t₀) (t₀ + 0) := by
      rw [add_zero]
      exact (hc'.1.contDiffAt.hasStrictDerivAt (by simp))
    have h2 : HasStrictDerivAt (fun σ : ℝ => t₀ + σ) 1 0 := (hasStrictDerivAt_id 0).const_add t₀
    have h3 := h1.scomp 0 h2
    rw [one_smul] at h3
    exact h3
  have ha : ∀ ε > 0, ∀ᶠ y in 𝓝 (c s₀), y ∈ a ↔ y ∈ (fun σ => c (s₀ + σ)) '' Ioo (-ε) ε := by
    intro ε hε
    filter_upwards [hc.eventually_exists_sub_mem_lattice_iff s₀ hε, Metric.ball_mem_nhds _ hr]
      with y hy hyB
    exact ⟨fun h => hy.1 h.2, fun h => ⟨hyB, hy.2 h⟩⟩
  have hb : ∀ ε > 0, ∀ᶠ y in 𝓝 (c s₀), y ∈ b ↔ y ∈ (fun σ => c' (t₀ + σ)) '' Ioo (-ε) ε := by
    intro ε hε
    have h1 := hc'.eventually_exists_sub_mem_lattice_iff t₀ hε
    rw [← h₀] at h1
    filter_upwards [h1, Metric.ball_mem_nhds _ hr] with y hy hyB
    exact ⟨fun h => hy.1 h.2, fun h => ⟨hyB, hy.2 h⟩⟩
  have hcross : Surface.CrossOnce a b :=
    Surface.crossOnce_of_transverse hab hf hg (by simp) (by simp [h₀]) hd ha hb
  -- a chart of the crossing inside the ball, pushed down to the punctured torus
  obtain ⟨φ, hφ, hφab, hφa, hφb, hφU⟩ := hcross.exists_chart_subset
    (Metric.isOpen_ball (x := c s₀) (ε := r)) (fun q hq => hq.1.1)
  have hφball : ∀ p, φ p ∈ Metric.ball (c s₀) r := fun p => hφU (mem_range_self p)
  have hφ0 : φ (0, 0) = c s₀ := by
    have h1 : c s₀ ∈ ({φ (0, 0)} : Set (ℝ × ℝ)) := by
      rw [← hφab, hab]
      exact mem_singleton _
    exact (mem_singleton_iff.1 h1).symm
  have hΦ : Topology.IsOpenEmbedding fun p => proj (φ p) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_proj_compl.comp
        (hφ.continuous.subtype_mk fun p => hball (hφball p))
    · intro p p' h
      exact hφ.injective (hballinj _ (hφball p) _ (hφball p') h)
    · intro W hW
      have h1 : (fun p => proj (φ p)) '' W = proj '' (φ '' W) := by
        rw [image_image]
      rw [h1]
      refine isOpen_image_proj (hφ.isOpenMap W hW) ?_
      rintro _ ⟨p, -, rfl⟩
      exact hball (hφball p)
  have hpre : ∀ (γ : ℝ → ℝ × ℝ), (∀ s, γ s ∉ lattice) → ∀ p : ℝ × ℝ,
      proj (φ p) ∈ pSet ![γ] ↔ ∃ s, φ p - γ s ∈ lattice := by
    intro γ hγ p
    rw [pSet_single]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s, (proj_eq_proj_iff (hball (hφball p)) (hγ s)).1 hs.symm⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, ((proj_eq_proj_iff (hball (hφball p)) (hγ s)).2 hs).symm⟩
  refine ⟨fun p => proj (φ p), hΦ, ?_, ?_, ?_⟩
  · change pSet ![c] ∩ pSet ![c'] = {proj (φ (0, 0))}
    rw [hφ0]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨?_, ?_⟩)
    · rintro y ⟨hy, hy'⟩
      rw [pSet_single] at hy hy'
      obtain ⟨s, rfl⟩ := hy
      obtain ⟨t, ht⟩ := hy'
      have h1 : c s - c' t ∈ lattice := (proj_eq_proj_iff (hoff s) (hoff' t)).1 ht.symm
      obtain ⟨⟨j, rfl⟩, -⟩ := hu s t h1
      rw [mem_singleton_iff]
      refine (proj_eq_proj_iff (hoff _) (hoff s₀)).2 ?_
      rw [hc.apply_add_intCast, add_sub_cancel_left]
      exact intCast_smul_mem_lattice j w
    · rw [pSet_single]
      exact ⟨s₀, rfl⟩
    · rw [pSet_single, h₀]
      exact ⟨t₀, rfl⟩
  · ext p
    rw [mem_preimage, hpre c hoff p, ← hφa]
    exact ⟨fun h => ⟨hφball p, h⟩, fun h => h.2⟩
  · ext p
    rw [mem_preimage, hpre c' hoff' p, ← hφb]
    exact ⟨fun h => ⟨hφball p, h⟩, fun h => h.2⟩

/-- **The smooth criterion for curves of the punctured torus which cross once.**  Let `c`, `c'`
be lifts of simple closed curves of the once-punctured torus.  If `c s₀` and `c' t₀` differ by a
lattice vector, if points of the two lifts differ by a lattice vector only at the integer
translates of these parameters, and if the velocities of the lifts at `s₀` and `t₀` are linearly
independent, then the two curves cross once. -/
theorem crossOnce_pSet_of_transverse {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ} (hc : IsPLoop c w)
    (hc' : IsPLoop c' w') {s₀ t₀ : ℝ} (h₀ : c s₀ - c' t₀ ∈ lattice)
    (hu : ∀ s t, c s - c' t ∈ lattice → (∃ j : ℤ, s = s₀ + j) ∧ ∃ k : ℤ, t = t₀ + k)
    (hd : (deriv c s₀).1 * (deriv c' t₀).2 - (deriv c s₀).2 * (deriv c' t₀).1 ≠ 0) :
    Surface.CrossOnce (pSet ![c]) (pSet ![c']) := by
  rw [← pSet_add_lattice hc'.2.2.2.1 h₀]
  refine crossOnce_pSet_of_transverse_of_eq hc (hc'.add_lattice h₀) (s₀ := s₀) (t₀ := t₀)
    (by abel) (fun s t h => hu s t ?_) ?_
  · have h1 : c s - c' t = (c s - (c' t + (c s₀ - c' t₀))) + (c s₀ - c' t₀) := by abel
    rw [h1]
    exact add_mem h h₀
  · rw [deriv_add_const]
    exact hd

end Skein.Punctured

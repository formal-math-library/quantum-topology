/-
The vertices of the straight rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Fold
import Canon.Lemmas.Published5.StraightRectangle.Map

/-!
# The straight rectangle

## Main results

* `Published5.StraightRectangle.exists_map`: the conformal map of the strip with two marked points
  onto a straight rectangle with one vertex at the origin.
-/

open scoped ContDiff Real Topology
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

variable {h : ℝ}

/-- A function with a positive derivative has different limits. -/
theorem lt_of_deriv_pos {J : Set ℝ} (hJ : J.OrdConnected) {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ J, HasDerivAt g (g' t) t) (hpos : ∀ t ∈ J, 0 < g' t) {x y t₁ t₂ : ℝ} (h1 : t₁ ∈ J)
    (h2 : t₂ ∈ J) (h12 : t₁ < t₂) (hx : ∀ ε > 0, ∃ t ∈ J, t ≤ t₁ ∧ |g t - x| ≤ ε)
    (hy : ∀ ε > 0, ∃ t ∈ J, t₂ ≤ t ∧ |g t - y| ≤ ε) : x < y := by
  have hm : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → g a ≤ g b := fun a ha b hb hab => by
    have hsub := hJ.out ha hb
    exact (monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht => (hg t (hsub (interior_subset ht))).deriv ▸
        (hpos t (hsub (interior_subset ht))).le)
        (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hlt : g t₁ < g t₂ := by
    have hsub := hJ.out h1 h2
    exact strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂)
      (fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (hsub (interior_subset ht))).deriv ▸ hpos t (hsub (interior_subset ht)))
        (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h12
  have hx' : x ≤ g t₁ := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨t, ht, htt, he⟩ := hx ε hε
    linarith [hm t ht t₁ h1 htt, (abs_le.1 he).1]
  have hy' : g t₂ ≤ y := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨t, ht, htt, he⟩ := hy ε hε
    linarith [hm t₂ h2 t ht htt, (abs_le.1 he).2]
  linarith

/-- A function with a constant limit tends to it along each line of the strip. -/
theorem tendsto_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E} {x : E}
    {σ : ℤˣ} (hf : EndLimit f (fun _ => x) σ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℝ => f (s, ((σ : ℤ) : ℝ) * t)) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := hf.exists_norm_sub_le (half_pos hε)
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [dist_eq_norm]
  refine (hT (s, _) ⟨hs, mem_univ _⟩ ?_).trans_lt (half_lt_self hε)
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using ht

/-- A quantity that is constant along an edge has this value at the vertex. -/
theorem eq_of_edge {f : ℝ × ℝ → ℂ} {x : ℂ} {σ : ℤˣ} (hf : EndLimit f (fun _ => x) σ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (L : ℂ →L[ℝ] ℝ) {c : ℝ} {T₀ : ℝ}
    (h : ∀ t, T₀ < t → L (f (s, ((σ : ℤ) : ℝ) * t)) = c) : L x = c :=
  tendsto_nhds_unique ((L.continuous.tendsto x).comp (tendsto_line hf hs))
    (tendsto_const_nhds.congr' ((eventually_gt_atTop T₀).mono fun t ht => (h t ht).symm))

/-- The edges of the strip near a marked point in its coordinates: one is above it and one below. -/
theorem exists_corner_edge (k : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t, T < t →
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ r' : ℝ, 0 < r' ∧ r' < ε ∧
      cornerPoint (0, -t) + (0, k) = (0, k + r) ∧ cornerPoint (1, -t) + (0, k) = (0, k - r') := by
  obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt hε
  refine ⟨max R 0, fun t ht => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := cornerPoint_edge (neg_lt_zero.2 ((le_max_right R 0).trans_lt ht))
  have hn : ∀ s, ‖cornerPoint (s, -t)‖ < ε := fun s =>
    hR _ (neg_le_neg ((le_max_left R 0).trans_lt ht).le)
  have h5 := (norm_snd_le _).trans_lt (hn 0)
  have h6 := (norm_snd_le _).trans_lt (hn 1)
  rw [Real.norm_eq_abs, abs_of_pos h2] at h5
  rw [Real.norm_eq_abs, abs_of_neg h4] at h6
  exact ⟨_, h2, h5, _, neg_pos.2 h4, h6, Prod.ext (by rw [Prod.fst_add, h1, zero_add])
    (by rw [Prod.snd_add, add_comm]), Prod.ext (by rw [Prod.fst_add, h3, zero_add])
    (by rw [Prod.snd_add, sub_neg_eq_add, add_comm])⟩

/-- A function with a limit in the coordinates at a marked point has it there. -/
theorem tendsto_corner {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} {y : E} {k : ℝ}
    (hf : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ strip, T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      ‖f (cornerPoint q + (0, k)) - y‖ ≤ ε)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ strip \ {(0, k)}) : Tendsto f (𝓝[S] (0, k)) (𝓝 y) := by
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := hf _ (half_pos hε)
  obtain ⟨δ, hδ, hδ', hc⟩ := exists_cornerCoordinate_lt T
  refine ⟨δ, hδ, fun p hp hd => ?_⟩
  have hn : ‖p - (0, k)‖ < δ := by rwa [dist_eq_norm] at hd
  have hm : p - (0, k) ∈ FarFloer.ContactIndependence.triangleStrip :=
    ⟨⟨by simpa using (hS hp).1.1, mem_univ _⟩, fun e => (hS hp).2 (sub_eq_zero.1 e)⟩
  have hs : (p - (0, k)).1 < 1 / 2 :=
    (le_abs_self _).trans_lt ((norm_fst_le (p - (0, k))).trans_lt (hn.trans hδ'))
  have h1 := hT _ (cornerCoordinate_mem hm hs).1 (by simpa using (neg_lt_neg (hc _ hm hn)).le)
  rw [cornerPoint_cornerCoordinate hm hs, sub_add_cancel] at h1
  rw [dist_eq_norm]
  exact h1.trans_lt (half_lt_self hε)

/-- **The conformal map onto a straight rectangle** with a vertex at the origin. -/
theorem exists_map (hh : 0 < h) : ∃ (m : ℝ × ℝ → ℂ) (A B : ℝ), 0 < A ∧ 0 < B ∧
    (∀ p ∈ strip \ {(0, 0), (0, h)},
      HasFDerivWithinAt m (dz (-I * (slowness h (pt p))⁻¹)) strip p) ∧
    (∀ t : ℝ, (m (1, t)).im = 0 ∧ (t < 0 → (m (0, t)).re = 0) ∧
      (0 < t → t < h → (m (0, t)).im = A) ∧ (h < t → (m (0, t)).re = B)) ∧
    EndLimit m (fun _ => 0) (-1) ∧
    EndLimit (fun q => m (cornerPoint q + (0, 0))) (fun _ => A * I) (-1) ∧
    EndLimit (fun q => m (cornerPoint q + (0, h))) (fun _ => B + A * I) (-1) ∧
    EndLimit m (fun _ => B) 1 := by
  obtain ⟨m, a, b, a', b', hm, he⟩ := exists_map_edges hh
  obtain ⟨h1, h2⟩ := exists_vertices hh hm
  obtain ⟨x, hx⟩ := h1 (-1)
  obtain ⟨w, hw⟩ := h1 1
  obtain ⟨y, hy⟩ := h2 0 (Or.inl rfl)
  obtain ⟨v, hv⟩ := h2 h (Or.inr rfl)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have em : ∀ t : ℝ, (((-1 : ℤˣ) : ℤ) : ℝ) * t = -t := fun t => by simp
  have ep : ∀ t : ℝ, (((1 : ℤˣ) : ℤ) : ℝ) * t = t := fun t => by simp
  obtain ⟨T, hT⟩ := exists_corner_edge 0 hh
  obtain ⟨T', hT'⟩ := exists_corner_edge h hh
  have x1 : x.re = b := eq_of_edge hx h0 reCLM (T₀ := 0) fun t ht => by
    rw [em]
    exact (he _).2.1 (neg_lt_zero.2 ht)
  have x2 : x.im = a := eq_of_edge hx h1' imCLM (T₀ := 0) fun t _ => (he _).1
  have w1 : w.re = b' := eq_of_edge hw h0 reCLM (T₀ := h) fun t ht => by
    rw [ep]
    exact (he _).2.2.2 ht
  have w2 : w.im = a := eq_of_edge hw h1' imCLM (T₀ := 0) fun t _ => (he _).1
  have y1 : y.re = b := eq_of_edge hy h1' reCLM (T₀ := T) fun t ht => by
    obtain ⟨-, -, -, r, hr, -, -, e⟩ := hT t ht
    rw [em, e]
    exact (he _).2.1 (by linarith)
  have y2 : y.im = a' := eq_of_edge hy h0 imCLM (T₀ := T) fun t ht => by
    obtain ⟨r, hr, hr', -, -, -, e, -⟩ := hT t ht
    rw [em, e]
    exact (he _).2.2.1 (by linarith) (by linarith)
  have v1 : v.re = b' := eq_of_edge hv h0 reCLM (T₀ := T') fun t ht => by
    obtain ⟨r, hr, hr', -, -, -, e, -⟩ := hT' t ht
    rw [em, e]
    exact (he _).2.2.2 (by linarith)
  have v2 : v.im = a' := eq_of_edge hv h1' imCLM (T₀ := T') fun t ht => by
    obtain ⟨-, -, -, r, hr, hr', -, e⟩ := hT' t ht
    rw [em, e]
    exact (he _).2.2.1 (by linarith) (by linarith)
  have near : ∀ {f : ℝ × ℝ → ℂ} {z : ℂ} {σ : ℤˣ}, EndLimit f (fun _ => z) σ → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ L : ℂ →L[ℝ] ℝ, ∀ ε > 0, ∀ T₀ : ℝ, ∃ t, T₀ < t ∧
        |L (f (s, ((σ : ℤ) : ℝ) * t)) - L z| ≤ ε := fun hf s hs L ε hε T₀ => by
    obtain ⟨t, ht, ht'⟩ := (((L.continuous.tendsto _).comp (tendsto_line hf hs)).eventually
      (Metric.closedBall_mem_nhds _ hε) |>.and (eventually_gt_atTop T₀)).exists
    exact ⟨t, ht', by simpa [Real.dist_eq] using ht⟩
  have hab : b < b' := by
    refine lt_of_deriv_pos ordConnected_univ (g := fun t => (m (1, t)).re)
      (g' := fun t => ((slowness h (pt (1, t)))⁻¹).re) (fun t _ => ?_) (fun t _ => ?_)
      (mem_univ 0) (mem_univ 1) one_pos (fun ε hε => ?_) fun ε hε => ?_
    · exact reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time hm (edge_mem t).1)
    · obtain ⟨r, hr, e⟩ := exists_slowness_right h t
      simp only [e, ← ofReal_inv, ofReal_re]
      exact inv_pos.2 hr
    · obtain ⟨t, ht, ht'⟩ := near hx 1 h1' reCLM ε hε 0
      rw [em] at ht'
      exact ⟨-t, mem_univ _, by linarith, x1 ▸ ht'⟩
    · obtain ⟨t, ht, ht'⟩ := near hw 1 h1' reCLM ε hε 1
      rw [ep] at ht'
      exact ⟨t, mem_univ _, ht.le, w1 ▸ ht'⟩
  have haa : a < a' := by
    refine lt_of_deriv_pos ordConnected_Iio (g := fun t => (m (0, t)).im)
      (g' := fun t => ((slowness h (pt (0, t)))⁻¹).im) (fun t (ht : t < 0) => ?_)
      (fun t ht => ?_) (show (-2 : ℝ) ∈ Iio 0 by norm_num) (show (-1 : ℝ) ∈ Iio 0 by norm_num)
      (by norm_num) (fun ε hε => ?_) fun ε hε => ?_
    · exact imCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_time hm ((edge_mem t).2 ht.ne (ht.trans hh).ne))
    · obtain ⟨r, hr, e⟩ := (exists_slowness_left hh t).2.2 ht
      simp [e, hr]
    · obtain ⟨t, ht, ht'⟩ := near hx 0 h0 imCLM ε hε 2
      rw [em] at ht'
      exact ⟨-t, show -t < 0 by linarith, by linarith, x2 ▸ ht'⟩
    · obtain ⟨T₁, hT₁⟩ := exists_corner_edge 0 one_pos
      obtain ⟨t, ht, ht'⟩ := near hy 1 h1' imCLM ε hε T₁
      obtain ⟨-, -, -, r, hr, hr', -, e⟩ := hT₁ t ht
      rw [em, e] at ht'
      exact ⟨0 - r, show 0 - r < 0 by linarith, by linarith, y2 ▸ ht'⟩
  have shift : ∀ {f : ℝ × ℝ → ℂ} {z z' : ℂ} {σ : ℤˣ}, EndLimit f (fun _ => z) σ →
      z - (b + a * I) = z' → EndLimit (fun p => f p - (b + a * I)) (fun _ => z') σ :=
    fun hf e => e ▸ hf.comp_contDiff (contDiff_id.sub contDiff_const)
  refine ⟨fun p => m p - (b + a * I), a' - a, b' - b, sub_pos.2 haa, sub_pos.2 hab, fun p hp =>
    (hm p hp).sub_const _, fun t => ?_, shift hx ?_, shift hy ?_, shift hv ?_, shift hw ?_⟩
  · simpa [sub_eq_zero, sub_left_inj] using he t
  all_goals apply Complex.ext <;> simp [x1, x2, y1, y2, v1, v2, w1, w2]

end Published5.StraightRectangle

end

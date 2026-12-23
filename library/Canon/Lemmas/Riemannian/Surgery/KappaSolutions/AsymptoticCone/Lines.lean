/-
Straight hinges at points far away and the lines they give in limits.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AsymptoticCone.Rays

/-!
# Lines at infinity

At a point far away from `o` in a non-negatively curved proper space the direction towards `o` is
nearly opposite to that of a ray from `o`.  So a limit of such spaces seen from points that are far
away compared with the scale of the limit contains a line.

* `LocalModels.IsNonnegCurved.exists_forall_straight_point`: nearly straight hinges at far points,
  reaching as far out as desired.
* `LocalModels.exists_line_of_straight`: nearly straight hinges with long sides give a line in a
  limit space.
* `LocalModels.IsNonnegCurved.exists_line_at_infinity`: a limit of rescalings of one space at
  points tending to infinity, far away at the scale of the limit, contains a line.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

/-- The hinge at a point near a ray, with ends the origin of the ray and a point further out on
it, is nearly straight. -/
theorem IsRayFrom.straight_hinge {X : Type*} [MetricSpace X] {o x : X} {σ : ℝ → X}
    (hσ : IsRayFrom o σ) {ε δ N : ℝ} (hε : 0 ≤ ε) (hεδ : 5 * ε ≤ δ) (hδ : δ ≤ 1) (hN : 2 ≤ N)
    (hx : dist x (σ (dist o x)) ≤ ε * dist o x) :
    (N - 1) * dist o x ≤ dist x (σ (N * dist o x)) ∧
      dist x o ^ 2 + dist x (σ (N * dist o x)) ^ 2 - dist o (σ (N * dist o x)) ^ 2 ≤
        (-2 + δ) * (dist x o * dist x (σ (N * dist o x))) := by
  rw [dist_comm x o]
  set L := dist o x
  have hL : 0 ≤ L := dist_nonneg
  have hNL : L ≤ N * L := le_mul_of_one_le_left hL (by linarith)
  rw [hσ.dist_origin (hL.trans hNL)]
  set B := dist x (σ (N * L))
  have hlow : (N - 1) * L ≤ B := by
    have := dist_triangle o x (σ (N * L))
    rw [hσ.dist_origin (hL.trans hNL)] at this
    linarith
  refine ⟨hlow, ?_⟩
  have hup : B ≤ (N - 1) * L + ε * L := by
    have h := dist_triangle x (σ L) (σ (N * L))
    rw [hσ.2 _ hL _ (hL.trans hNL), abs_sub_comm, abs_of_nonneg (by linarith)] at h
    linarith
  have hN1 : 0 ≤ N - 2 := by linarith
  have hLL : 0 ≤ L * L := mul_self_nonneg L
  have hB : B ≤ (1 + ε) * ((N - 1) * L) := by
    linarith [mul_nonneg (mul_nonneg hε hL) hN1]
  have h1 : L ^ 2 + B ^ 2 - (N * L) ^ 2 ≤ (N - 1) * (L * L) * (-2 + 3 * ε) := by
    have := pow_le_pow_left₀ dist_nonneg hup 2
    have := mul_nonneg (mul_nonneg hε hLL) hN1
    have := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) (mul_nonneg hε hLL)
    linarith
  have h2 := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hB hL)
    (show -2 + δ ≤ 0 by linarith)
  have h3 := mul_nonneg (mul_nonneg (show 0 ≤ δ - 5 * ε by linarith) hLL)
    (show 0 ≤ N - 1 by linarith)
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ δ by linarith) hε) hLL)
    (show 0 ≤ N - 1 by linarith)
  linarith

/-- Far away from `o` there is, at every point and as far out as desired, a hinge with one end at
`o` whose comparison angle is nearly `π`. -/
theorem IsNonnegCurved.exists_forall_straight_point {X : Type*} [MetricSpace X] [ProperSpace X]
    (hX : IsNonnegCurved X) (o : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R₀, 0 < R₀ ∧ ∀ x, R₀ ≤ dist o x → ∀ N ≥ (2 : ℝ), ∃ z,
      dist o z = N * dist o x ∧ (N - 1) * dist o x ≤ dist x z ∧
        dist x o ^ 2 + dist x z ^ 2 - dist o z ^ 2 ≤ (-2 + δ) * (dist x o * dist x z) := by
  have he : 0 < min δ 1 / 5 := by positivity
  obtain ⟨R₀, hR₀, h⟩ := hX.exists_forall_ray_near o he
  refine ⟨R₀, hR₀, fun x hx N hN => ?_⟩
  obtain ⟨σ, hσ, hd⟩ := h x hx
  obtain ⟨h1, h2⟩ := hσ.straight_hinge he.le (by linarith) (min_le_right δ 1) hN hd
  exact ⟨σ (N * dist o x), hσ.dist_origin (mul_nonneg (by linarith) dist_nonneg), h1, h2.trans
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ 1]) (by positivity))⟩

/-- **Lines in limits.** If the points representing `q` in rescaled non-negatively curved spaces
are corners of hinges whose sides tend to infinity and whose comparison angles tend to `π`, then
the limit space has a line through `q`. -/
theorem exists_line_of_straight {Y ι : Type*} [MetricSpace Y] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] (hX : ∀ i, IsNonnegCurved (X i)) (U : Ultrafilter ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (ψ : ∀ i, Y → X i)
    (hψ : ∀ y z, Tendsto (fun i => c i * dist (ψ i y) (ψ i z)) (U : Filter ι) (𝓝 (dist y z)))
    (q : Y) (hcover : ∀ x : ∀ i, X i,
      (∃ R, ∀ᶠ i in (U : Filter ι), c i * dist (ψ i q) (x i) ≤ R) →
        ∃ y, Tendsto (fun i => c i * dist (ψ i y) (x i)) (U : Filter ι) (𝓝 0))
    {a b : ∀ i, X i}
    (ha : Tendsto (fun i => c i * dist (ψ i q) (a i)) (U : Filter ι) atTop)
    (hb : Tendsto (fun i => c i * dist (ψ i q) (b i)) (U : Filter ι) atTop)
    (hstr : ∀ δ > (0 : ℝ), ∀ᶠ i in (U : Filter ι),
      dist (ψ i q) (a i) ^ 2 + dist (ψ i q) (b i) ^ 2 - dist (a i) (b i) ^ 2 ≤
        (-2 + δ) * (dist (ψ i q) (a i) * dist (ψ i q) (b i))) :
    ∃ σ : ℝ → Y, Isometry σ ∧ σ 0 = q := by
  choose γ hγ using fun i => (hX i).exists_seg (ψ i q) (a i)
  choose η hη using fun i => (hX i).exists_seg (ψ i q) (b i)
  set A : ι → ℝ := fun i => c i * dist (ψ i q) (a i)
  set B : ι → ℝ := fun i => c i * dist (ψ i q) (b i)
  set w : ∀ i, ℝ → X i := fun i t => if 0 ≤ t then γ i (t / A i) else η i (-t / B i)
  have hA : ∀ t : ℝ, 0 ≤ t → ∀ᶠ i in (U : Filter ι),
      t / A i ∈ Icc (0 : ℝ) 1 ∧ t / A i * dist (ψ i q) (a i) = t / c i := fun t ht => by
    filter_upwards [ha.eventually_gt_atTop 0, ha.eventually_ge_atTop t] with i h0 hi
    refine ⟨⟨div_nonneg ht h0.le, (div_le_one h0).2 hi⟩, ?_⟩
    have := (pos_iff_pos_of_mul_pos h0).1 (hc i)
    simp only [A]
    field_simp
  have hB : ∀ t : ℝ, 0 ≤ t → ∀ᶠ i in (U : Filter ι),
      t / B i ∈ Icc (0 : ℝ) 1 ∧ t / B i * dist (ψ i q) (b i) = t / c i := fun t ht => by
    filter_upwards [hb.eventually_gt_atTop 0, hb.eventually_ge_atTop t] with i h0 hi
    refine ⟨⟨div_nonneg ht h0.le, (div_le_one h0).2 hi⟩, ?_⟩
    have := (pos_iff_pos_of_mul_pos h0).1 (hc i)
    simp only [B]
    field_simp
  -- the two halves of `w i` are segments and together they are nearly straight
  have hcross : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Tendsto
      (fun i => c i * dist (γ i (s / A i)) (η i (t / B i))) (U : Filter ι) (𝓝 (s + t)) := by
    intro s t hs ht
    have hsq : Tendsto (fun i => (c i * dist (γ i (s / A i)) (η i (t / B i))) ^ 2)
        (U : Filter ι) (𝓝 ((s + t) ^ 2)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hA s hs, hB t ht,
        hstr (ε / ((s + t) ^ 2 + 1)) (by positivity)] with i hi₁ hi₂ hi
      have hlow := (hX i).le_sq_dist_of_straight (hγ i) (hη i) hi₁.1 hi₂.1 (by positivity) hi
      have hup := dist_triangle_left (γ i (s / A i)) (η i (t / B i)) (ψ i q)
      rw [(hγ i).dist_left hi₁.1, (hη i).dist_left hi₂.1, hi₁.2, hi₂.2, ← add_div,
        le_div_iff₀ (hc i), mul_comm] at hup
      rw [hi₁.2, hi₂.2, ← add_div, div_pow, ← mul_div_assoc,
        div_le_iff₀ (pow_pos (hc i) 2), ← mul_pow, mul_comm (dist _ _)] at hlow
      have hup2 := pow_le_pow_left₀ (mul_nonneg (hc i).le dist_nonneg) hup 2
      have hsmall : ε / ((s + t) ^ 2 + 1) * (s + t) ^ 2 < 4 * ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith [mul_nonneg hε.le (sq_nonneg (s + t))]
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h := hsq.sqrt
    rw [Real.sqrt_sq (add_nonneg hs ht)] at h
    exact h.congr fun i => Real.sqrt_sq (mul_nonneg (hc i).le dist_nonneg)
  have hw : ∀ s t : ℝ, Tendsto (fun i => c i * dist (w i s) (w i t)) (U : Filter ι)
      (𝓝 |s - t|) := by
    intro s t
    simp only [w]
    split_ifs with hs ht ht
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hA s hs, hA t ht] with i hi hj
      rw [(hγ i).2.2 _ hi.1 _ hj.1, ← abs_of_nonneg (dist_nonneg (x := ψ i q) (y := a i)),
        ← abs_mul, sub_mul, hi.2, hj.2, ← sub_div, abs_div, abs_of_pos (hc i),
        mul_div_cancel₀ _ (hc i).ne']
    · rw [abs_of_nonneg (by linarith : 0 ≤ s - t), sub_eq_add_neg]
      exact hcross s (-t) hs (by linarith)
    · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ t - s), sub_eq_add_neg]
      exact (hcross t (-s) ht (by linarith)).congr fun i => by rw [dist_comm]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hB (-s) (by linarith), hB (-t) (by linarith)] with i hi hj
      rw [(hη i).2.2 _ hi.1 _ hj.1, ← abs_of_nonneg (dist_nonneg (x := ψ i q) (y := b i)),
        ← abs_mul, sub_mul, hi.2, hj.2, ← sub_div, abs_div, abs_of_pos (hc i),
        mul_div_cancel₀ _ (hc i).ne', neg_sub_neg, abs_sub_comm]
  have hw0 : ∀ i, w i 0 = ψ i q := fun i => by simp [w, (hγ i).1]
  choose σ hσ using fun t => hcover (fun i => w i t) ⟨|t| + 1, by
    have h := hw 0 t
    simp only [hw0, zero_sub, abs_neg] at h
    exact (h.eventually_lt_const (lt_add_one _)).mono fun i hi => hi.le⟩
  refine ⟨σ, Isometry.of_dist_eq fun s t => ?_, ?_⟩
  · rw [Real.dist_eq]
    refine tendsto_nhds_unique (hψ (σ s) (σ t)) ((hw s t).congr_dist
      (squeeze_zero (fun i => dist_nonneg) (fun i => ?_) (by simpa using (hσ s).add (hσ t))))
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (hc i), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hc i).le
    rw [← Real.dist_eq]
    exact (dist_dist_dist_le _ _ _ _).trans_eq (by rw [dist_comm (w i s), dist_comm (w i t)])
  · refine dist_eq_zero.1 (tendsto_nhds_unique (hψ (σ 0) q) ?_)
    simpa only [hw0] using hσ 0

/-- **Lines at infinity.** A limit of rescalings by `c i` of a non-negatively curved proper space
at points tending to infinity contains a line if the distances of these points from a fixed point,
multiplied by `c i`, tend to infinity as well. -/
theorem IsNonnegCurved.exists_line_at_infinity {X Y ι : Type*} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] (hX : IsNonnegCurved X) (o : X) (U : Ultrafilter ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (ψ : ι → Y → X)
    (hψ : ∀ y z, Tendsto (fun i => c i * dist (ψ i y) (ψ i z)) (U : Filter ι) (𝓝 (dist y z)))
    (q : Y) (hcover : ∀ x : ι → X,
      (∃ R, ∀ᶠ i in (U : Filter ι), c i * dist (ψ i q) (x i) ≤ R) →
        ∃ y, Tendsto (fun i => c i * dist (ψ i y) (x i)) (U : Filter ι) (𝓝 0))
    (hfar : Tendsto (fun i => dist o (ψ i q)) (U : Filter ι) atTop)
    (hscale : Tendsto (fun i => c i * dist o (ψ i q)) (U : Filter ι) atTop) :
    ∃ σ : ℝ → Y, Isometry σ ∧ σ 0 = q := by
  have hunb : ∀ D : ℝ, ∃ x, D < dist o x := fun D =>
    let ⟨i, hi⟩ := (hfar.eventually_gt_atTop D).exists
    ⟨_, hi⟩
  obtain ⟨σ₀, hσ₀⟩ := hX.exists_isRayFrom o hunb
  -- rays almost as near to the points as possible
  have hopt : ∀ x : X, ∃ σ, IsRayFrom o σ ∧
      ∀ τ, IsRayFrom o τ → dist x (σ (dist o x)) ≤ dist x (τ (dist o x)) + 1 := fun x => by
    set S := (fun σ : ℝ → X => dist x (σ (dist o x))) '' {σ | IsRayFrom o σ}
    have hS : BddBelow S := ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact dist_nonneg⟩
    obtain ⟨_, ⟨σ, hσ, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (s := S) ⟨_, σ₀, hσ₀, rfl⟩ (lt_add_one _)
    exact ⟨σ, hσ, fun τ hτ => hlt.le.trans
      (by linarith [csInf_le hS ⟨τ, hτ, rfl⟩])⟩
  choose ray hray hbest using fun i => hopt (ψ i q)
  refine exists_line_of_straight (fun _ => hX) U hc ψ hψ q hcover (a := fun _ => o)
    (b := fun i => ray i (2 * dist o (ψ i q))) (by simpa only [dist_comm (ψ _ q) o] using hscale)
    (tendsto_atTop_mono (fun i => ?_) hscale) fun δ hδ => ?_
  · refine mul_le_mul_of_nonneg_left ?_ (hc i).le
    have := dist_triangle o (ψ i q) (ray i (2 * dist o (ψ i q)))
    rw [(hray i).dist_origin (by positivity)] at this
    linarith
  · have he : 0 < min δ 1 / 10 := by positivity
    obtain ⟨R₀, -, h⟩ := hX.exists_forall_ray_near o he
    filter_upwards [hfar.eventually_ge_atTop R₀,
      hfar.eventually_ge_atTop (1 / (min δ 1 / 10))] with i hi hi'
    obtain ⟨τ, hτ, hd⟩ := h _ hi
    rw [div_le_iff₀' he] at hi'
    refine ((hray i).straight_hinge (ε := min δ 1 / 5) (δ := min δ 1) (by positivity)
      (by linarith) (min_le_right _ _) le_rfl ?_).2.trans
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ 1]) (by positivity))
    linarith [hbest i τ hτ]

end LocalModels

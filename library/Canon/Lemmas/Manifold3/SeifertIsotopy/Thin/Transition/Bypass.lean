/-
A curve along the separatrices of a saddle from one falling edge stretch to another.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Pairing
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnCurve

/-!
# A curve along the separatrices of a saddle

Two falling stretches of an edge are joined to opposite exits of a saddle box by arcs of the two
pushed levels.  Coordinates along these arcs and the chart of the saddle, all with the height as
one coordinate, carry a curve which leaves the edge above the critical value on the first stretch,
passes beside the saddle and comes back below it on the second, falling all the way.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_descent`: the profile of its height.
* `Manifold3.SeifertIsotopy.Thin.IsPushedSaddle.exists_bypassCurve`: the curve.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- **A fall between two falling ends.** -/
theorem exists_descent {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {u₁ p q u₂ : ℝ} (h₁ : u₁ < p)
    (hpq : p < q) (h₂ : q < u₂) (hdown : ∀ u ∈ Icc u₁ p, deriv f u < 0)
    (hdown' : ∀ u ∈ Icc q u₂, deriv f u < 0) (hp : 0 < f p) (hq : f q < 0) :
    ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ (∀ u, u ≤ u₁ ∨ u₂ ≤ u → T u = f u) ∧
      ∀ u ∈ Icc u₁ u₂, deriv T u < 0 := by
  set κ := min (f p) (-f q) / 2
  have hκ : 0 < κ := half_pos (lt_min hp (neg_pos.2 hq))
  set l := u₂ - u₁
  have hl : 0 < l := by linarith
  set P : ℝ → ℝ := fun u => κ - 2 * κ / l * (u - u₁)
  have hP : ∀ u ∈ Icc u₁ u₂, f q < P u ∧ P u < f p := fun u hu => by
    have h3 : 0 ≤ 2 * κ / l * (u - u₁) := mul_nonneg (by positivity) (by linarith [hu.1])
    have h4 : 2 * κ / l * (u - u₁) ≤ 2 * κ := by
      calc 2 * κ / l * (u - u₁) ≤ 2 * κ / l * l :=
            mul_le_mul_of_nonneg_left (by linarith [hu.2, show l = u₂ - u₁ from rfl])
              (by positivity)
        _ = 2 * κ := by field_simp
    have := min_le_left (f p) (-f q)
    have := min_le_right (f p) (-f q)
    constructor <;> linarith [show P u = κ - 2 * κ / l * (u - u₁) from rfl,
      show κ = min (f p) (-f q) / 2 from rfl]
  set χ₁ : ℝ → ℝ := fun u => Real.smoothTransition ((p - u) / (p - u₁))
  set χ₂ : ℝ → ℝ := fun u => Real.smoothTransition ((u - q) / (u₂ - q))
  set T : ℝ → ℝ := fun u => P u + (χ₁ u + χ₂ u) * (f u - P u)
  have hs₁ : ContDiff ℝ ∞ χ₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hs₂ : ContDiff ℝ ∞ χ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hPs : ContDiff ℝ ∞ P :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hz₁ : ∀ u, p ≤ u → χ₁ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hz₂ : ∀ u, u ≤ q → χ₂ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  refine ⟨T, hPs.add ((hs₁.add hs₂).mul (hf.sub hPs)), ?_, fun u hu => ?_⟩
  · rintro u (hu | hu)
    · simp [T, hz₂ u (by linarith), show χ₁ u = 1 from
        Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    · simp [T, hz₁ u (by linarith), show χ₂ u = 1 from
        Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  have hd₁ := (hs₁.differentiable (by simp) u).hasDerivAt
  have hd₂ := (hs₂.differentiable (by simp) u).hasDerivAt
  have hdP : HasDerivAt P (-(2 * κ / l)) u :=
    ((((hasDerivAt_id u).sub_const u₁).const_mul (2 * κ / l)).const_sub κ).congr_deriv (by simp)
  have hdf := (hf.differentiable (by simp) u).hasDerivAt
  rw [show deriv T u = _ from (hdP.add ((hd₁.add hd₂).mul (hdf.sub hdP))).deriv]
  simp only [Pi.add_apply, Pi.sub_apply]
  have hP' : 0 < 2 * κ / l := by positivity
  have hm₁ : deriv χ₁ u ≤ 0 := Antitone.deriv_nonpos fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hm₂ : 0 ≤ deriv χ₂ u := Monotone.deriv_nonneg fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hfanti : ∀ x y : ℝ, u₁ ≤ x → y ≤ p → x ≤ y → f y ≤ f x := fun x y hx hy hxy =>
    (strictAntiOn_of_deriv_neg (convex_Icc u₁ p) hf.continuous.continuousOn fun r hr =>
      hdown r (interior_subset hr)).antitoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  have hfanti' : ∀ x y : ℝ, q ≤ x → y ≤ u₂ → x ≤ y → f y ≤ f x := fun x y hx hy hxy =>
    (strictAntiOn_of_deriv_neg (convex_Icc q u₂) hf.continuous.continuousOn fun r hr =>
      hdown' r (interior_subset hr)).antitoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  rcases lt_trichotomy u p with h | h | h
  · have h3 : deriv χ₁ u * (f u - P u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm₁
      (by linarith [(hP u hu).2, hfanti u p hu.1 le_rfl h.le])
    have hd20 : deriv χ₂ u = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds (by linarith : u < q))
        fun r hr => hz₂ r hr.le : χ₂ =ᶠ[𝓝 u] fun _ => 0), deriv_const]
    rw [hd20, hz₂ u (by linarith), add_zero, add_zero]
    have h0 : 0 ≤ χ₁ u := Real.smoothTransition.nonneg _
    have h1 : χ₁ u ≤ 1 := Real.smoothTransition.le_one _
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · linarith [mul_neg_of_pos_of_neg h0 (hdown u ⟨hu.1, h.le⟩),
        mul_nonneg (sub_nonneg.2 h1) hP'.le]
  · subst h
    have hd20 : deriv χ₂ u = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hpq)
        fun r hr => hz₂ r hr.le : χ₂ =ᶠ[𝓝 u] fun _ => 0), deriv_const]
    rw [hd20, hz₂ u hpq.le, hz₁ u le_rfl]
    have h3 : deriv χ₁ u * (f u - P u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm₁
      (by linarith [(hP u hu).2])
    linarith
  · have hd10 : deriv χ₁ u = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h)
        fun r hr => hz₁ r hr.le : χ₁ =ᶠ[𝓝 u] fun _ => 0), deriv_const]
    rw [hd10, hz₁ u h.le, zero_add, zero_add]
    rcases le_or_gt q u with hqu | hqu
    · have h3 : deriv χ₂ u * (f u - P u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm₂
        (by linarith [(hP u hu).1, hfanti' q u le_rfl hu.2 hqu])
      have h0 : 0 ≤ χ₂ u := Real.smoothTransition.nonneg _
      have h1 : χ₂ u ≤ 1 := Real.smoothTransition.le_one _
      rcases h0.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · linarith [mul_neg_of_pos_of_neg h0 (hdown' u ⟨hqu, hu.2⟩),
          mul_nonneg (sub_nonneg.2 h1) hP'.le]
    · have hd20 : deriv χ₂ u = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hqu)
          fun r hr => hz₂ r hr.le : χ₂ =ᶠ[𝓝 u] fun _ => 0), deriv_const]
      rw [hd20, hz₂ u hqu.le]
      linarith

/-- Near a crossing the chart's end is the edge, with the edge height as coordinate. -/
theorem IsArcChart.eventually_start {G : ℝ × ℝ → ℝ} {C : ℝ × ℝ → ℝ × ℝ} {δ : ℝ}
    (hC : IsArcChart G 0 C δ) {c x : ℝ} (hx : C (-1, 0) = (c, x)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hG : ∀ θ, G (c, θ) = f θ) (hd : deriv f x < 0) :
    ∀ᶠ u in 𝓝 x, C (-1, f u) = (c, u) ∧ |f u| ≤ δ ∧ deriv f u < 0 := by
  have hfx : f x = 0 := by
    rw [← hG, ← hx, hC.height (-1) (by simp) 0 (by simpa using hC.pos.le)]
    simp
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (((hf.continuous_deriv (by simp)).continuousAt).eventually (gt_mem_nhds hd))
  have hanti : StrictAntiOn f (Ioo (x - η) (x + η)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) hf.continuous.continuousOn fun r hr => by
      rw [interior_Ioo] at hr
      exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hI : Ioo (x - η) (x + η) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont : Continuous fun u => (C (-1, f u)).2 :=
    (hC.smooth.continuous.comp (continuous_const.prodMk hf.continuous)).snd
  filter_upwards [hI, hcont.continuousAt.preimage_mem_nhds
    (show Ioo (x - η) (x + η) ∈ 𝓝 (C (-1, f x)).2 by simpa [hfx, hx] using hI),
    hf.continuous.abs.continuousAt.eventually
      (gt_mem_nhds (show |f x| < δ by simpa [hfx] using hC.pos))] with u hu hu' hu''
  have hfst : (C (-1, f u)).1 = c := by rw [hC.fst_end (-1) (f u) (Or.inl rfl), hx]
  have heq : f (C (-1, f u)).2 = f u := by
    rw [← hG, show (c, (C (-1, f u)).2) = C (-1, f u) from Prod.ext hfst.symm rfl,
      hC.height (-1) (by simp) (f u) hu''.le, zero_add]
  refine ⟨Prod.ext hfst (hanti.injOn hu' hu heq), hu''.le, hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hu.1, hu.2]

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ d ε : ℝ} {z₀ : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- The point at transverse coordinate `a` and height `τ` beside the branch of signs `i`, `j`. -/
def saddlePoint (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (i j : ℝ) (k : ℤ) (a τ : ℝ) :
    ℝ × ℝ :=
  e.symm (i * (τ / a + a) / 2, j * (τ / a - a) / 2) + (0, (k : ℝ))

variable {σ : ℝ} {i j : ℝ} {k : ℤ}

/-- The two sums of signed coordinates of a point near the `k`-th saddle. -/
def crossCoord (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (i j : ℝ) (k : ℤ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (i * (e (y + (0, -(k : ℝ)))).1 + j * (e (y + (0, -(k : ℝ)))).2,
    i * (e (y + (0, -(k : ℝ)))).1 - j * (e (y + (0, -(k : ℝ)))).2)

/-- The transverse sum is smooth where the chart is. -/
theorem contDiffAt_crossCoord {τ' : ℝ} (hB : IsMorseBox g t₀ t₁ z₀ e σ τ' d) {c : ℝ → ℝ × ℝ}
    (hc : ContDiff ℝ ∞ c) {u : ℝ} (hu : c u + (0, -(k : ℝ)) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun x => (crossCoord e i j k (c x)).2) u := by
  have h := ContDiffAt.comp (g := e) (f := fun x => c x + (0, -(k : ℝ))) u
    (hB.smooth.contDiffAt (e.open_source.mem_nhds hu)) (hc.add contDiff_const).contDiffAt
  exact (contDiffAt_const.mul (contDiff_fst.contDiffAt.comp u h)).sub
    (contDiffAt_const.mul (contDiff_snd.contDiffAt.comp u h))

/-- The point beside the branch moves smoothly. -/
theorem contDiffAt_saddlePoint {τ' : ℝ} (hB : IsMorseBox g t₀ t₁ z₀ e σ τ' d) {a T : ℝ → ℝ}
    {u : ℝ} (ha : ContDiffAt ℝ ∞ a u) (hT : ContDiff ℝ ∞ T) (hne : a u ≠ 0)
    (hu : (i * (T u / a u + a u) / 2, j * (T u / a u - a u) / 2) ∈ e.target) :
    ContDiffAt ℝ ∞ (fun x => saddlePoint e i j k (a x) (T x)) u := by
  have hdiv := hT.contDiffAt.div ha hne
  have hq : ContDiffAt ℝ ∞ (fun x =>
      (i * (T x / a x + a x) / 2, j * (T x / a x - a x) / 2)) u :=
    ((contDiffAt_const.mul (hdiv.add ha)).div_const 2).prodMk
      ((contDiffAt_const.mul (hdiv.sub ha)).div_const 2)
  exact (ContDiffAt.comp (g := e.symm) u
    (hB.smooth_symm.contDiffAt (e.open_target.mem_nhds hu)) hq).add contDiffAt_const

namespace IsPushedSaddle

variable (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε) (hi : |i| = 1) (hj : |j| = 1)
include hS

/-- The two sums multiply to the height over the critical value. -/
theorem height_eq_mul (hi : |i| = 1) (hj : |j| = 1) {y : ℝ × ℝ}
    (hy : y + (0, -(k : ℝ)) ∈ e.source) :
    g y = g z₀ + (crossCoord e i j k y).1 * (crossCoord e i j k y).2 := by
  have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
  have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
  have hper : Periodic g ((0, 1) : ℝ × ℝ) := hS.period
  have h1 : g (y + (0, -(k : ℝ))) = g y := by simpa using hper.zsmul (-k) y
  rw [← h1, hS.box.height _ hy]
  simp only [crossCoord]
  linear_combination -((e (y + (0, -(k : ℝ)))).1 ^ 2) * hi2 + (e (y + (0, -(k : ℝ)))).2 ^ 2 * hj2

include hi hj

/-- Beside the branch the point of given transverse coordinate and height lies in the box. -/
theorem saddlePoint_spec {a τ : ℝ} (ha : 0 < a) (had : a ≤ d) (hτ : |τ| ≤ 11 / 5 * d * a) :
    g (saddlePoint e i j k a τ) = g z₀ + τ ∧ |(saddlePoint e i j k a τ).1| < 1 ∧
      (i * (τ / a + a) / 2, j * (τ / a - a) / 2) ∈ e.target := by
  have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
  have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
  have hd := hS.box.pos
  have ht : (i * (τ / a + a) / 2, j * (τ / a - a) / 2) ∈ e.target := by
    refine hS.box.disc _ ?_
    have hb : |τ / a| ≤ 11 / 5 * d := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      exact hτ
    simp only [sqRadius, div_pow, mul_pow, hi2, hj2, one_mul]
    have := abs_le.1 hb
    nlinarith
  have hy : saddlePoint e i j k a τ + (0, -(k : ℝ)) =
      e.symm (i * (τ / a + a) / 2, j * (τ / a - a) / 2) := by
    simp [saddlePoint, add_assoc, Prod.mk_zero_zero]
  refine ⟨?_, by simpa [saddlePoint] using hS.box.inside _ (e.map_target ht), ht⟩
  rw [hS.height_eq_mul hi hj (by rw [hy]; exact e.map_target ht)]
  simp only [crossCoord, hy, e.right_inv ht]
  rw [show i * (i * (τ / a + a) / 2) + j * (j * (τ / a - a) / 2) = τ / a by
      linear_combination ((τ / a + a) / 2) * hi2 + ((τ / a - a) / 2) * hj2,
    show i * (i * (τ / a + a) / 2) - j * (j * (τ / a - a) / 2) = a by
      linear_combination ((τ / a + a) / 2) * hi2 - ((τ / a - a) / 2) * hj2,
    div_mul_cancel₀ τ ha.ne']

omit hS in
/-- A point near the saddle is the point of its transverse coordinate and height. -/
theorem saddlePoint_eq {y : ℝ × ℝ} (hy : y + (0, -(k : ℝ)) ∈ e.source) {τ : ℝ}
    (hne : (crossCoord e i j k y).2 ≠ 0)
    (hτ : (crossCoord e i j k y).1 * (crossCoord e i j k y).2 = τ) :
    saddlePoint e i j k (crossCoord e i j k y).2 τ = y := by
  have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
  have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
  rw [saddlePoint, ← hτ, mul_div_cancel_right₀ _ hne]
  rw [show (i * ((crossCoord e i j k y).1 + (crossCoord e i j k y).2) / 2,
      j * ((crossCoord e i j k y).1 - (crossCoord e i j k y).2) / 2) = e (y + (0, -(k : ℝ))) from
    Prod.ext (by simp only [crossCoord]; linear_combination (e (y + (0, -(k : ℝ)))).1 * hi2)
      (by simp only [crossCoord]; linear_combination (e (y + (0, -(k : ℝ)))).2 * hj2),
    e.left_inv hy]
  simp [add_assoc, Prod.mk_zero_zero]

omit hi hj

/-- Along an exit piece the chart of the arc has the height as coordinate. -/
theorem eventually_height {η δ : ℝ} {w : ℝ → ℝ × ℝ} {s : ℝ} {C : ℝ × ℝ → ℝ × ℝ}
    (hx : IsExit z₀ e d w s i j k) (hC : IsArcChart (boxPush g z₀ e d η (g z₀)) 0 C δ)
    (hC0 : ∀ y, C (y, 0) = w y) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ Icc (-1 : ℝ) s, g (C (y, τ)) = g z₀ + τ := by
  suffices h : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ Icc (-1 : ℝ) s,
      y ∈ Icc (-1 : ℝ) s → g (C (y, τ)) = g z₀ + τ from h.mono fun τ hτ y hy => hτ y hy hy
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
  have hout : w y ∉ boxDisc z₀ e (d ^ 2) := by
    rcases hy.2.eq_or_lt with rfl | hlt
    · refine hS.box.notMem_of_rim ?_
      rw [hx.eq]
      exact (hS.box.corner_spec hx.fst hx.snd k).2.2.2
    · exact notMem_inner (hx.before y ⟨hy.1, hlt⟩)
  have hsw : Continuous fun p : ℝ × ℝ => C (p.2, p.1) :=
    hC.smooth.continuous.comp continuous_swap
  have hyI : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, y), |p.1| ≤ δ :=
    (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds (show |((0 : ℝ), y).1| < δ by
      simpa using hC.pos))).mono fun p hp => hp.le
  filter_upwards [hsw.continuousAt.eventually
    (((hS.box.isClosed_boxDisc (by nlinarith [hS.box.pos] : d ^ 2 ≤ 4 * d ^ 2)).isOpen_compl)
      |>.mem_nhds (show C (((0 : ℝ), y).2, ((0 : ℝ), y).1) ∈ (boxDisc z₀ e (d ^ 2))ᶜ by
        simpa [hC0] using hout)), hyI, continuous_snd.continuousAt.eventually
      (Iio_mem_nhds (show ((0 : ℝ), y).2 < 1 by show y < 1; linarith [hy.2, hx.time.2]))]
    with p hp hp' hpy
  intro hmem
  have h := hC.height p.2 ⟨hmem.1, (show p.2 < 1 from hpy).le⟩ p.1 hp'
  rw [hS.box.push_eq hp] at h
  linarith

/-- Near an exit the chart of the arc is near the end of a branch, where the first sum is near
`2 * d` up to sign. -/
theorem eventually_coord (hi : |i| = 1) (hj : |j| = 1) {η δ κ : ℝ} (hκ : |κ| = 1)
    {w : ℝ → ℝ × ℝ} {s : ℝ} {C : ℝ × ℝ → ℝ × ℝ} (hx : IsExit z₀ e d w s (κ * i) (κ * j) k)
    (hC : IsArcChart (boxPush g z₀ e d η (g z₀)) 0 C δ) (hC0 : ∀ y, C (y, 0) = w y) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), (∀ y ∈ Icc (-1 : ℝ) s, g (C (y, τ)) = g z₀ + τ) ∧
      C (s, τ) + (0, -(k : ℝ)) ∈ e.source ∧
      8 / 5 * d ≤ κ * (crossCoord e i j k (C (s, τ))).1 ∧
      κ * (crossCoord e i j k (C (s, τ))).1 ≤ 11 / 5 * d ∧
      (crossCoord e i j k (C (s, τ))).1 * (crossCoord e i j k (C (s, τ))).2 = τ := by
  have hd := hS.box.pos
  obtain ⟨hsrc, hnear, hval, -⟩ := hS.box.corner_spec hx.fst hx.snd k
  rw [hnear] at hval
  have hpt : C (s, 0) + (0, -(k : ℝ)) = e.symm (κ * i * d, κ * j * d) := by
    rw [hC0, hx.eq]
    simp [boxCorner, add_assoc, Prod.mk_zero_zero]
  have hcont : ContinuousAt (fun τ => C (s, τ) + (0, -(k : ℝ))) 0 :=
    ((hC.smooth.continuous.comp (continuous_const.prodMk continuous_id)).add
      continuous_const).continuousAt
  have h := ContinuousAt.comp (x := (0 : ℝ)) (f := fun τ => C (s, τ) + (0, -(k : ℝ)))
    (e.continuousAt (by rw [hpt]; exact hsrc)) hcont
  have hcc : ContinuousAt (fun τ => κ * (crossCoord e i j k (C (s, τ))).1) 0 :=
    continuousAt_const.mul ((continuousAt_const.mul h.fst).add (continuousAt_const.mul h.snd))
  have hval0 : κ * (crossCoord e i j k (C (s, 0))).1 = 2 * d := by
    have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
    have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
    have hκ2 : κ ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hκ)
    simp only [crossCoord, hpt, hval]
    linear_combination d * (i ^ 2 + j ^ 2) * hκ2 + d * hi2 + d * hj2
  filter_upwards [hS.eventually_height hx hC hC0,
    hcont.eventually (e.open_source.mem_nhds
      (show C (s, 0) + (0, -(k : ℝ)) ∈ e.source by rw [hpt]; exact hsrc)),
    hcc.eventually (Ioo_mem_nhds
      (show 8 / 5 * d < κ * (crossCoord e i j k (C (s, 0))).1 by rw [hval0]; linarith)
      (show κ * (crossCoord e i j k (C (s, 0))).1 < 11 / 5 * d by rw [hval0]; linarith))]
    with τ h1 h2 h3
  refine ⟨h1, h2, h3.1.le, h3.2.le, ?_⟩
  have h4 := h1 s (right_mem_Icc.2 hx.time.1.le)
  rw [hS.height_eq_mul hi hj h2] at h4
  exact add_left_cancel h4

end IsPushedSaddle

/-- A profile of height falling from the first stretch of the edge to the second, small
throughout, with its zero. -/
theorem exists_fall {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {α β ρ b : ℝ} (hαβ : α < β) (hρ : 0 < ρ)
    (hb : 0 < b) (hfα : f α = 0) (hfβ : f β = 0) {P Q : ℝ → Prop}
    (hP : ∀ᶠ u in 𝓝 α, P u ∧ deriv f u < 0) (hQ : ∀ᶠ u in 𝓝 β, Q u ∧ deriv f u < 0) :
    ∃ (T : ℝ → ℝ) (u₁ m u₂ η : ℝ), ContDiff ℝ ∞ T ∧ |u₁ - α| < ρ ∧ |u₂ - β| < ρ ∧
      m ∈ Ioo u₁ u₂ ∧ 0 < η ∧ (∀ u ∈ Ioc (u₁ - η) u₁, P u ∧ T u = f u) ∧
      (∀ u ∈ Ico u₂ (u₂ + η), Q u ∧ T u = f u) ∧
      (∀ u ∈ Ioo (u₁ - η) (u₂ + η), |T u| < b ∧ deriv T u < 0) ∧
      (∀ u ∈ Ico u₁ m, 0 < T u) ∧ ∀ u ∈ Ioc m u₂, T u < 0 := by
  obtain ⟨εa, hεa, hA⟩ := Metric.eventually_nhds_iff.1
    (hP.and (hf.continuous.abs.continuousAt.eventually
      (gt_mem_nhds (show |f α| < b by rwa [hfα, abs_zero]))))
  obtain ⟨εb, hεb, hB⟩ := Metric.eventually_nhds_iff.1
    (hQ.and (hf.continuous.abs.continuousAt.eventually
      (gt_mem_nhds (show |f β| < b by rwa [hfβ, abs_zero]))))
  set σ := min (min εa εb) ρ / 4
  have hσ : 0 < σ := div_pos (lt_min (lt_min hεa hεb) hρ) (by norm_num)
  have h4 : 4 * σ = min (min εa εb) ρ := by simp only [σ]; ring
  have hσa : 4 * σ ≤ εa := h4.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσb : 4 * σ ≤ εb := h4.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hσρ : 4 * σ ≤ ρ := h4.trans_le (min_le_right _ _)
  have hA' : ∀ u ∈ Icc (α - 3 * σ) α, P u ∧ deriv f u < 0 ∧ |f u| < b := fun u hu => by
    obtain ⟨⟨h1, h3⟩, h5⟩ := hA (show dist u α < εa by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    exact ⟨h1, h3, h5⟩
  have hB' : ∀ u ∈ Icc β (β + 3 * σ), Q u ∧ deriv f u < 0 ∧ |f u| < b := fun u hu => by
    obtain ⟨⟨h1, h3⟩, h5⟩ := hB (show dist u β < εb by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    exact ⟨h1, h3, h5⟩
  have hantiA : StrictAntiOn f (Icc (α - 3 * σ) α) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hf.continuous.continuousOn fun x hx => (hA' x (interior_subset hx)).2.1
  have hantiB : StrictAntiOn f (Icc β (β + 3 * σ)) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hf.continuous.continuousOn fun x hx => (hB' x (interior_subset hx)).2.1
  have hfp : 0 < f (α - σ) := hfα ▸ hantiA ⟨by linarith, by linarith⟩
    ⟨by linarith, le_rfl⟩ (by linarith)
  have hfq : f (β + σ) < 0 := hfβ ▸ hantiB ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨T, hT, hout, hneg⟩ := exists_descent hf (u₁ := α - 2 * σ) (p := α - σ) (q := β + σ)
    (u₂ := β + 2 * σ) (by linarith) (by linarith) (by linarith)
    (fun u hu => (hA' u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.1)
    (fun u hu => (hB' u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.1) hfp hfq
  set u₁ := α - 2 * σ with hu₁
  set u₂ := β + 2 * σ with hu₂
  have h12 : u₁ < u₂ := by linarith
  have hanti : StrictAntiOn T (Icc u₁ u₂) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hT.continuous.continuousOn fun x hx => hneg x (interior_subset hx)
  have hT1 : T u₁ = f u₁ := hout u₁ (Or.inl le_rfl)
  have hT2 : T u₂ = f u₂ := hout u₂ (Or.inr le_rfl)
  have hf1 : 0 < f u₁ := hfα ▸ hantiA ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith)
  have hf2 : f u₂ < 0 := hfβ ▸ hantiB ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)
  obtain ⟨m, hm, hm0⟩ : (0 : ℝ) ∈ T '' Ioo u₁ u₂ :=
    intermediate_value_Ioo' h12.le hT.continuous.continuousOn ⟨hT2 ▸ hf2, hT1 ▸ hf1⟩
  refine ⟨T, u₁, m, u₂, σ, hT, ?_, ?_, hm, hσ,
    fun u hu => ⟨(hA' u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1, hout u (Or.inl hu.2)⟩,
    fun u hu => ⟨(hB' u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1, hout u (Or.inr hu.1)⟩,
    fun u hu => ?_,
    fun u hu => hm0 ▸ hanti ⟨hu.1, hu.2.le.trans hm.2.le⟩ ⟨hm.1.le, hm.2.le⟩ hu.2,
    fun u hu => hm0 ▸ hanti ⟨hm.1.le, hm.2.le⟩ ⟨hm.1.le.trans hu.1.le, hu.2⟩ hu.1⟩
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith
  rcases le_or_gt u u₁ with hl | hl
  · obtain ⟨-, h1, h2⟩ := hA' u ⟨by linarith [hu.1], by linarith⟩
    refine ⟨by rwa [hout u (Or.inl hl)], ?_⟩
    rcases hl.eq_or_lt with rfl | hl'
    · exact hneg _ (left_mem_Icc.2 h12.le)
    · rwa [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hl')
        fun x hx => hout x (Or.inl hx.le) : T =ᶠ[𝓝 u] f)]
  rcases le_or_gt u₂ u with hr | hr
  · obtain ⟨-, h1, h2⟩ := hB' u ⟨by linarith, by linarith [hu.2]⟩
    refine ⟨by rwa [hout u (Or.inr hr)], ?_⟩
    rcases hr.eq_or_lt with rfl | hr'
    · exact hneg _ (right_mem_Icc.2 h12.le)
    · rwa [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hr')
        fun x hx => hout x (Or.inr hx.le) : T =ᶠ[𝓝 u] f)]
  · have hu' : u ∈ Icc u₁ u₂ := ⟨hl.le, hr.le⟩
    have hb1 := (hA' u₁ ⟨by linarith, by linarith⟩).2.2
    have hb2 := (hB' u₂ ⟨by linarith, by linarith⟩).2.2
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, hneg u hu'⟩
    · linarith [hanti hu' (right_mem_Icc.2 h12.le) hr, (abs_lt.1 hb2).1]
    · linarith [hanti (left_mem_Icc.2 h12.le) hu' hl, (abs_lt.1 hb1).2]

/-- **A transverse coordinate beside the saddle** along a falling height, equal to given ones
before and after. -/
theorem exists_transverse {d : ℝ} (hd : 0 < d) {T a₁ a₂ b₁ b₂ : ℝ → ℝ} {u₁ m u₂ : ℝ}
    (hm : m ∈ Ioo u₁ u₂) (hT : ∀ u ∈ Icc u₁ u₂, |T u| ≤ d ^ 2)
    (hpos : ∀ u ∈ Ico u₁ m, 0 < T u) (hneg : ∀ u ∈ Ioc m u₂, T u < 0)
    (hb₁ : ∀ u ∈ Icc u₁ u₂, 8 / 5 * d ≤ b₁ u ∧ b₁ u ≤ 11 / 5 * d ∧ b₁ u * a₁ u = T u)
    (hb₂ : ∀ u ∈ Icc u₁ u₂, 8 / 5 * d ≤ -b₂ u ∧ -b₂ u ≤ 11 / 5 * d ∧ b₂ u * a₂ u = T u)
    (hs₁ : ∀ u ∈ Ioo u₁ u₂, ContDiffAt ℝ ∞ a₁ u) (hs₂ : ∀ u ∈ Ioo u₁ u₂, ContDiffAt ℝ ∞ a₂ u) :
    ∃ a : ℝ → ℝ, (∀ u ∈ Ioo u₁ u₂, ContDiffAt ℝ ∞ a u) ∧
      (∀ u ∈ Icc u₁ u₂, 0 < a u ∧ a u ≤ d ∧ |T u| ≤ 11 / 5 * d * a u) ∧
      (∀ u, u ≤ (u₁ + m) / 2 → a u = a₁ u) ∧ ∀ u, (m + u₂) / 2 ≤ u → a u = a₂ u := by
  set l₁ := (m - u₁) / 4
  set l₂ := (u₂ - m) / 4
  have hl₁ : 0 < l₁ := div_pos (sub_pos.2 hm.1) (by norm_num)
  have hl₂ : 0 < l₂ := div_pos (sub_pos.2 hm.2) (by norm_num)
  have hm1 : m = u₁ + 4 * l₁ := by simp only [l₁]; ring
  have hm2 : u₂ = m + 4 * l₂ := by simp only [l₂]; ring
  set χ₁ : ℝ → ℝ := fun u => Real.smoothTransition ((u₁ + 3 * l₁ - u) / l₁)
  set χ₂ : ℝ → ℝ := fun u => Real.smoothTransition ((u - (m + l₂)) / l₂)
  have hχ₁0 : ∀ u, u₁ + 3 * l₁ ≤ u → χ₁ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hl₁.le)
  have hχ₂0 : ∀ u, u ≤ m + l₂ → χ₂ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hl₂.le)
  refine ⟨fun u => χ₁ u * a₁ u + χ₂ u * a₂ u + (1 - χ₁ u - χ₂ u) * (d / 2),
    fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ χ₁ u := (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ χ₂ u := (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt
    exact ((h1.mul (hs₁ u hu)).add (h2.mul (hs₂ u hu))).add
      (((contDiffAt_const.sub h1).sub h2).mul contDiffAt_const)
  · have hbd := hT u hu
    have hconv : ∀ χ x : ℝ, χ ∈ Icc (0 : ℝ) 1 →
        (χ ≠ 0 → 0 < x ∧ x ≤ d ∧ |T u| ≤ 11 / 5 * d * x) →
        0 < χ * x + (1 - χ) * (d / 2) ∧ χ * x + (1 - χ) * (d / 2) ≤ d ∧
          |T u| ≤ 11 / 5 * d * (χ * x + (1 - χ) * (d / 2)) := by
      intro χ x hχ hx
      have h6 : |T u| ≤ 11 / 5 * d * (d / 2) := by nlinarith
      rcases eq_or_ne χ 0 with rfl | hne
      · refine ⟨by linarith, by linarith, ?_⟩
        simpa using h6
      obtain ⟨h1, h2, h3⟩ := hx hne
      have hχ0 : 0 < χ := hχ.1.lt_of_ne hne.symm
      have hχ1 : 0 ≤ 1 - χ := sub_nonneg.2 hχ.2
      exact ⟨add_pos_of_pos_of_nonneg (mul_pos hχ0 h1) (mul_nonneg hχ1 (by linarith)),
        by nlinarith, by nlinarith⟩
    rcases le_or_gt u m with hum | hum
    · have h0 : χ₂ u = 0 := hχ₂0 u (by linarith)
      have := hconv (χ₁ u) (a₁ u)
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ fun hne => by
        have hu3 : u < u₁ + 3 * l₁ := not_le.1 fun h => hne (hχ₁0 u h)
        obtain ⟨hb1, hb2, hb3⟩ := hb₁ u hu
        have hTu := hpos u ⟨hu.1, by linarith⟩
        have ha : 0 < a₁ u := by nlinarith
        rw [abs_of_pos hTu] at hbd ⊢
        exact ⟨ha, by nlinarith, by nlinarith⟩
      simpa [h0] using this
    · have h0 : χ₁ u = 0 := hχ₁0 u (by linarith)
      have := hconv (χ₂ u) (a₂ u)
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ fun _ => by
        obtain ⟨hb1, hb2, hb3⟩ := hb₂ u hu
        have hTu := hneg u ⟨hum, hu.2⟩
        have ha : 0 < a₂ u := by nlinarith
        rw [abs_of_neg hTu] at hbd ⊢
        exact ⟨ha, by nlinarith, by nlinarith⟩
      simpa [h0] using this
  · simp [show χ₁ u = 1 from Real.smoothTransition.one_of_one_le
      ((one_le_div hl₁).2 (by linarith)), hχ₂0 u (by linarith)]
  · simp [show χ₂ u = 1 from Real.smoothTransition.one_of_one_le
      ((one_le_div hl₂).2 (by linarith)), hχ₁0 u (by linarith)]

/-- **A curve along the separatrices** which bypasses the edge between two falling crossings
joined to opposite exits, falling all the way. -/
theorem IsPushedSaddle.exists_bypassCurve (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε)
    (hg : ContDiff ℝ ∞ g) {w₁ w₂ : ℝ → ℝ × ℝ}
    (h₁ : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w₁)
    (h₂ : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 w₂) {s r i j : ℝ} {k : ℤ}
    (hx₁ : IsExit z₀ e d w₁ s i j k) (hx₂ : IsExit z₀ e d w₂ r (-i) (-j) k) {c α β : ℝ}
    (hαe : w₁ (-1) = (c, α)) (hβe : w₂ (-1) = (c, β)) (hαβ : α < β)
    (hdα : deriv (fun θ => g (c, θ)) α < 0) (hdβ : deriv (fun θ => g (c, θ)) β < 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (γ : ℝ → ℝ × ℝ) (u₁ u₂ η : ℝ), |u₁ - α| < ρ ∧ |u₂ - β| < ρ ∧ u₁ < u₂ ∧ 0 < η ∧
      ContDiff ℝ ∞ γ ∧ (∀ u ∈ Ioo (u₁ - η) (u₂ + η), u ∉ Ioo u₁ u₂ → γ u = (c, u)) ∧
      (∀ u ∈ Ioo u₁ u₂, |(γ u).1| < 1) ∧ (∀ u ∈ Ioo (u₁ - η) (u₂ + η), deriv γ u ≠ 0) ∧
      (∀ u ∈ Ioo u₁ u₂, ∀ r ∈ Ioo u₁ u₂, ∀ k : ℤ, γ u = γ r + (0, (k : ℝ)) → u = r) ∧
      (∀ u ∈ Icc u₁ u₂, |g (γ u) - g z₀| < ρ) ∧
      ∀ u ∈ Icc u₁ u₂, deriv (fun x => g (γ x)) u < 0 := by
  have hd0 := hS.box.pos
  have hi := hx₁.fst
  have hj := hx₁.snd
  obtain ⟨C₁, δ₁, hC₁, hC₁0⟩ := exists_isArcChart hS.regular h₁
  obtain ⟨C₂, δ₂, hC₂, hC₂0⟩ := exists_isArcChart hS.regular_neg h₂
  have hc : |c| = 1 := by simpa [hαe] using h₁.start
  set f : ℝ → ℝ := fun θ => g (c, θ) - g z₀
  have hfs : ContDiff ℝ ∞ f := (hg.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
  have hfd : ∀ u, deriv f u = deriv (fun θ => g (c, θ)) u := fun u => deriv_sub_const _
  have hGedge : ∀ η θ, boxPush g z₀ e d η (g z₀) (c, θ) = f θ := fun η θ => by
    simp [boxPush, f, hS.box.boxBump_edge (z := (c, θ)) hc]
  have hcoord₁ := hS.eventually_coord hi hj (κ := 1) abs_one
    (by simpa only [one_mul] using hx₁ : IsExit z₀ e d w₁ s (1 * i) (1 * j) k) hC₁ hC₁0
  have hcoord₂ := hS.eventually_coord hi hj (κ := -1) (by simp)
    (by simpa only [neg_one_mul] using hx₂ : IsExit z₀ e d w₂ r (-1 * i) (-1 * j) k) hC₂ hC₂0
  obtain ⟨ε₁, hε₁, hsmall⟩ := Metric.eventually_nhds_iff.1 (hcoord₁.and hcoord₂)
  obtain ⟨T, u₁, m, u₂, η, hT, hu₁, hu₂, hm, hη, hTA, hTB, hTb, hTpos, hTneg⟩ :=
    exists_fall hfs hαβ hρ (b := min (min ε₁ ρ) (d ^ 2)) (by positivity)
      (by rw [← hGedge ε, ← hαe]; exact h₁.level (-1) (by simp))
      (by rw [← hGedge (-ε), ← hβe]; exact h₂.level (-1) (by simp))
      ((hC₁.eventually_start (by rw [hC₁0]; exact hαe) hfs (fun θ => hGedge ε θ)
        (by rw [hfd]; exact hdα)).mono fun u hu => ⟨hu.1, hu.2.2⟩)
      ((hC₂.eventually_start (by rw [hC₂0]; exact hβe) hfs (fun θ => hGedge (-ε) θ)
        (by rw [hfd]; exact hdβ)).mono fun u hu => ⟨hu.1, hu.2.2⟩)
  have hsub : ∀ u ∈ Icc u₁ u₂, u ∈ Ioo (u₁ - η) (u₂ + η) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hbnd : ∀ u ∈ Ioo (u₁ - η) (u₂ + η), dist (T u) 0 < ε₁ ∧ |T u| < ρ ∧ |T u| ≤ d ^ 2 :=
    fun u hu => by
      have h := (hTb u hu).1
      simp only [lt_min_iff] at h
      exact ⟨by simpa [Real.dist_eq] using h.1.1, h.1.2, h.2.le⟩
  have hK : ∀ u ∈ Icc u₁ u₂, _ := fun u hu => hsmall (hbnd u (hsub u hu)).1
  obtain ⟨a, has, hab, haA, haB⟩ := exists_transverse hd0 hm
    (fun u hu => (hbnd u (hsub u hu)).2.2) hTpos hTneg
    (a₁ := fun u => (crossCoord e i j k (C₁ (s, T u))).2)
    (b₁ := fun u => (crossCoord e i j k (C₁ (s, T u))).1)
    (a₂ := fun u => (crossCoord e i j k (C₂ (r, T u))).2)
    (b₂ := fun u => (crossCoord e i j k (C₂ (r, T u))).1)
    (fun u hu => by
      obtain ⟨⟨-, -, h1, h2, h3⟩, -⟩ := hK u hu
      exact ⟨by simpa using h1, by simpa using h2, h3⟩)
    (fun u hu => by
      obtain ⟨-, ⟨-, -, h1, h2, h3⟩⟩ := hK u hu
      exact ⟨by simpa using h1, by simpa using h2, h3⟩)
    (fun u hu => contDiffAt_crossCoord hS.box (hC₁.smooth.comp
      (contDiff_const.prodMk hT)) (hK u (Ioo_subset_Icc_self hu)).1.2.1)
    (fun u hu => contDiffAt_crossCoord hS.box (hC₂.smooth.comp
      (contDiff_const.prodMk hT)) (hK u (Ioo_subset_Icc_self hu)).2.2.1)
  set p₁ := (u₁ + m) / 2
  set p₂ := (m + u₂) / 2
  have hp₁ : u₁ < p₁ ∧ p₁ < m := by constructor <;> simp only [p₁] <;> linarith [hm.1]
  have hp₂ : m < p₂ ∧ p₂ < u₂ := by constructor <;> simp only [p₂] <;> linarith [hm.2]
  set l₁ := (p₁ - u₁) / 2
  set l₂ := (u₂ - p₂) / 2
  have hl₁ : 0 < l₁ := div_pos (sub_pos.2 hp₁.1) two_pos
  have hl₂ : 0 < l₂ := div_pos (sub_pos.2 hp₂.2) two_pos
  set η₁ : ℝ → ℝ := fun u => -1 + (s + 1) * Real.smoothTransition ((u - u₁) / l₁)
  set η₂ : ℝ → ℝ := fun u => -1 + (r + 1) * Real.smoothTransition ((u₂ - u) / l₂)
  set A : ℝ → ℝ × ℝ := fun u => C₁ (η₁ u, T u)
  set B : ℝ → ℝ × ℝ := fun u => C₂ (η₂ u, T u)
  set X : ℝ → ℝ × ℝ := fun u => saddlePoint e i j k (a u) (T u)
  set γ : ℝ → ℝ × ℝ := fun u => if u < p₁ then A u else if u ≤ p₂ then X u else B u
  have hγA : ∀ u, u < p₁ → γ u = A u := fun u hu => if_pos hu
  have hγB : ∀ u, p₂ < u → γ u = B u := fun u hu => by
    simp only [γ, if_neg (show ¬u < p₁ by linarith [hp₁.2, hp₂.1]), if_neg hu.not_ge]
  have hγX : ∀ u ∈ Ioo (u₁ + l₁) (u₂ - l₂), γ u = X u := by
    intro u hu
    have hu' : u ∈ Icc u₁ u₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    by_cases h1 : u < p₁
    · obtain ⟨⟨-, hsrc, -, -, hprod⟩, -⟩ := hK u hu'
      have hne := (hab u hu').1.ne'
      rw [haA u h1.le] at hne
      rw [hγA u h1]
      simp only [A, X, haA u h1.le, η₁, Real.smoothTransition.one_of_one_le
        ((one_le_div hl₁).2 (show l₁ ≤ u - u₁ by linarith [hu.1])), mul_one,
        neg_add_cancel_comm_assoc]
      rw [saddlePoint_eq hi hj hsrc hne hprod]
    by_cases h2 : u ≤ p₂
    · simp only [γ, if_neg h1, if_pos h2]
    · obtain ⟨-, ⟨-, hsrc, -, -, hprod⟩⟩ := hK u hu'
      have hne := (hab u hu').1.ne'
      rw [haB u (not_le.1 h2).le] at hne
      rw [hγB u (not_le.1 h2)]
      simp only [B, X, haB u (not_le.1 h2).le, η₂, Real.smoothTransition.one_of_one_le
        ((one_le_div hl₂).2 (show l₂ ≤ u₂ - u by linarith [hu.2])), mul_one,
        neg_add_cancel_comm_assoc]
      rw [saddlePoint_eq hi hj hsrc hne hprod]
  have hp₁' : u₁ + l₁ < p₁ := by simp only [l₁]; linarith [hp₁.1]
  have hp₂' : p₂ < u₂ - l₂ := by simp only [l₂]; linarith [hp₂.2]
  have hγs : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun u => by
    rcases lt_or_ge u p₁ with h | h
    · exact (hC₁.smooth.comp ((contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const
          _)))).prodMk hT)).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h) hγA)
    rcases le_or_gt u p₂ with h' | h'
    · have hu : u ∈ Ioo u₁ u₂ := ⟨by linarith [hp₁.1], by linarith [hp₂.2]⟩
      exact (contDiffAt_saddlePoint hS.box (has u hu) hT (hab u (Ioo_subset_Icc_self hu)).1.ne'
        (hS.saddlePoint_spec (k := k) hi hj (hab u (Ioo_subset_Icc_self hu)).1
          (hab u (Ioo_subset_Icc_self hu)).2.1 (hab u (Ioo_subset_Icc_self hu)).2.2).2.2
        ).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hγX)
    · exact (hC₂.smooth.comp ((contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const
          _)))).prodMk hT)).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds h') hγB)
  have hη₁m : ∀ u, η₁ u ∈ Icc (-1 : ℝ) s := fun u => by
    have h0 := Real.smoothTransition.nonneg ((u - u₁) / l₁)
    have h1 := Real.smoothTransition.le_one ((u - u₁) / l₁)
    simp only [η₁, mem_Icc]
    constructor <;> nlinarith [hx₁.time.1]
  have hη₂m : ∀ u, η₂ u ∈ Icc (-1 : ℝ) r := fun u => by
    have h0 := Real.smoothTransition.nonneg ((u₂ - u) / l₂)
    have h1 := Real.smoothTransition.le_one ((u₂ - u) / l₂)
    simp only [η₂, mem_Icc]
    constructor <;> nlinarith [hx₂.time.1]
  have hgγ : ∀ u ∈ Ioo (u₁ - η) (u₂ + η), g (γ u) = g z₀ + T u := by
    intro u hu
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hsmall (hbnd u hu).1
    rcases lt_or_ge u p₁ with h | h
    · rw [hγA u h]
      exact h1 _ (hη₁m u)
    rcases le_or_gt u p₂ with h' | h'
    · rw [hγX u ⟨by linarith, by linarith⟩]
      obtain ⟨k1, k2, k3⟩ := hab u ⟨by linarith [hp₁.1], by linarith [hp₂.2]⟩
      exact (hS.saddlePoint_spec hi hj k1 k2 k3).1
    · rw [hγB u h']
      exact h2 _ (hη₂m u)
  have hgd : ∀ u ∈ Ioo (u₁ - η) (u₂ + η), deriv (fun x => g (γ x)) u = deriv T u := fun u hu => by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) hgγ :
      (fun x => g (γ x)) =ᶠ[𝓝 u] fun x => g z₀ + T x), deriv_const_add]
  refine ⟨γ, u₁, u₂, η, hu₁, hu₂, hm.1.trans hm.2, hη, hγs, fun u hu hu' => ?_, fun u hu => ?_,
    fun u hu hd' => ?_, fun u hu x hx n he => ?_, fun u hu => ?_,
    fun u hu => by rw [hgd u (hsub u hu)]; exact (hTb u (hsub u hu)).2⟩
  · rcases le_or_gt u u₁ with h | h
    · obtain ⟨hP, hTf⟩ := hTA u ⟨hu.1, h⟩
      rw [hγA u (by linarith [hp₁.1])]
      simpa only [A, η₁, hTf, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hl₁.le), mul_zero, add_zero] using hP
    · have h' : u₂ ≤ u := not_lt.1 fun h' => hu' ⟨h, h'⟩
      obtain ⟨hP, hTf⟩ := hTB u ⟨h', hu.2⟩
      rw [hγB u (by linarith [hp₂.2])]
      simpa only [B, η₂, hTf, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h') hl₂.le), mul_zero, add_zero] using hP
  · rcases lt_or_ge u p₁ with h | h
    · rw [hγA u h]
      refine hC₁.inside _ ⟨?_, (hη₁m u).2.trans_lt hx₁.time.2⟩ _
      have h0 := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hu.1) hl₁)
      have := mul_pos (neg_lt_iff_pos_add.1 hx₁.time.1) h0
      simp only [η₁]
      linarith
    rcases le_or_gt u p₂ with h' | h'
    · rw [hγX u ⟨by linarith, by linarith⟩]
      obtain ⟨k1, k2, k3⟩ := hab u (Ioo_subset_Icc_self hu)
      exact (hS.saddlePoint_spec hi hj k1 k2 k3).2.1
    · rw [hγB u h']
      refine hC₂.inside _ ⟨?_, (hη₂m u).2.trans_lt hx₂.time.2⟩ _
      have h0 := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hu.2) hl₂)
      have := mul_pos (neg_lt_iff_pos_add.1 hx₂.time.1) h0
      simp only [η₂]
      linarith
  · have h := (hg.differentiable (by simp) (γ u)).hasFDerivAt.comp_hasDerivAt u
      (hγs.differentiable (by simp) u).hasDerivAt
    rw [hd', map_zero] at h
    exact (hTb u hu).2.ne ((hgd u hu).symm.trans h.deriv)
  · have hper : Periodic g ((0, 1) : ℝ × ℝ) := hS.period
    have h1 : g (γ u) = g (γ x) := by
      rw [he]
      simpa using hper.zsmul n (γ x)
    rw [hgγ u (hsub u (Ioo_subset_Icc_self hu)), hgγ x (hsub x (Ioo_subset_Icc_self hx))] at h1
    refine (strictAntiOn_of_deriv_neg (convex_Icc u₁ u₂) hT.continuous.continuousOn fun y hy =>
      (hTb y (hsub y (interior_subset hy))).2).injOn (Ioo_subset_Icc_self hu)
        (Ioo_subset_Icc_self hx) (add_left_cancel h1)
  · rw [hgγ u (hsub u hu), add_sub_cancel_left]
    exact (hbnd u (hsub u hu)).2.1

end Manifold3.SeifertIsotopy.Thin

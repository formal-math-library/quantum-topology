/-
The 2-handle that is born together with a 1-handle.
-/
import Canon.Lemmas.Published5.Cerf.BirthCore
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The 2-handle after a birth

After the birth of a 1-handle and a 2-handle, the parallels of the new component of the attaching
link are closed curves on the cubics `x₁² = x₀³ - 3 α² x₀ + κ` in a chart.  They bound disjoint
discs above the level, which form a 2-handle.

## Main results

* `Published5.Cerf.bounds_of_cubic`: closed curves on the cubics.
* `Published5.Cerf.BirthCore.exists_handle`: the new solid torus is where a 2-handle above the level
  is attached.
-/

open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.Cerf

/-- At the points where the first coordinate of an immersed curve on the cubic
`b² = a³ - 3 α² a + κ` has the derivative zero, the second coordinate is zero. -/
theorem eq_zero_of_deriv_eq_zero {α κ : ℝ} {a b : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (hne : ∀ t, deriv a t ≠ 0 ∨ deriv b t ≠ 0)
    (h : ∀ t, b t ^ 2 = a t ^ 3 - 3 * α ^ 2 * a t + κ) {t : ℝ} (h0 : deriv a t = 0) : b t = 0 := by
  have h1 : deriv b t ≠ 0 := (hne t).resolve_left (not_not.2 h0)
  have h2 : HasDerivAt (fun t => b t ^ 2) (2 * b t * deriv b t) t := by
    have := (hb t).hasDerivAt.fun_pow 2
    simpa using this
  have h3 : HasDerivAt (fun t => b t ^ 2) (3 * a t ^ 2 * deriv a t - 3 * α ^ 2 * deriv a t) t := by
    rw [funext h]
    have := (((ha t).hasDerivAt.fun_pow 3).fun_sub
      ((ha t).hasDerivAt.const_mul (3 * α ^ 2))).add_const κ
    simpa using this
  have h4 := h2.unique h3
  rw [h0, mul_zero, mul_zero, sub_zero] at h4
  have := (mul_eq_zero.1 h4).resolve_right h1
  linarith

/-- An immersed curve on the cubic `b² = (a - α)² (a + 2 α)` does not turn in its double point. -/
theorem deriv_ne_zero_of_double {α : ℝ} {a b : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) {t : ℝ} (hne : deriv a t ≠ 0 ∨ deriv b t ≠ 0)
    (h : ∀ t, b t ^ 2 = (a t - α) ^ 2 * (a t + 2 * α)) (hat : a t = α) : deriv a t ≠ 0 := by
  intro h0
  have hbt : b t = 0 := by
    have := h t
    rw [hat] at this
    simpa using this
  have h1 := hasDerivAt_iff_tendsto_slope.1 (ha t).hasDerivAt
  have h2 := hasDerivAt_iff_tendsto_slope.1 (hb t).hasDerivAt
  have h3 : Tendsto a (𝓝[≠] t) (𝓝 α) :=
    hat ▸ ha.continuous.continuousAt.mono_left nhdsWithin_le_nhds
  have h4 := (h1.pow 2).mul (h3.add_const (2 * α))
  rw [h0] at h4
  have h5 : deriv b t ^ 2 = 0 ^ 2 * (α + 2 * α) := by
    refine tendsto_nhds_unique (h2.pow 2) (h4.congr fun s => ?_)
    rw [slope_def_field, slope_def_field, hat, hbt, div_pow, div_pow, sub_zero, h s]
    ring
  refine hne.elim (fun h => h h0) fun h => h ?_
  simpa using h5

/-- A closed immersed curve on the cubic `b² = a³ - 3 α² a + κ` stays left of the line `a = α`, and
it meets the axis left of the line `a = -α`. -/
theorem bounds_of_cubic {α κ : ℝ} (hα : 0 < α) {a b : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic a T)
    (hne : ∀ t, deriv a t ≠ 0 ∨ deriv b t ≠ 0)
    (h : ∀ t, b t ^ 2 = a t ^ 3 - 3 * α ^ 2 * a t + κ) :
    (∃ t, b t = 0 ∧ a t ≤ -α) ∧ ∀ t, a t < α := by
  have hc : IsCompact (range a) := by
    rw [← hper.image_Icc hT 0]
    exact isCompact_Icc.image ha.continuous
  obtain ⟨_, ⟨t₁, rfl⟩, h1⟩ := hc.exists_isLeast (range_nonempty a)
  obtain ⟨_, ⟨t₂, rfl⟩, h2⟩ := hc.exists_isGreatest (range_nonempty a)
  have e1 := eq_zero_of_deriv_eq_zero ha hb hne h (IsLocalMin.deriv_eq_zero
    (Filter.Eventually.of_forall fun t => h1 (mem_range_self t)))
  have e2 := eq_zero_of_deriv_eq_zero ha hb hne h (IsLocalMax.deriv_eq_zero
    (Filter.Eventually.of_forall fun t => h2 (mem_range_self t)))
  have g1 := h t₁
  have g2 := h t₂
  rw [e1, zero_pow two_ne_zero] at g1
  rw [e2, zero_pow two_ne_zero] at g2
  -- the first coordinate is not constant
  have hlt : a t₁ < a t₂ := by
    refine (h1 (mem_range_self t₂)).lt_of_ne fun heq => ?_
    have h3 : ∀ t, a t = a t₁ := fun t =>
      le_antisymm ((h2 (mem_range_self t)).trans_eq heq.symm) (h1 (mem_range_self t))
    have h4 : ∀ t, deriv a t = 0 := fun t => by rw [funext h3, deriv_const]
    have h5 : b = fun _ => 0 := funext fun t => eq_zero_of_deriv_eq_zero ha hb hne h (h4 t)
    refine (hne 0).elim (fun h => h (h4 0)) fun h => h ?_
    rw [h5, deriv_const]
  have hrange : ∀ y, a t₁ ≤ y → y ≤ a t₂ → 0 ≤ y ^ 3 - 3 * α ^ 2 * y + κ := fun y hy hy' => by
    obtain ⟨t, rfl⟩ := mem_range_of_exists_le_of_exists_ge ha.continuous ⟨t₁, hy⟩ ⟨t₂, hy'⟩
    rw [← h t]
    positivity
  -- the cubic is not negative to the right of its first zero
  have h3 : α ^ 2 ≤ a t₁ ^ 2 := by
    have h4 : ∀ y ∈ Ioc (a t₁) (a t₂), 3 * α ^ 2 ≤ y ^ 2 + y * a t₁ + a t₁ ^ 2 := fun y hy => by
      have h5 := hrange y hy.1.le hy.2
      have h6 := sub_pos.2 hy.1
      by_contra hn
      push Not at hn
      nlinarith [mul_pos h6 (sub_pos.2 hn)]
    have h5 : Tendsto (fun y => y ^ 2 + y * a t₁ + a t₁ ^ 2) (𝓝[>] (a t₁))
        (𝓝 (a t₁ ^ 2 + a t₁ * a t₁ + a t₁ ^ 2)) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    have h6 := ge_of_tendsto h5 (Filter.eventually_of_mem (Ioc_mem_nhdsGT hlt) h4)
    linarith
  have h4 : a t₁ ≤ -α := by
    by_contra hn
    push Not at hn
    have h5 : α ≤ a t₁ := by
      by_contra h6
      push Not at h6
      nlinarith
    have h6 := sub_pos.2 hlt
    have h7 : (a t₂ - a t₁) * (a t₂ ^ 2 + a t₂ * a t₁ + a t₁ ^ 2 - 3 * α ^ 2) = 0 := by
      linear_combination g1 - g2
    have h8 := (mul_eq_zero.1 h7).resolve_left h6.ne'
    nlinarith
  refine ⟨⟨t₁, e1, h4⟩, fun t => (h2 (mem_range_self t)).trans_lt ?_⟩
  by_contra hn
  push Not at hn
  have h5 := hrange α (by linarith) hn
  have h6 : (a t₂ - α) ^ 2 * (a t₂ + 2 * α) + (κ - 2 * α ^ 3) = 0 := by linear_combination -g2
  have h7 : 0 < a t₂ + 2 * α := by linarith
  have h8 : 0 ≤ (a t₂ - α) ^ 2 * (a t₂ + 2 * α) := by positivity
  have h9 : κ = 2 * α ^ 3 := by nlinarith
  rw [h9, sub_self, add_zero] at h6
  have h10 : a t₂ = α := by
    have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_right h7.ne')
    linarith
  refine deriv_ne_zero_of_double ha hb (hne t₂) (fun t => ?_) h10 (IsLocalMax.deriv_eq_zero
    (Filter.Eventually.of_forall fun t => h2 (mem_range_self t)))
  rw [h t, h9]
  ring

/-- On the segments from the point `(-α, 0)` to the points of the cubic left of the line `a = α` the
function is positive. -/
theorem pos_of_segment {α κ a b l : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (ha : a ≤ α)
    (h : b ^ 2 = a ^ 3 - 3 * α ^ 2 * a + κ) (hl0 : 0 ≤ l) (hl : l < 1) :
    (l * b) ^ 2 < (-α + l * (a + α)) ^ 3 - 3 * α ^ 2 * (-α + l * (a + α)) + κ := by
  set u := a + α with hu
  set K := 2 * α ^ 3 + κ with hK
  have hK0 : 0 < K := by positivity
  have h1 : b ^ 2 = K - 3 * α * u ^ 2 + u ^ 3 := by
    rw [h, hK, hu]
    ring
  have h2 : (-α + l * u) ^ 3 - 3 * α ^ 2 * (-α + l * u) + κ - (l * b) ^ 2 =
      (1 - l) * (K * (1 + l) - l ^ 2 * u ^ 3) := by
    rw [mul_pow, h1, hK]
    ring
  have h3 : l ^ 2 * u ^ 3 < K * (1 + l) := by
    rcases le_or_gt u 0 with h4 | h4
    · have h5 : u ^ 3 ≤ 0 := by nlinarith [sq_nonneg u]
      have h6 : l ^ 2 * u ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) h5
      have h7 : 0 < K * (1 + l) := by positivity
      linarith
    · have h5 : u ^ 3 ≤ 2 * K := by
        have h6 : 0 ≤ K - 3 * α * u ^ 2 + u ^ 3 := h1 ▸ sq_nonneg b
        have h7 : u * u ^ 2 ≤ 2 * α * u ^ 2 := by gcongr; linarith
        nlinarith
      have h6 : 0 < u ^ 3 := by positivity
      have h7 : 2 * l ^ 2 < 1 + l := by nlinarith
      nlinarith
  have h4 := mul_pos (sub_pos.2 hl) (sub_pos.2 h3)
  linarith

namespace BirthCore

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {L : AttachingLink M} {i : Fin L.numTubes}
  {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {r α δ : ℝ} {w z : ℂ}

/-- The centre of the disc over the parallel at the point `w`. -/
def centre (α δ : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[-α, 0, δ * w.re, δ * w.im]

/-- The points on the segments from the centres to the points of the parallels. -/
def segment (h : BirthCore L i c r (3 * α ^ 2) δ) (w : ℂ) (l t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  centre α δ w + l • (h.curve w t - centre α δ w)

/-- The bounds for the parallels. -/
theorem curve_bounds (h : BirthCore L i c r (3 * α ^ 2) δ) (hα : 0 < α) (hw : ‖w‖ ≤ 1) :
    (∃ t, h.curve w t 1 = 0 ∧ h.curve w t 0 ≤ -α) ∧ ∀ t, h.curve w t 0 < α :=
  bounds_of_cubic hα (fun t => (h.hasDerivAt_curve hw 0 t).differentiableAt)
    (fun t => (h.hasDerivAt_curve hw 1 t).differentiableAt) Real.two_pi_pos
    (fun t => congrArg (fun z => c z 0) (L.isTubeFamily.periodic i t w)) (h.deriv_ne_zero_or hw)
    fun t => (h.curve_mem hw t).2.2.2

/-- The centres lie in the ball. -/
theorem norm_centre_lt (h : BirthCore L i c r (3 * α ^ 2) δ) (hα : 0 < α) (hw : ‖w‖ ≤ 1) :
    ‖centre α δ w‖ < r := by
  obtain ⟨t, h1, h2⟩ := (h.curve_bounds hα hw).1
  obtain ⟨h3, h4, h5, -⟩ := h.curve_mem hw t
  refine lt_of_le_of_lt ?_ h3
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h1, h4, h5]
  simp [centre]
  nlinarith

/-- The segments lie in the ball. -/
theorem segment_mem (h : BirthCore L i c r (3 * α ^ 2) δ) (hα : 0 < α) (hw : ‖w‖ ≤ 1) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) : h.segment w l t ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r :=
  (convex_ball _ _).add_smul_sub_mem (mem_ball_zero_iff.2 (h.norm_centre_lt hα hw))
    (mem_ball_zero_iff.2 (h.curve_mem hw t).1) hl

/-- The last two coordinates are constant on the segments. -/
theorem segment_apply (h : BirthCore L i c r (3 * α ^ 2) δ) (hw : ‖w‖ ≤ 1) (l t : ℝ) :
    h.segment w l t 2 = δ * w.re ∧ h.segment w l t 3 = δ * w.im := by
  obtain ⟨-, h1, h2, -⟩ := h.curve_mem hw t
  simp [segment, centre, h1, h2]

/-- The segments lie above the level, up to their end points. -/
theorem cut_segment_pos (h : BirthCore L i c r (3 * α ^ 2) δ) (hα : 0 < α) (hw : ‖w‖ ≤ 1) {l : ℝ}
    (hl : l ∈ Ico (0 : ℝ) 1) (t : ℝ) : 0 < L.cut (c.symm (h.segment w l t)) := by
  obtain ⟨-, h1, h2, h3⟩ := h.curve_mem hw t
  obtain ⟨h4, h5⟩ := h.segment_apply hw l t
  have h6 := pos_of_segment hα (sq_nonneg (δ * ‖w‖)) ((h.curve_bounds hα hw).2 t).le h3 hl.1 hl.2
  have h7 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h8 : h.segment w l t 0 = -α + l * (h.curve w t 0 + α) := by simp [segment, centre]
  have h9 : h.segment w l t 1 = l * h.curve w t 1 := by simp [segment, centre]
  rw [h.cut_symm _ (ball_subset_closedBall (h.segment_mem hα hw ⟨hl.1, hl.2.le⟩ t)), birthModel, h4,
    h5, h8, h9]
  rw [mul_pow δ, h7] at h6
  linarith

/-- The end points of the segments are the points of the solid torus. -/
theorem symm_segment_one (h : BirthCore L i c r (3 * α ^ 2) δ) (hw : ‖w‖ ≤ 1) (t : ℝ) :
    c.symm (h.segment w 1 t) = L.tube i (t, w) := by
  rw [segment, one_smul, add_sub_cancel]
  exact c.left_inv (h.tube_mem_source hw _)

/-- Segments meet in their centre alone. -/
theorem eq_of_segment_eq (h : BirthCore L i c r (3 * α ^ 2) δ) (hα : 0 < α) (hw : ‖w‖ ≤ 1)
    {l l' t t' : ℝ} (hl : 0 ≤ l) (hl' : l ≤ l') (heq : h.segment w l t = h.segment w l' t') :
    l = l' ∧ (l = 0 ∨ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) := by
  rcases (hl.trans hl').eq_or_lt with h0 | h0
  · have h1 : l = 0 := le_antisymm (h0 ▸ hl') hl
    exact ⟨h1.trans h0, .inl h1⟩
  have h1 : h.segment w (l / l') t = h.segment w 1 t' := by
    have h2 : l • (h.curve w t - centre α δ w) = l' • (h.curve w t' - centre α δ w) :=
      add_left_cancel heq
    rw [segment, segment, one_smul, div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ h0.ne']
  have h2 : l = l' := by
    by_contra hne
    have h3 := h.cut_segment_pos hα hw ⟨div_nonneg hl h0.le, (div_lt_one h0).2
      (hl'.lt_of_ne hne)⟩ t
    rw [h1, h.symm_segment_one hw, L.isTubeFamily.apply_eq_zero] at h3
    exact h3.false
  subst h2
  rw [div_self h0.ne'] at h1
  refine ⟨rfl, .inr (L.isTubeFamily.injective i i t t' w w hw hw ?_).2.2⟩
  rw [← h.symm_segment_one hw, h1, h.symm_segment_one hw]

/-- Angles that differ by full turns give the same points of the solid torus. -/
theorem tube_eq_of_coe_eq {s t : ℝ} (hst : (s : Real.Angle) = t) (w : ℂ) :
    L.tube i (s, w) = L.tube i (t, w) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hst
  have h1 : Function.Periodic (fun t => L.tube i (t, w)) (2 * Real.pi) := fun t =>
    L.isTubeFamily.periodic i t w
  rw [show s = t + k * (2 * Real.pi) by linarith]
  exact (h1.int_mul k) t

/-- The segments form a continuous family over the disc. -/
theorem continuousOn_segment (h : BirthCore L i c r (3 * α ^ 2) δ) (hα : 0 < α) :
    ContinuousOn (fun p : ℂ × ℂ => h.segment p.2 ‖p.1‖ p.1.arg)
      (closedBall 0 1 ×ˢ closedBall 0 1) := by
  have hcentre : Continuous fun p : ℂ × ℂ => centre α δ p.2 := by
    unfold centre
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  rintro ⟨z₀, w₀⟩ ⟨hz₀, hw₀⟩
  rw [mem_closedBall_zero_iff] at hz₀ hw₀
  refine hcentre.continuousWithinAt.add ?_
  rcases eq_or_ne z₀ 0 with rfl | hne
  · have h1 : Tendsto (fun p : ℂ × ℂ => ‖p.1‖ * (r + r))
        (𝓝[closedBall 0 1 ×ˢ closedBall 0 1] ((0 : ℂ), w₀)) (𝓝 0) := by
      have : Continuous fun p : ℂ × ℂ => ‖p.1‖ * (r + r) := by fun_prop
      simpa using (this.tendsto ((0 : ℂ), w₀)).mono_left nhdsWithin_le_nhds
    have h2 := squeeze_zero_norm' (f := fun p : ℂ × ℂ =>
      ‖p.1‖ • (h.curve p.2 p.1.arg - centre α δ p.2)) (eventually_of_mem self_mem_nhdsWithin
        fun p hp => ?_) h1
    · simpa [ContinuousWithinAt] using h2
    · have hw := mem_closedBall_zero_iff.1 hp.2
      rw [norm_smul, norm_norm]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (h.curve_mem hw _).1.le (h.norm_centre_lt hα hw).le)
  · have h1 : ContinuousAt (fun p : ℂ × ℂ => L.tube i (z₀.arg + (p.1 / z₀).arg, p.2)) (z₀, w₀) := by
      have h2 : ContinuousAt (fun p : ℂ × ℂ => (p.1 / z₀).arg) (z₀, w₀) :=
        ContinuousAt.comp (g := Complex.arg) (f := fun p : ℂ × ℂ => p.1 / z₀)
          (Complex.continuousAt_arg (by simp [hne])) (by fun_prop)
      exact (L.isTubeFamily.contMDiff i).continuous.continuousAt.comp
        ((continuousAt_const.add h2).prodMk continuousAt_snd)
    have h2 : ContinuousAt (fun p : ℂ × ℂ => c (L.tube i (z₀.arg + (p.1 / z₀).arg, p.2)))
        (z₀, w₀) := ContinuousAt.comp (g := c) (c.continuousAt (h.tube_mem_source hw₀ _)) h1
    refine ((continuous_fst.norm.continuousAt.smul
      (h2.sub hcentre.continuousAt)).congr ?_).continuousWithinAt
    filter_upwards [(continuous_fst.continuousAt (x := (z₀, w₀))).eventually_ne hne] with p hp
    have h3 : L.tube i (p.1.arg, p.2) = L.tube i (z₀.arg + (p.1 / z₀).arg, p.2) := by
      refine tube_eq_of_coe_eq ?_ p.2
      rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle hne (div_ne_zero hp hne),
        mul_div_cancel₀ _ hne]
    show _ = ‖p.1‖ • (c (L.tube i (p.1.arg, p.2)) - _)
    rw [h3]
    rfl

/-- After the birth of a 1-handle and a 2-handle the solid torus is where a 2-handle above the level
is attached. -/
theorem exists_handle (h : BirthCore L i c r (3 * α ^ 2) δ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ D : ℂ × ℂ → M, ContinuousOn D (closedBall 0 1 ×ˢ closedBall 0 1) ∧
      InjOn D (closedBall 0 1 ×ˢ closedBall 0 1) ∧
      (∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ ≤ 1 → 0 < L.cut (D (z, w))) ∧
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → D (Complex.exp (t * Complex.I), w) = L.tube i (t, w) := by
  have hmem {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : h.segment w ‖z‖ z.arg ∈ c.target :=
    h.closedBall_subset (ball_subset_closedBall (h.segment_mem hα hw ⟨norm_nonneg z, hz⟩ _))
  refine ⟨fun p => c.symm (h.segment p.2 ‖p.1‖ p.1.arg), ?_, ?_, fun z w hz hw =>
    h.cut_segment_pos hα hw ⟨norm_nonneg z, hz⟩ _, fun t w hw => ?_⟩
  · refine c.continuousOn_symm.comp ?_ fun p hp => hmem (mem_closedBall_zero_iff.1 hp.1)
      (mem_closedBall_zero_iff.1 hp.2)
    exact h.continuousOn_segment hα
  · have key : ∀ z z' w : ℂ, ‖w‖ ≤ 1 → ‖z‖ ≤ ‖z'‖ →
        h.segment w ‖z‖ z.arg = h.segment w ‖z'‖ z'.arg → z = z' := by
      intro z z' w hw hle heq
      obtain ⟨h1, h2 | ⟨k, hk⟩⟩ := h.eq_of_segment_eq hα hw (norm_nonneg z) hle heq
      · rw [norm_eq_zero.1 h2, norm_eq_zero.1 (h1.symm.trans h2)]
      · refine Complex.ext_norm_arg h1 (Complex.arg_coe_angle_eq_iff.1 ?_)
        exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by linarith⟩
    rintro ⟨z, w⟩ ⟨hz, hw⟩ ⟨z', w'⟩ ⟨hz', hw'⟩ heq
    rw [mem_closedBall_zero_iff] at hz hw hz' hw'
    have heq' := c.symm.injOn (hmem hz hw) (hmem hz' hw') heq
    obtain ⟨h1, h2⟩ := h.segment_apply hw ‖z‖ z.arg
    obtain ⟨h3, h4⟩ := h.segment_apply hw' ‖z'‖ z'.arg
    obtain rfl : w = w' := Complex.ext
      (mul_left_cancel₀ hδ.ne' (h1.symm.trans ((congrArg (· 2) heq').trans h3)))
      (mul_left_cancel₀ hδ.ne' (h2.symm.trans ((congrArg (· 3) heq').trans h4)))
    rcases le_total ‖z‖ ‖z'‖ with hle | hle
    · rw [key z z' w hw hle heq']
    · rw [key z' z w hw hle heq'.symm]
  · show c.symm (h.segment w ‖Complex.exp (t * Complex.I)‖ _) = _
    rw [Complex.norm_exp_ofReal_mul_I, h.symm_segment_one hw]
    exact tube_eq_of_coe_eq (by rw [Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]) w

end BirthCore

end Published5.Cerf

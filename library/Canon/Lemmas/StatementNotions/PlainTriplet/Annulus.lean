/-
An annulus about a hole of the standard surface of genus two and the circles pushed in it.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.StatementNotions.PlainTriplet.PlanarCrossing
import Canon.Lemmas.StatementNotions.PlainTriplet.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three circles that cross pairwise twice

The coordinates of `HandleCalculus.DiagramModels.pantsSheet` cover a neighbourhood of the circle of
radius `1/4` about the first hole.  In it the circle is pushed a little to two sides, so that the
three circles cross pairwise at opposite points.

## Main definitions and results

* `StatementNotions.PlainTriplet.annulus`: the neighbourhood.
* `StatementNotions.PlainTriplet.surfaceOrientation`: the orientation of the surface which the
  coordinates preserve there.
* `StatementNotions.PlainTriplet.waveRadius`: the radii of the three circles.
* `StatementNotions.PlainTriplet.isCrossing_wave`: the signs of the crossings.
-/

open Set Metric Function
open Surface (standard)
open HandleCalculus.DiagramModels
open scoped Manifold ContDiff Real

noncomputable section

namespace StatementNotions.PlainTriplet

theorem exists_width : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 100 ∧
    ∀ v : ℂ, 1 / 4 - 2 * w < ‖v‖ → ‖v‖ < 3 / 10 → v ∈ pantsDomain := by
  have hpos : ∀ v : ℂ, 1 / 4 ≤ ‖v‖ → ‖v‖ < 3 / 10 → v ∈ pantsDomain := fun v h h' =>
    profile_pantsPoint_pos h (by
      have := norm_sub_norm_le (1 : ℂ) v
      rw [norm_one, norm_sub_rev] at this
      linarith)
  obtain ⟨δ, hδ, hδK⟩ := (isCompact_sphere (0 : ℂ) (1 / 4)).exists_thickening_subset_open
    pantsDomain.isOpen fun v hv => hpos v (mem_sphere_zero_iff_norm.1 hv).ge (by
      rw [mem_sphere_zero_iff_norm.1 hv]
      norm_num)
  refine ⟨min (δ / 2) (1 / 100), lt_min (half_pos hδ) (by norm_num), min_le_right _ _,
    fun v h h' => ?_⟩
  rcases le_or_gt (1 / 4) ‖v‖ with hv | hv
  · exact hpos v hv h'
  · have h1 := min_le_left (δ / 2) (1 / 100)
    have h2 := min_le_right (δ / 2) (1 / 100)
    have h0 : 0 < ‖v‖ := by linarith
    refine hδK (mem_thickening_iff.2 ⟨((1 / 4 / ‖v‖ : ℝ) : ℂ) * v, ?_, ?_⟩)
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
    · rw [dist_comm, dist_eq_norm, show ((1 / 4 / ‖v‖ : ℝ) : ℂ) * v - v =
        ((1 / 4 / ‖v‖ - 1 : ℝ) : ℂ) * v by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ((one_le_div h0).2 hv.le)), sub_mul,
        div_mul_cancel₀ _ h0.ne']
      linarith

/-- The distance by which the circles are pushed. -/
def width : ℝ :=
  exists_width.choose

theorem width_pos : 0 < width :=
  exists_width.choose_spec.1

theorem width_le : width ≤ 1 / 100 :=
  exists_width.choose_spec.2.1

/-- The annulus in which the circles are pushed. -/
def annulus : Set ℂ :=
  {v | 1 / 4 - 2 * width < ‖v‖ ∧ ‖v‖ < 3 / 10}

theorem annulus_subset : annulus ⊆ pantsDomain := fun v hv =>
  exists_width.choose_spec.2.2 v hv.1 hv.2

theorem isOpen_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isPreconnected_annulus : IsPreconnected annulus := by
  have h : annulus = (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) ''
      (Ioo (1 / 4 - 2 * width) (3 / 10) ×ˢ univ) := by
    ext v
    constructor
    · intro hv
      have h0 : 0 < ‖v‖ := by linarith [hv.1, width_le]
      refine ⟨(‖v‖, ⟨v / ‖v‖, mem_sphere_zero_iff_norm.2 ?_⟩), ⟨hv, mem_univ _⟩, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self h0.ne']
      · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
    · rintro ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
      have h0 : 0 < r := by linarith [hr.1, width_le]
      simpa [annulus, abs_of_pos h0, Circle.norm_coe] using hr
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

theorem exists_surfaceOrientation : ∃ o : Manifold.Orientation (𝓡 2) (standard 2),
    ∀ v ∈ annulus, planeOrientation.PreservesAt o pantsSheet v := by
  rcases planeOrientation.forall_preservesAt_or_forall_neg (Surface.standardOrientation 2)
    (n := ∞) (by simp) isPreconnected_annulus
    (fun v hv => ⟨pantsDiffeomorph, annulus_subset hv, fun _ _ => rfl⟩) with h | h
  exacts [⟨_, h⟩, ⟨_, h⟩]

/-- The orientation of the surface which the coordinates preserve. -/
def surfaceOrientation : Manifold.Orientation (𝓡 2) (standard 2) :=
  exists_surfaceOrientation.choose

/-- The radius of the pushed circle of the colour `c`. -/
def waveRadius (c : Fin 3) (z : ℂ) : ℝ :=
  1 / 4 - width * ![0, z.im, z.re] c

theorem contDiff_waveRadius (c : Fin 3) : ContDiff ℝ ∞ (waveRadius c) := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  refine contDiff_const.sub (contDiff_const.mul ?_)
  fin_cases c
  exacts [contDiff_const, him, hre]

theorem waveRadius_mem (c : Fin 3) (u : Circle) :
    waveRadius c u ∈ Icc (1 / 4 - width) (1 / 4 + width) := by
  have hw := width_pos
  have him := abs_le.1 ((Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  have hre := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  have h : (![0, (u : ℂ).im, (u : ℂ).re] c : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    fin_cases c
    exacts [by simp, him, hre]
  constructor <;> unfold waveRadius <;> nlinarith [h.1, h.2]

theorem waveRadius_pos (c : Fin 3) (u : Circle) : 0 < waveRadius c u := by
  linarith [(waveRadius_mem c u).1, width_le]

theorem wave_mem (c : Fin 3) (u : Circle) : (waveRadius c u : ℂ) * (u : ℂ) ∈ annulus := by
  have := waveRadius_mem c u
  rw [annulus, mem_ofPred_eq, norm_radial (waveRadius_pos c)]
  constructor <;> linarith [this.1, this.2, width_le, width_pos]

/-- The change of the height to which the circle of the colour `c` is pushed. -/
def slope (c : Fin 3) (z : ℂ) : ℝ :=
  ![0, z.re, -z.im] c

theorem hasDerivAt_wave (c : Fin 3) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (waveRadius c (Circle.exp θ) : ℂ) * (Circle.exp θ : ℂ))
      ((-(width * slope c (Circle.exp θ)) : ℝ) * (Circle.exp θ : ℂ) +
        waveRadius c (Circle.exp θ) * ((Circle.exp θ : ℂ) * Complex.I)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (Circle.exp θ : ℂ)) ((Circle.exp θ : ℂ) * Complex.I) θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
  have h2 : HasDerivAt (fun θ : ℝ => waveRadius c (Circle.exp θ))
      (-(width * slope c (Circle.exp θ))) θ := by
    refine (HasDerivAt.const_mul width ?_).const_sub (1 / 4)
    simp only [slope, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
    fin_cases c
    exacts [hasDerivAt_const _ _, Real.hasDerivAt_sin θ, Real.hasDerivAt_cos θ]
  exact h2.ofReal_comp.mul h1

theorem sq_add_sq_circle (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe u
  rw [Complex.normSq_apply] at this
  linarith

/-- **The sign of a crossing** of two of the circles is that of the difference of the slopes. -/
theorem isCrossing_wave {c c' : Fin 3} {s t : ℝ} {ε : ℤˣ} (hst : Circle.exp s = Circle.exp t)
    (h : waveRadius c (Circle.exp s) = waveRadius c' (Circle.exp s))
    (hε : 0 < ((ε : ℤ) : ℝ) * (slope c' (Circle.exp s) - slope c (Circle.exp s))) :
    Trisection.IsCrossing surfaceOrientation (radialCurve (waveRadius c))
      (radialCurve (waveRadius c')) s t ε := by
  refine isCrossing_of_preservesAt (P := pantsSheet) (fun _ => rfl) (fun _ => rfl)
    (hasDerivAt_wave c s) (hasDerivAt_wave c' t) (by rw [h, hst])
    ((contMDiffAt_pantsSheet (annulus_subset (wave_mem c _))).mdifferentiableAt (by simp))
    (exists_surfaceOrientation.choose_spec _ (wave_mem c _)) ?_
  rw [← hst, ← h]
  have hr := mul_pos (mul_pos width_pos (waveRadius_pos c (Circle.exp s))) hε
  have hsq := sq_add_sq_circle (Circle.exp s)
  refine hr.trans_eq ?_
  generalize Circle.exp s = u at hsq ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination -(((ε : ℤ) : ℝ) * width * waveRadius c u * (slope c' u - slope c u)) * hsq

/-- Where two of the circles meet. -/
theorem waveRadius_eq_iff {c c' : Fin 3} {z : ℂ} : waveRadius c z = waveRadius c' z ↔
    (![0, z.im, z.re] c : ℝ) = ![0, z.im, z.re] c' := by
  simp only [waveRadius, sub_right_inj, mul_right_inj' width_pos.ne']

/-- Where two of the circles meet their slopes differ. -/
theorem slope_sub_slope_ne {c c' : Fin 3} (hc : c ≠ c') {u : Circle}
    (h : waveRadius c u = waveRadius c' u) : slope c' u - slope c u ≠ 0 := by
  rw [waveRadius_eq_iff] at h
  have hsc := sq_add_sq_circle u
  intro h0
  fin_cases c <;> fin_cases c' <;> first
    | exact hc rfl
    | (simp [slope] at h h0; nlinarith)

end StatementNotions.PlainTriplet

end

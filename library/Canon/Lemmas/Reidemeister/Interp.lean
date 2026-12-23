/-
Piecewise linear interpolation of a curve on a grid, with error bounds.
-/
import Canon.Lemmas.Reidemeister.PolyPath
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Piecewise linear interpolation on a grid

For a curve `f : ℝ → E` in a real normed space, a step `h > 0` and an offset `a`,
`Reidemeister.interp h a f` is the polygonal path inscribed in `f` on the grid `a + h ℤ`: it agrees
with `f` at the grid parameters `a + k * h` and is affine between two consecutive ones.

The error bounds are stated through a modulus `w` of the derivative of `f` at the scale `h`:
`‖deriv f x - deriv f y‖ ≤ w` whenever `|x - y| ≤ h`.  Then

* every chord slope is within `w` of the derivative at every parameter of its edge
  (`norm_slope_sub_deriv_le`);
* `interp h a f - f` is `w`-Lipschitz (`lipschitz_interp_sub`) and bounded by `w * h`
  (`norm_interp_sub_le`).

A periodic curve of class `C¹` has arbitrarily small moduli at small scales (`exists_modulus`).
-/

namespace Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piecewise linear interpolation of the curve `f` on the grid `a + h ℤ`: at the parameter
`a + k * h` it is at `f (a + k * h)`, and between two consecutive grid parameters it runs along
the chord at constant speed. -/
noncomputable def interp (h a : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  polyPath (fun k : ℤ => f (a + k * h)) ((u - a) / h)

section Basic

variable {h a : ℝ} {f : ℝ → E}

/-- On the `k`-th edge, at the fraction `s ∈ [0, 1]` of it, the interpolation is the convex
combination of the two end points of the chord. -/
theorem interp_edge (hh : 0 < h) (k : ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    interp h a f (a + (k + s) * h) = (1 - s) • f (a + k * h) + s • f (a + (k + 1) * h) := by
  have h1 : (a + (k + s) * h - a) / h = k + s := by
    field_simp
    ring
  have h2 : (k : ℝ) ≤ k + s := by linarith [hs.1]
  have h3 : (k : ℝ) + s ≤ k + 1 := by linarith [hs.2]
  rw [interp, h1, polyPath_of_mem _ h2 h3]
  push_cast
  have h4 : (k : ℝ) + s - k = s := by ring
  rw [h4]
  module

/-- At a grid parameter the interpolation is on the curve. -/
theorem interp_grid (hh : 0 < h) (k : ℤ) : interp h a f (a + k * h) = f (a + k * h) := by
  have := interp_edge (a := a) (f := f) hh k (s := 0) (by simp)
  simpa using this

/-- On the closed interval between two consecutive grid parameters, the interpolation in terms of
the parameter. -/
theorem interp_of_mem (hh : 0 < h) (k : ℤ) {u : ℝ} (h1 : a + k * h ≤ u)
    (h2 : u ≤ a + (k + 1) * h) :
    interp h a f u = f (a + k * h) + ((u - a) / h - k) • (f (a + (k + 1) * h) - f (a + k * h)) := by
  have h3 : (k : ℝ) ≤ (u - a) / h := by
    rw [le_div_iff₀ hh]
    linarith
  have h4 : (u - a) / h ≤ k + 1 := by
    rw [div_le_iff₀ hh]
    linarith
  rw [interp, polyPath_of_mem _ h3 h4]
  push_cast
  rfl

/-- If the curve has period `m * h` for a positive integer `m`, so has its interpolation. -/
theorem interp_periodic (hh : 0 < h) (m : ℕ) (_hm : 0 < m) (hf : Function.Periodic f (m * h)) :
    Function.Periodic (interp h a f) (m * h) := by
  intro u
  have h1 : (u + m * h - a) / h = (u - a) / h + ((m : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  have hv : ∀ k : ℤ, f (a + ((k + (m : ℤ) : ℤ) : ℝ) * h) = f (a + k * h) := by
    intro k
    have h2 : a + ((k + (m : ℤ) : ℤ) : ℝ) * h = a + k * h + m * h := by
      push_cast
      ring
    rw [h2, hf]
  rw [interp, h1, polyPath_add_intCast _ (m : ℤ) hv]
  rfl

/-- The interpolation is continuous. -/
theorem interp_continuous (_hh : 0 < h) (_hf : Continuous f) : Continuous (interp h a f) :=
  (continuous_polyPath _).comp (by fun_prop)

/-- At every parameter the interpolation has a right derivative: the slope of the chord of the
edge that begins or continues there. -/
theorem hasDerivWithinAt_interp (hh : 0 < h) (u : ℝ) :
    HasDerivWithinAt (interp h a f)
      (h⁻¹ • (f (a + (⌊(u - a) / h⌋ + 1) * h) - f (a + ⌊(u - a) / h⌋ * h))) (Set.Ici u) u := by
  have h1 : HasDerivWithinAt (fun u : ℝ => (u - a) / h) h⁻¹ (Set.Ici u) u := by
    have h2 : HasDerivAt (fun u : ℝ => (u - a) / h) (1 / h) u :=
      ((hasDerivAt_id u).sub_const a).div_const h
    simpa using h2.hasDerivWithinAt
  have h3 : Set.MapsTo (fun u : ℝ => (u - a) / h) (Set.Ici u) (Set.Ici ((u - a) / h)) := by
    intro y hy
    exact div_le_div_of_nonneg_right (by simpa using hy) hh.le
  have h4 := (hasDerivWithinAt_polyPath (fun k : ℤ => f (a + k * h)) ((u - a) / h)).scomp u h1 h3
  have h5 : ((⌊(u - a) / h⌋ + 1 : ℤ) : ℝ) = (⌊(u - a) / h⌋ : ℝ) + 1 := by push_cast; ring
  rw [h5] at h4
  exact h4

/-- Strictly inside an edge the interpolation is differentiable, and its derivative is the slope
of the chord of that edge. -/
theorem hasDerivAt_interp_of_mem (hh : 0 < h) (k : ℤ) {u : ℝ} (h1 : a + k * h < u)
    (h2 : u < a + (k + 1) * h) :
    HasDerivAt (interp h a f) (h⁻¹ • (f (a + (k + 1) * h) - f (a + k * h))) u := by
  have hg : HasDerivAt
      (fun y : ℝ => f (a + k * h) + ((y - a) / h - k) • (f (a + (k + 1) * h) - f (a + k * h)))
      (h⁻¹ • (f (a + (k + 1) * h) - f (a + k * h))) u := by
    have h3 : HasDerivAt (fun y : ℝ => (y - a) / h - k) h⁻¹ u := by
      have := (((hasDerivAt_id u).sub_const a).div_const h).sub_const (k : ℝ)
      simpa using this
    exact (h3.smul_const _).const_add _
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  exact interp_of_mem hh k hy.1.le hy.2.le

/-- A parameter that is not a grid parameter lies strictly inside an edge. -/
theorem exists_edge_of_forall_ne_grid (hh : 0 < h) {u : ℝ} (hu : ∀ k : ℤ, u ≠ a + k * h) :
    ∃ k : ℤ, a + k * h < u ∧ u < a + (k + 1) * h := by
  refine ⟨⌊(u - a) / h⌋, ?_, ?_⟩
  · have h1 : (⌊(u - a) / h⌋ : ℝ) * h ≤ u - a := by
      have := Int.floor_le ((u - a) / h)
      rwa [le_div_iff₀ hh] at this
    rcases lt_or_eq_of_le h1 with h2 | h2
    · linarith
    · exact absurd (by linarith) (hu ⌊(u - a) / h⌋)
  · have := Int.lt_floor_add_one ((u - a) / h)
    rw [div_lt_iff₀ hh] at this
    linarith

/-- The coordinates of the interpolation of a curve in a Euclidean space are the interpolations
of the coordinates of the curve. -/
theorem interp_apply {ι : Type*} [Fintype ι] (h a : ℝ) (f : ℝ → EuclideanSpace ℝ ι) (u : ℝ)
    (i : ι) : interp h a f u i = interp h a (fun t => f t i) u := by
  simp only [interp, polyPath, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

end Basic

section Modulus

variable {h a w : ℝ} {f : ℝ → E}

/-- A modulus of the derivative is not negative. -/
theorem modulus_nonneg (hw : ∀ x y, |x - y| ≤ h → ‖deriv f x - deriv f y‖ ≤ w) (hh : 0 < h) :
    0 ≤ w := by
  have := hw 0 0 (by simpa using hh.le)
  simpa using this

/-- The slope of the chord over an edge of the grid is within `w` of the derivative of the curve
at every parameter of that edge. -/
theorem norm_slope_sub_deriv_le (hh : 0 < h) (hf : Differentiable ℝ f)
    (hw : ∀ x y, |x - y| ≤ h → ‖deriv f x - deriv f y‖ ≤ w) (k : ℤ) {u : ℝ}
    (h1 : a + k * h ≤ u) (h2 : u ≤ a + (k + 1) * h) :
    ‖h⁻¹ • (f (a + (k + 1) * h) - f (a + k * h)) - deriv f u‖ ≤ w := by
  set x₀ : ℝ := a + k * h with hx₀
  set x₁ : ℝ := a + (k + 1) * h with hx₁
  have hx : x₁ - x₀ = h := by rw [hx₀, hx₁]; ring
  have hg : ∀ t ∈ Set.Icc x₀ x₁, HasDerivWithinAt (fun t : ℝ => f t - t • deriv f u)
      (deriv f t - deriv f u) (Set.Icc x₀ x₁) t := by
    intro t _
    have h3 : HasDerivAt f (deriv f t) t := (hf t).hasDerivAt
    have h4 : HasDerivAt (fun t : ℝ => t • deriv f u) (deriv f u) t := by
      simpa using (hasDerivAt_id t).smul_const (deriv f u)
    exact (h3.sub h4).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc x₀ x₁, ‖deriv f t - deriv f u‖ ≤ w := by
    intro t ht
    refine hw t u ?_
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb (convex_Icc x₀ x₁)
    (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  rw [Real.norm_eq_abs, hx, abs_of_pos hh] at key
  have h5 : h⁻¹ • (f x₁ - f x₀) - deriv f u =
      h⁻¹ • (f x₁ - x₁ • deriv f u - (f x₀ - x₀ • deriv f u)) := by
    have h6 : f x₁ - x₁ • deriv f u - (f x₀ - x₀ • deriv f u) =
        f x₁ - f x₀ - (x₁ - x₀) • deriv f u := by module
    rw [h6, hx, smul_sub h⁻¹ (f x₁ - f x₀) (h • deriv f u), smul_smul, inv_mul_cancel₀ hh.ne',
      one_smul]
  rw [h5, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_le_iff₀ hh]
  linarith

/-- The difference between the interpolation and the curve is `w`-Lipschitz. -/
theorem lipschitz_interp_sub (hh : 0 < h) (hf : Differentiable ℝ f)
    (hw : ∀ x y, |x - y| ≤ h → ‖deriv f x - deriv f y‖ ≤ w) (u v : ℝ) :
    ‖(interp h a f u - f u) - (interp h a f v - f v)‖ ≤ w * |u - v| := by
  wlog hvu : v ≤ u generalizing u v
  · have := this v u (le_of_not_ge hvu)
    rwa [← norm_neg, neg_sub, abs_sub_comm] at this
  have hcont : ContinuousOn (fun t : ℝ => interp h a f t - f t) (Set.Icc v u) :=
    ((interp_continuous hh hf.continuous).sub hf.continuous).continuousOn
  have hderiv : ∀ t ∈ Set.Ico v u, HasDerivWithinAt (fun t : ℝ => interp h a f t - f t)
      (h⁻¹ • (f (a + (⌊(t - a) / h⌋ + 1) * h) - f (a + ⌊(t - a) / h⌋ * h)) - deriv f t)
      (Set.Ici t) t := by
    intro t _
    exact (hasDerivWithinAt_interp hh t).sub (hf t).hasDerivAt.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico v u,
      ‖h⁻¹ • (f (a + (⌊(t - a) / h⌋ + 1) * h) - f (a + ⌊(t - a) / h⌋ * h)) - deriv f t‖ ≤ w := by
    intro t _
    refine norm_slope_sub_deriv_le hh hf hw ⌊(t - a) / h⌋ ?_ ?_
    · have := Int.floor_le ((t - a) / h)
      rw [le_div_iff₀ hh] at this
      linarith
    · have := (Int.lt_floor_add_one ((t - a) / h)).le
      rw [div_le_iff₀ hh] at this
      linarith
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbound u
    (Set.right_mem_Icc.2 hvu)
  rwa [abs_of_nonneg (sub_nonneg.2 hvu)]

/-- The interpolation stays within `w * h` of the curve. -/
theorem norm_interp_sub_le (hh : 0 < h) (hf : Differentiable ℝ f)
    (hw : ∀ x y, |x - y| ≤ h → ‖deriv f x - deriv f y‖ ≤ w) (u : ℝ) :
    ‖interp h a f u - f u‖ ≤ w * h := by
  set k : ℤ := ⌊(u - a) / h⌋ with hk
  have h1 : a + k * h ≤ u := by
    have := Int.floor_le ((u - a) / h)
    rw [le_div_iff₀ hh] at this
    linarith
  have h2 : u < a + (k + 1) * h := by
    have := Int.lt_floor_add_one ((u - a) / h)
    rw [div_lt_iff₀ hh] at this
    linarith
  have h3 := lipschitz_interp_sub (a := a) hh hf hw u (a + k * h)
  rw [interp_grid hh, sub_self, sub_zero] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (modulus_nonneg hw hh))
  rw [abs_le]
  constructor <;> linarith

/-- A periodic curve of class `C¹` has arbitrarily small moduli of the derivative at small
scales: its derivative is uniformly continuous. -/
theorem exists_modulus (hf : ContDiff ℝ 1 f) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic f T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ x y, |x - y| ≤ d → ‖deriv f x - deriv f y‖ ≤ ε := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hperd : Function.Periodic (deriv f) T := by
    intro x
    have h1 : deriv (fun y => f (y + T)) x = deriv f (x + T) := deriv_comp_add_const ..
    have h2 : (fun y => f (y + T)) = f := funext hper
    rw [← h1, h2]
  have huc : UniformContinuousOn (deriv f) (Set.Icc (-T) (2 * T)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff_le.1 huc ε hε
  refine ⟨min δ T, lt_min hδ hT, fun x y hxy => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x - n * T ∈ Set.Ico 0 T := by
    refine ⟨⌊x / T⌋, ?_, ?_⟩
    · have := Int.floor_le (x / T)
      rw [le_div_iff₀ hT] at this
      linarith
    · have := Int.lt_floor_add_one (x / T)
      rw [div_lt_iff₀ hT] at this
      linarith
  have hxy' := abs_le.1 (hxy.trans (min_le_right _ _))
  have hx : x - n * T ∈ Set.Icc (-T) (2 * T) := ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hy : y - n * T ∈ Set.Icc (-T) (2 * T) :=
    ⟨by linarith [hn.1, hxy'.1, hxy'.2], by linarith [hn.2, hxy'.1, hxy'.2]⟩
  have hd : dist (x - n * T) (y - n * T) ≤ δ := by
    rw [Real.dist_eq]
    have : x - n * T - (y - n * T) = x - y := by ring
    rw [this]
    exact hxy.trans (min_le_left _ _)
  have := hδ' _ hx _ hy hd
  rwa [hperd.sub_int_mul_eq, hperd.sub_int_mul_eq, dist_eq_norm] at this

end Modulus

end Reidemeister

/-
A periodic chart of a thickened torus in Euclidean three-space.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A periodic chart of a thickened torus

Explicit framed links in `ℝ³` are conveniently drawn in a thickened torus: a link diagram on the
torus, drawn in the plane with two periods, is carried into `ℝ³` by a map which is periodic in
the first two coordinates and a local diffeomorphism everywhere.  This file provides such a map
and the small amount of calculus needed to build periodic band parametrisations.

## Main definitions and results

* `Real.contDiff_comp_sub_round`: the periodic extension `τ ↦ f (τ - round τ)` of a smooth
  function is smooth when the translates of `f` by `0` and by `1` agree on an interval around
  `1/2`.
* `Skein.TorusChart.torusChart`: the map `ℝ³ → ℝ³` sending `(x, y, z)` to the point with
  longitude `π x / 5` and meridian angle `π y / 5` on the torus of revolution with core radius
  `4` and tube radius `2 + arctan z`.
* `Skein.TorusChart.torusChart_eq_iff`: two points have the same image exactly when they differ
  by a vector of the lattice `10 ℤ × 10 ℤ × 0`.
* `Skein.TorusChart.det_fderiv_torusChart_pos`: the Jacobian determinant is positive everywhere.
* `Skein.TorusChart.mirror`: the reflection `(x, y, z) ↦ (-x, y, z)`, which commutes with the
  chart.
-/

open Filter Topology
open scoped ContDiff Real

noncomputable section

/-! ### Periodic extension of a function -/

namespace Real

/-- If `f (x - 1) = f x` for all `x` in `[a, 1 - a]`, where `a < 1/2`, then near every point
`τ₀` the function `τ ↦ f (τ - round τ)` coincides with the translate `τ ↦ f (τ - round τ₀)`. -/
theorem eventually_comp_sub_round_eq {F : Type*} (f : ℝ → F) {a : ℝ} (ha : a < 1 / 2)
    (hper : ∀ x, a ≤ x → x ≤ 1 - a → f (x - 1) = f x) (τ₀ : ℝ) :
    ∀ᶠ τ in 𝓝 τ₀, f (τ - round τ) = f (τ - round τ₀) := by
  have hδ : 0 < min (1 / 2 - a) (1 / 2) := lt_min (by linarith) (by norm_num)
  filter_upwards [Metric.ball_mem_nhds τ₀ hδ] with τ hτ
  rw [Metric.mem_ball, Real.dist_eq] at hτ
  have hτ1 : |τ - τ₀| < 1 / 2 - a := hτ.trans_le (min_le_left _ _)
  have hτ2 : |τ - τ₀| < 1 / 2 := hτ.trans_le (min_le_right _ _)
  have h1 := abs_sub_round τ
  have h2 := abs_sub_round τ₀
  rw [abs_le] at h1 h2
  rw [abs_lt] at hτ1 hτ2
  have hlt : ((round τ - round τ₀ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have hgt : (-2 : ℝ) < ((round τ - round τ₀ : ℤ) : ℝ) := by push_cast; linarith
  have hlt' : round τ - round τ₀ < 2 := by exact_mod_cast hlt
  have hgt' : -2 < round τ - round τ₀ := by exact_mod_cast hgt
  have hcases : round τ = round τ₀ ∨ round τ = round τ₀ + 1 ∨ round τ = round τ₀ - 1 := by omega
  rcases hcases with h | h | h
  · rw [h]
  · rw [h] at h1 ⊢
    push_cast at h1 ⊢
    have := hper (τ - round τ₀) (by linarith) (by linarith)
    rw [← this]
    ring_nf
  · rw [h] at h1 ⊢
    push_cast at h1 ⊢
    have := hper (τ - round τ₀ + 1) (by linarith) (by linarith)
    rw [show τ - ((round τ₀ : ℝ) - 1) = τ - round τ₀ + 1 by ring, ← this]
    ring_nf

/-- A function with `f (x - 1) = f x` on `[a, 1 - a]`, `a < 1/2`, agrees on `[-1/2, 1/2]` with its
periodic extension `τ ↦ f (τ - round τ)`. -/
theorem comp_sub_round_eq_self {F : Type*} (f : ℝ → F) {a : ℝ} (ha : a < 1 / 2)
    (hper : ∀ x, a ≤ x → x ≤ 1 - a → f (x - 1) = f x) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    f (x - round x) = f x := by
  have h1 := abs_sub_round x
  rw [abs_le] at h1 hx
  have hlt : ((round x : ℤ) : ℝ) < 2 := by linarith
  have hgt : (-2 : ℝ) < ((round x : ℤ) : ℝ) := by linarith
  have hlt' : round x < 2 := by exact_mod_cast hlt
  have hgt' : -2 < round x := by exact_mod_cast hgt
  have hcases : round x = 0 ∨ round x = 1 ∨ round x = -1 := by omega
  rcases hcases with h | h | h
  · rw [h]; simp
  · rw [h] at h1 ⊢
    push_cast at h1 ⊢
    exact hper x (by linarith) (by linarith)
  · rw [h] at h1 ⊢
    push_cast at h1 ⊢
    have hx' : x = -1 / 2 := by linarith
    have := hper (1 / 2) (by linarith) (by linarith)
    rw [hx']
    norm_num at this ⊢
    exact this.symm

/-- The function `τ ↦ f (τ - round τ)` has period `1`. -/
theorem comp_sub_round_add_one {F : Type*} (f : ℝ → F) (τ : ℝ) :
    f (τ + 1 - round (τ + 1)) = f (τ - round τ) := by
  rw [round_add_one]
  push_cast
  ring_nf

/-- The function `τ ↦ f (τ - round τ)` is invariant under integer translations. -/
theorem comp_sub_round_add_int {F : Type*} (f : ℝ → F) (τ : ℝ) (k : ℤ) :
    f (τ + k - round (τ + k)) = f (τ - round τ) := by
  rw [round_add_intCast]
  push_cast
  ring_nf

/-- The periodic extension `τ ↦ f (τ - round τ)` of a function of class `C^n` is of class `C^n`
as soon as `f (x - 1) = f x` for `x` in `[a, 1 - a]`, for some `a < 1/2`: near the half-integers,
where `round` jumps, the two candidate translates of `f` agree. -/
theorem contDiff_comp_sub_round {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : ℝ → F} (hf : ContDiff ℝ n f) {a : ℝ} (ha : a < 1 / 2)
    (hper : ∀ x, a ≤ x → x ≤ 1 - a → f (x - 1) = f x) :
    ContDiff ℝ n fun τ : ℝ => f (τ - round τ) := by
  refine contDiff_iff_contDiffAt.2 fun τ₀ => ?_
  have h : ContDiff ℝ n fun τ : ℝ => f (τ - round τ₀) :=
    ContDiff.comp hf (contDiff_id.sub contDiff_const)
  exact h.contDiffAt.congr_of_eventuallyEq (eventually_comp_sub_round_eq f ha hper τ₀)

end Real

/-! ### The chart -/

namespace Skein.TorusChart

/-- The radial coordinate of the thickened torus at height `z`: a smooth increasing function of
`z` with values strictly between `0` and `4`. -/
def radius (z : ℝ) : ℝ := 2 + Real.arctan z

/-- The radial coordinate is positive. -/
theorem radius_pos (z : ℝ) : 0 < radius z := by
  have := Real.neg_pi_div_two_lt_arctan z
  have := Real.pi_lt_four
  unfold radius
  linarith

/-- The radial coordinate is less than `4`. -/
theorem radius_lt_four (z : ℝ) : radius z < 4 := by
  have := Real.arctan_lt_pi_div_two z
  have := Real.pi_lt_four
  unfold radius
  linarith

/-- The radial coordinate is an injective function of the height. -/
theorem radius_injective : Function.Injective radius := fun _ _ h =>
  Real.arctan_injective (add_left_cancel h)

/-- The radial coordinate is a smooth function of the height. -/
theorem contDiff_radius : ContDiff ℝ ∞ radius :=
  contDiff_const.add Real.contDiff_arctan

/-- The periodic chart of a thickened torus in `ℝ³`: the point `(x, y, z)` is sent to the point
with meridian angle `π x / 5`, longitude `π y / 5` and tube radius `radius z` of the solid torus
of revolution about the first coordinate axis with core radius `4`.  The origin is sent to the
point `(0, 0, 6)` of the outer equator of the torus of tube radius `2`; there the first
coordinate direction runs along the meridian, the second along the equator and the third
points away from the solid torus. -/
def torusChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radius (p 2) * Real.sin (π * p 0 / 5),
    (4 + radius (p 2) * Real.cos (π * p 0 / 5)) * Real.sin (π * p 1 / 5),
    (4 + radius (p 2) * Real.cos (π * p 0 / 5)) * Real.cos (π * p 1 / 5)]

/-- The first coordinate of a point of the torus chart. -/
@[simp] theorem torusChart_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    torusChart p 0 = radius (p 2) * Real.sin (π * p 0 / 5) := rfl

/-- The second coordinate of a point of the torus chart. -/
@[simp] theorem torusChart_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    torusChart p 1 = (4 + radius (p 2) * Real.cos (π * p 0 / 5)) * Real.sin (π * p 1 / 5) := rfl

/-- The third coordinate of a point of the torus chart. -/
@[simp] theorem torusChart_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    torusChart p 2 = (4 + radius (p 2) * Real.cos (π * p 0 / 5)) * Real.cos (π * p 1 / 5) := rfl

/-- The chart sends the origin to the point `(0, 0, 6)`. -/
theorem torusChart_zero : torusChart 0 = !₂[0, 0, 6] := by
  ext k
  fin_cases k
  · simp
  · simp
  · simp [radius]
    norm_num

/-- The torus chart is smooth. -/
theorem contDiff_torusChart : ContDiff ℝ ∞ torusChart := by
  refine contDiff_euclidean.2 fun i => ?_
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 := contDiff_piLp_apply 2
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 := contDiff_piLp_apply 2
  have hr : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => radius (p 2) :=
    contDiff_radius.comp h2
  have hc1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.cos (π * p 1 / 5) :=
    Real.contDiff_cos.comp ((contDiff_const.mul h1).div_const 5)
  have hs1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.sin (π * p 1 / 5) :=
    Real.contDiff_sin.comp ((contDiff_const.mul h1).div_const 5)
  have hc0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.cos (π * p 0 / 5) :=
    Real.contDiff_cos.comp ((contDiff_const.mul h0).div_const 5)
  have hs0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.sin (π * p 0 / 5) :=
    Real.contDiff_sin.comp ((contDiff_const.mul h0).div_const 5)
  fin_cases i
  · exact hr.mul hs0
  · exact (contDiff_const.add (hr.mul hc0)).mul hs1
  · exact (contDiff_const.add (hr.mul hc0)).mul hc1


/-- The chart is unchanged when its first two arguments are shifted by integer multiples of
`10`. -/
theorem torusChart_eq_of_lattice {p q : EuclideanSpace ℝ (Fin 3)} {m n : ℤ}
    (h0 : q 0 = p 0 + 10 * m) (h1 : q 1 = p 1 + 10 * n) (h2 : q 2 = p 2) :
    torusChart q = torusChart p := by
  have e0 : π * q 0 / 5 = π * p 0 / 5 + m * (2 * π) := by rw [h0]; ring
  have e1 : π * q 1 / 5 = π * p 1 / 5 + n * (2 * π) := by rw [h1]; ring
  have hs0 : Real.sin (π * q 0 / 5) = Real.sin (π * p 0 / 5) := by
    rw [e0, Real.sin_add_int_mul_two_pi]
  have hc0 : Real.cos (π * q 0 / 5) = Real.cos (π * p 0 / 5) := by
    rw [e0, Real.cos_add_int_mul_two_pi]
  have hs1 : Real.sin (π * q 1 / 5) = Real.sin (π * p 1 / 5) := by
    rw [e1, Real.sin_add_int_mul_two_pi]
  have hc1 : Real.cos (π * q 1 / 5) = Real.cos (π * p 1 / 5) := by
    rw [e1, Real.cos_add_int_mul_two_pi]
  unfold torusChart
  rw [hs0, hc0, hs1, hc1, h2]

/-- Two real numbers with the same cosine and the same sine differ by an integer multiple of
`2 π`. -/
theorem exists_int_of_cos_eq_of_sin_eq {a b : ℝ} (hc : Real.cos a = Real.cos b)
    (hs : Real.sin a = Real.sin b) : ∃ k : ℤ, b = a + 2 * π * k := by
  obtain ⟨k, hk⟩ :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc.symm hs.symm)
  exact ⟨k, by linarith⟩

/-- Two points have the same image under the chart exactly when their first two coordinates
differ by integer multiples of `10` and their third coordinates agree. -/
theorem torusChart_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    torusChart p = torusChart q ↔
      (∃ m : ℤ, q 0 = p 0 + 10 * m) ∧ (∃ n : ℤ, q 1 = p 1 + 10 * n) ∧ q 2 = p 2 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [torusChart_apply_zero, torusChart_apply_one, torusChart_apply_two] at h0 h1 h2
    set r := radius (p 2) with hr
    set r' := radius (q 2) with hr'
    set c1 := Real.cos (π * p 1 / 5)
    set s1 := Real.sin (π * p 1 / 5)
    set c1' := Real.cos (π * q 1 / 5)
    set s1' := Real.sin (π * q 1 / 5)
    set c0 := Real.cos (π * p 0 / 5)
    set s0 := Real.sin (π * p 0 / 5)
    set c0' := Real.cos (π * q 0 / 5)
    set s0' := Real.sin (π * q 0 / 5)
    have hrpos : 0 < r := radius_pos _
    have hrpos' : 0 < r' := radius_pos _
    have hr4 : r < 4 := radius_lt_four _
    have hr4' : r' < 4 := radius_lt_four _
    have e1 : s1 ^ 2 + c1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have e1' : s1' ^ 2 + c1' ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have e0 : s0 ^ 2 + c0 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have e0' : s0' ^ 2 + c0' ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hc0 : -1 ≤ c0 := Real.neg_one_le_cos _
    have hc0' : -1 ≤ c0' := Real.neg_one_le_cos _
    have hA : 0 < 4 + r * c0 := by nlinarith
    have hA' : 0 < 4 + r' * c0' := by nlinarith
    have hAA : 4 + r * c0 = 4 + r' * c0' := by
      have hsq : (4 + r * c0) ^ 2 = (4 + r' * c0') ^ 2 := by
        have : (4 + r * c0) ^ 2 = ((4 + r * c0) * s1) ^ 2 + ((4 + r * c0) * c1) ^ 2 := by
          linear_combination -(4 + r * c0) ^ 2 * e1
        rw [this, h1, h2]
        linear_combination (4 + r' * c0') ^ 2 * e1'
      nlinarith
    have hs1 : s1 = s1' := by
      rw [← hAA] at h1
      exact mul_left_cancel₀ hA.ne' h1
    have hc1e : c1 = c1' := by
      rw [← hAA] at h2
      exact mul_left_cancel₀ hA.ne' h2
    have hrc : r * c0 = r' * c0' := by linarith
    have hrr : r = r' := by
      have hsq : r ^ 2 = r' ^ 2 := by
        have : r ^ 2 = (r * s0) ^ 2 + (r * c0) ^ 2 := by linear_combination -r ^ 2 * e0
        rw [this, h0, hrc]
        linear_combination r' ^ 2 * e0'
      nlinarith
    have hs0 : s0 = s0' := by
      rw [← hrr] at h0
      exact mul_left_cancel₀ hrpos.ne' h0
    have hc0e : c0 = c0' := by
      rw [← hrr] at hrc
      exact mul_left_cancel₀ hrpos.ne' hrc
    obtain ⟨m, hm⟩ := exists_int_of_cos_eq_of_sin_eq hc0e hs0
    obtain ⟨n, hn⟩ := exists_int_of_cos_eq_of_sin_eq hc1e hs1
    have hpi : π ≠ 0 := Real.pi_ne_zero
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩, (radius_injective hrr).symm⟩
    · field_simp at hm
      linarith
    · field_simp at hn
      linarith
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩
    exact (torusChart_eq_of_lattice hm hn h2).symm


/-- The derivative along a line of a coordinate of a map into a Euclidean space is the
corresponding coordinate of the Fréchet derivative. -/
theorem hasDerivAt_line_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    [Fintype ι] {f : E → EuclideanSpace ℝ ι} {p : E} (hf : DifferentiableAt ℝ f p) (v : E)
    (k : ι) : HasDerivAt (fun t : ℝ => f (p + t • v) k) (fderiv ℝ f p v k) 0 := by
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h' : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 :=
    h'.comp_hasDerivAt 0 hline
  exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt 0 hcomp

/-- The torus chart is differentiable at every point. -/
theorem differentiableAt_torusChart (p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ torusChart p :=
  contDiff_torusChart.differentiable (by simp) p

/-- The derivative of the radial coordinate at the height `z` is `1 / (1 + z ^ 2)`. -/
theorem hasDerivAt_radius (z : ℝ) : HasDerivAt radius (1 / (1 + z ^ 2)) z :=
  (Real.hasDerivAt_arctan z).const_add 2

/-- The derivative of the chart at `p` in the direction `v`, coordinate by coordinate. -/
theorem fderiv_torusChart_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ torusChart p v =
      !₂[1 / (1 + p 2 ^ 2) * v 2 * Real.sin (π * p 0 / 5) +
          radius (p 2) * (Real.cos (π * p 0 / 5) * (π * v 0 / 5)),
        (1 / (1 + p 2 ^ 2) * v 2 * Real.cos (π * p 0 / 5) -
            radius (p 2) * (Real.sin (π * p 0 / 5) * (π * v 0 / 5))) * Real.sin (π * p 1 / 5) +
          (4 + radius (p 2) * Real.cos (π * p 0 / 5)) * (Real.cos (π * p 1 / 5) * (π * v 1 / 5)),
        (1 / (1 + p 2 ^ 2) * v 2 * Real.cos (π * p 0 / 5) -
            radius (p 2) * (Real.sin (π * p 0 / 5) * (π * v 0 / 5))) * Real.cos (π * p 1 / 5) -
          (4 + radius (p 2) * Real.cos (π * p 0 / 5)) *
            (Real.sin (π * p 1 / 5) * (π * v 1 / 5))] := by
  have hx : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => π * (p i + t * v i) / 5) (π * v i / 5) 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => p i + t * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    exact (h1.const_mul π).div_const 5
  have hr : HasDerivAt (fun t : ℝ => radius (p 2 + t * v 2)) (1 / (1 + p 2 ^ 2) * v 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)
    have h3 := h1.arctan.const_add 2
    simp only [zero_mul, add_zero] at h3
    exact h3
  have hA : HasDerivAt
      (fun t : ℝ => 4 + radius (p 2 + t * v 2) * Real.cos (π * (p 0 + t * v 0) / 5))
      (1 / (1 + p 2 ^ 2) * v 2 * Real.cos (π * p 0 / 5) -
        radius (p 2) * (Real.sin (π * p 0 / 5) * (π * v 0 / 5))) 0 := by
    have := (hr.mul (hx 0).cos).const_add 4
    simp only [zero_mul, add_zero] at this
    exact this.congr_deriv (by ring)
  ext k
  fin_cases k
  · have h1 := hasDerivAt_line_apply (differentiableAt_torusChart p) v 0
    have h2 := hr.mul (hx 0).sin
    simp only [zero_mul, add_zero] at h2
    simp only [torusChart_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have := h1.unique h2
    simp only [Fin.zero_eta, this]
    simp
  · have h1 := hasDerivAt_line_apply (differentiableAt_torusChart p) v 1
    have h2 := hA.mul (hx 1).sin
    simp only [zero_mul, add_zero] at h2
    simp only [torusChart_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have := h1.unique h2
    simp only [Fin.mk_one, this]
    simp
  · have h1 := hasDerivAt_line_apply (differentiableAt_torusChart p) v 2
    have h2 := hA.mul (hx 1).cos
    simp only [zero_mul, add_zero] at h2
    simp only [torusChart_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have := h1.unique h2
    simp only [Fin.reduceFinMk, this]
    simp
    ring


/-- The Jacobian determinant of the chart. -/
theorem det_fderiv_torusChart (p : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ torusChart p).det =
      (π / 5) ^ 2 * (4 + radius (p 2) * Real.cos (π * p 0 / 5)) * radius (p 2) *
        (1 / (1 + p 2 ^ 2)) := by
  have e1 : Real.sin (π * p 1 / 5) ^ 2 + Real.cos (π * p 1 / 5) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have e0 : Real.sin (π * p 0 / 5) ^ 2 + Real.cos (π * p 0 / 5) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, fderiv_torusChart_apply]
  simp
  set c0 := Real.cos (π * p 0 / 5)
  set s0 := Real.sin (π * p 0 / 5)
  set c1 := Real.cos (π * p 1 / 5)
  set s1 := Real.sin (π * p 1 / 5)
  set r := radius (p 2)
  set d := (1 + p 2 ^ 2)⁻¹
  linear_combination ((π / 5) ^ 2 * (4 + r * c0) * r * d * (s0 ^ 2 + c0 ^ 2)) * e1 +
    ((π / 5) ^ 2 * (4 + r * c0) * r * d) * e0

/-- The Jacobian determinant of the chart is positive everywhere. -/
theorem det_fderiv_torusChart_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ torusChart p).det := by
  rw [det_fderiv_torusChart]
  have hr := radius_pos (p 2)
  have hr4 := radius_lt_four (p 2)
  have hc := Real.neg_one_le_cos (π * p 0 / 5)
  have hA : 0 < 4 + radius (p 2) * Real.cos (π * p 0 / 5) := by nlinarith
  have hd : 0 < 1 / (1 + p 2 ^ 2) := by positivity
  have hpi : 0 < (π / 5) ^ 2 := by positivity
  positivity

/-- The differential of the chart is injective at every point. -/
theorem injective_fderiv_torusChart (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ torusChart p) := by
  have h :
      (fderiv ℝ torusChart p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det ≠ 0 :=
    (det_fderiv_torusChart_pos p).ne'
  have hA : (LinearMap.equivOfDetNeZero _ h : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
      (fderiv ℝ torusChart p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    LinearEquiv.coe_ofIsUnitDet _
  intro v w hvw
  apply (LinearMap.equivOfDetNeZero _ h).injective
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) => L v) hA
  have hw := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) => L w) hA
  simp only [LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe] at hv hw
  rw [hv, hw, hvw]


/-! ### The mirror -/

/-- The reflection of `ℝ³` in the plane where the first coordinate vanishes. -/
def mirror : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 0 then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv

/-- The mirror changes the sign of the first coordinate. -/
@[simp] theorem mirror_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : mirror p 0 = -p 0 := by
  simp [mirror]

/-- The mirror keeps the second coordinate. -/
@[simp] theorem mirror_apply_one (p : EuclideanSpace ℝ (Fin 3)) : mirror p 1 = p 1 := by
  simp [mirror]

/-- The mirror keeps the third coordinate. -/
@[simp] theorem mirror_apply_two (p : EuclideanSpace ℝ (Fin 3)) : mirror p 2 = p 2 := by
  simp [mirror]

/-- The mirror in coordinates. -/
theorem mirror_eq (p : EuclideanSpace ℝ (Fin 3)) : mirror p = !₂[-p 0, p 1, p 2] := by
  ext k
  fin_cases k <;> simp

/-- The mirror is an involution. -/
@[simp] theorem mirror_mirror (p : EuclideanSpace ℝ (Fin 3)) : mirror (mirror p) = p := by
  ext k
  fin_cases k <;> simp

/-- The chart intertwines the mirror of its source with the mirror of its target. -/
theorem torusChart_mirror (p : EuclideanSpace ℝ (Fin 3)) :
    torusChart (mirror p) = mirror (torusChart p) := by
  have h : -(π * p 0) / 5 = -(π * p 0 / 5) := by ring
  ext k
  fin_cases k <;> simp [h, Real.sin_neg, Real.cos_neg]

end Skein.TorusChart

/-
Curves in the Euclidean plane, and the points of the twice-punctured disc in coordinates.
-/
import Canon.Skein.TwicePuncturedDisc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Plane curves and points of the twice-punctured disc

Calculus for curves `t ↦ (f t, g t)` in the Euclidean plane given by their two coordinates, the
parametrisation of the unit circle by `t ↦ (cos 2πt, sin 2πt)`, and curves in an open subset `U`
of a normed space `E`, which is a manifold modelled on `E`: a curve `γ : ℝ → U` is smooth for
this structure as soon as it is smooth as a curve in `E`, and its differential at a parameter is
nonzero as soon as its velocity in `E` is.

Then a coordinate criterion for a point of the plane to lie in the interior of
`Skein.twicePuncturedDisc`, and four closed plane curves that stay in this interior: the circles
of radius `5 / 4` about the centres of the two holes, the circle of radius `15 / 4` about the
centre of the disc, and a figure-eight curve through the centre of the disc.
-/

open scoped Manifold ContDiff
open Real

namespace Skein

section Plane

/-- Two points of the plane agree exactly when their coordinates agree. -/
theorem euclidean_two_eq_iff {a b c d : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  rw [WithLp.toLp_injective 2 |>.eq_iff]
  simp

/-- Every point of the plane is given by its two coordinates. -/
theorem euclidean_two_eta (p : EuclideanSpace ℝ (Fin 2)) : !₂[p 0, p 1] = p := by
  ext i
  fin_cases i <;> simp

/-- The origin of the plane has coordinates `(0, 0)`. -/
theorem euclidean_two_zero : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i
  fin_cases i <;> simp

/-- The opposite of a point of the plane, in coordinates. -/
theorem neg_euclidean_two (a b : ℝ) :
    -(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[-a, -b] := by
  ext i
  fin_cases i <;> simp

/-- The distance between two points of the plane in terms of their coordinates. -/
theorem dist_euclidean_two (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A plane curve with smooth coordinates is smooth. -/
theorem contDiff_euclidean_two {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun t => (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- The velocity of a plane curve is given by the derivatives of its coordinates. -/
theorem hasDerivAt_euclidean_two {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] t := by
  have h : HasDerivAt (fun t => ![f t, g t]) ![f', g'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t h

/-- Two parameters with the same point `(cos 2πt, sin 2πt)` of the unit circle differ by an
integer. -/
theorem exists_int_eq_add_of_cos_eq_of_sin_eq {t t' : ℝ}
    (hc : cos (2 * π * t) = cos (2 * π * t')) (hs : sin (2 * π * t) = sin (2 * π * t')) :
    ∃ k : ℤ, t' = t + k := by
  have h1 : ((2 * π * t' : ℝ) : Real.Angle) = (2 * π * t : ℝ) :=
    Real.Angle.cos_sin_inj hc.symm hs.symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
  refine ⟨k, ?_⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  have h2 : 2 * π * (t' - t) = 2 * π * k := by linarith
  have h3 := mul_left_cancel₀ hpi h2
  linarith

/-- Every point `(a, b)` with `a² + b² = 1` is a point `(cos 2πt, sin 2πt)` of the unit
circle. -/
theorem exists_cos_eq_sin_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t : ℝ, cos (2 * π * t) = a ∧ sin (2 * π * t) = b := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]
  have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hn
    exact zero_ne_one hn
  have hpi : (2 * π) ≠ 0 := by positivity
  refine ⟨Complex.arg ⟨a, b⟩ / (2 * π), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hpi, Complex.cos_arg h0, hn, div_one]
  · rw [mul_div_cancel₀ _ hpi, Complex.sin_arg, hn, div_one]

end Plane

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : TopologicalSpace.Opens E}

/-- A curve in an open subset of a normed space which is smooth as a curve in the normed space is
a smooth map into the open subset. -/
theorem contMDiff_of_contDiff_coe {γ : ℝ → U} (h : ContDiff ℝ ∞ fun t => (γ t : E)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ :=
  (ContMDiff.subtypeVal_comp_iff U γ).1 (contMDiff_iff_contDiff.2 h)

/-- A curve in an open subset of a normed space whose velocity in the normed space is nonzero at
a parameter has a nonzero differential there. -/
theorem mfderiv_ne_zero_of_hasDerivAt_coe {γ : ℝ → U} {v : E} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) (h : HasDerivAt (fun t => (γ t : E)) v t)
    (hv : v ≠ 0) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ≠ 0 := by
  intro h0
  have hval : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) (γ t) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Subtype.val ∘ γ) t = 0 := by
    rw [mfderiv_comp t hval hγ, h0]
    exact ContinuousLinearMap.comp_zero _
  have hf : fderiv ℝ (fun t => (γ t : E)) t = 0 := by
    rw [← mfderiv_eq_fderiv]
    exact hcomp
  have hd : deriv (fun t => (γ t : E)) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, hf]
    rfl
  rw [h.deriv] at hd
  exact hv hd

end Opens

section Disc

open TopologicalSpace

/-- A point `(a, b)` of the plane with `a² + b² < 16`, `(a + 2)² + b² > 1` and
`(a - 2)² + b² > 1` lies in the interior of the twice-punctured disc. -/
theorem mk_mem_interior_twicePuncturedDisc {a b : ℝ} (h : a ^ 2 + b ^ 2 < 16)
    (h₁ : 1 < (a + 2) ^ 2 + b ^ 2) (h₂ : 1 < (a - 2) ^ 2 + b ^ 2) :
    !₂[a, b] ∈ Opens.interior twicePuncturedDisc := by
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin 2) |
      ‖p‖ < 4 ∧ 1 < dist p !₂[-2, 0] ∧ 1 < dist p !₂[2, 0]} :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)))
  refine interior_maximal (s := twicePuncturedDisc) (fun p hp => ?_) hU ⟨?_, ?_, ?_⟩
  · exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    norm_num
    exact h
  · rw [dist_euclidean_two, Real.lt_sqrt (by norm_num)]
    linarith
  · rw [dist_euclidean_two, Real.lt_sqrt (by norm_num)]
    linarith

/-- The centre of the disc lies in the interior of the twice-punctured disc. -/
theorem zero_mem_interior_twicePuncturedDisc :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Opens.interior twicePuncturedDisc := by
  rw [← euclidean_two_zero]
  exact mk_mem_interior_twicePuncturedDisc (by norm_num) (by norm_num) (by norm_num)

/-- The circle of radius `5 / 4` about the centre `(-2, 0)` of the first hole lies in the
interior of the twice-punctured disc. -/
theorem circle_neg_two_mem_interior_twicePuncturedDisc (θ : ℝ) :
    !₂[-2 + 5 / 4 * cos θ, 5 / 4 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ]

/-- The circle of radius `5 / 4` about the centre `(2, 0)` of the second hole lies in the
interior of the twice-punctured disc. -/
theorem circle_two_mem_interior_twicePuncturedDisc (θ : ℝ) :
    !₂[2 + 5 / 4 * cos θ, 5 / 4 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ]

/-- The circle of radius `15 / 4` about the centre of the disc lies in the interior of the
twice-punctured disc. -/
theorem circle_zero_mem_interior_twicePuncturedDisc (θ : ℝ) :
    !₂[15 / 4 * cos θ, 15 / 4 * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;>
    nlinarith [neg_one_le_cos θ, cos_le_one θ]

/-- The figure-eight curve `θ ↦ (10 / 3 sin θ, 10 / 3 sin θ cos θ)` lies in the interior of the
twice-punctured disc. -/
theorem eight_mem_interior_twicePuncturedDisc (θ : ℝ) :
    !₂[10 / 3 * sin θ, 10 / 3 * sin θ * cos θ] ∈ Opens.interior twicePuncturedDisc := by
  have h := sin_sq_add_cos_sq θ
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith
  have hs₁ := sin_le_one θ
  have hs₂ := neg_one_le_sin θ
  have key : (10 / 3 * sin θ * cos θ) ^ 2 = 100 / 9 * sin θ ^ 2 * (1 - sin θ ^ 2) := by
    rw [mul_pow, hc]
    ring
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
  · rw [key]
    nlinarith [sq_nonneg (1 - sin θ ^ 2)]
  · rw [key]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + sin θ)
      (mul_nonneg (sq_nonneg (sin θ + 1 / 3)) (by linarith : (0 : ℝ) ≤ 5 / 3 - sin θ))]
  · rw [key]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - sin θ)
      (mul_nonneg (sq_nonneg (sin θ - 1 / 3)) (by linarith : (0 : ℝ) ≤ 5 / 3 + sin θ))]

end Disc

end Skein

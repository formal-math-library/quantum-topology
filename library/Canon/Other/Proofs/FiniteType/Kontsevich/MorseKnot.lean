import Canon.Other.Proofs.Knot.KnotType
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Morse links and the hump

Space is read as `ℂ × ℝ`: the first two coordinates of a point form the complex number `z`, the
third one is the height `t`. A link is Morse when the height has only non-degenerate critical
points on it. The hump is a plane unknot whose height has two maxima and two minima; it is the
correction term in the normalisations of the Kontsevich integral.
-/

noncomputable section

open scoped ContDiff
open Real Set

namespace Canon

namespace Kontsevich

/-- The height of a point of space: its third coordinate. -/
def height (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 2

/-- The horizontal position of a point of space, `x + iy`. -/
def horizontal (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨p 0, p 1⟩

end Kontsevich

open Kontsevich

namespace Link

/-- A Morse link: at every critical point of the height on each component, the second derivative
of the height is non-zero.

-/
def IsMorse (L : Link) : Prop :=
  ∀ i s, deriv (height ∘ L.curve i) s = 0 → deriv (deriv (height ∘ L.curve i)) s ≠ 0

lemma contDiff_height (L : Link) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (height ∘ L.curve i) :=
  contDiff_euclidean.1 (L.smooth i) 2

lemma periodic_height (L : Link) (i : Fin L.numComponents) :
    Function.Periodic (height ∘ L.curve i) 1 := fun s => by
  simp [Function.comp, L.periodic i s]

/-- On a Morse link each component has only finitely many critical points in one period. -/
lemma IsMorse.finite_criticalPoints {L : Link} (hL : L.IsMorse) (i : Fin L.numComponents) :
    {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ L.curve i) s = 0}.Finite := by
  set f := deriv (height ∘ L.curve i)
  have hf : ContDiff ℝ ∞ f := (contDiff_infty_iff_deriv.1 (L.contDiff_height i)).2
  have hcl : IsClosed {s | f s = 0} := isClosed_eq hf.continuous continuous_const
  have hd : IsDiscrete (Icc (0 : ℝ) 1 ∩ {s | f s = 0}) := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    have h := ((hf.differentiable (by simp) x).hasDerivAt.eventually_ne (c := 0) (hL i x hx.2))
    filter_upwards [h] with y hy hy'
    exact hy hy'.2
  exact ((isCompact_Icc.inter_right hcl).finite hd).subset
    fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2⟩

end Link

namespace Knot

/-- The number of critical points of the height on one turn of a knot.

-/
def numCriticalPoints (K : Knot) : ℕ :=
  {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ K.curve) s = 0}.ncard

end Knot

namespace Kontsevich

/-- The curve `(cos θ, 0, sin θ + cos² θ)` with `θ = 2πs`. -/
def humpCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (2 * π * s), 0, sin (2 * π * s) + cos (2 * π * s) ^ 2]

lemma contDiff_humpCurve : ContDiff ℝ ∞ humpCurve := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [humpCurve] <;> fun_prop

lemma hasDerivAt_humpCurve (s : ℝ) :
    HasDerivAt (fun u => humpCurve u 0) (-sin (2 * π * s) * (2 * π)) s ∧
    HasDerivAt (fun u => humpCurve u 2)
      (cos (2 * π * s) * (1 - 2 * sin (2 * π * s)) * (2 * π)) s := by
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  refine ⟨by simpa [humpCurve] using ha.cos, ?_⟩
  exact ((ha.sin.add (ha.cos.pow 2)).congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
    (by simp [humpCurve, Filter.EventuallyEq])

lemma deriv_humpCurve_ne_zero (s : ℝ) : deriv humpCurve s ≠ 0 := by
  intro h0
  have hs := (contDiff_humpCurve.differentiable (by simp) s).hasDerivAt
  have hj : ∀ j : Fin 3, HasDerivAt (fun u => humpCurve u j) 0 s := fun j => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hs
    rw [h0, map_zero] at h
    exact h
  have e0 := (hj 0).unique (hasDerivAt_humpCurve s).1
  have e2 := (hj 2).unique (hasDerivAt_humpCurve s).2
  have := sin_sq_add_cos_sq (2 * π * s)
  simp_all [pi_ne_zero]

/-- The hump as a link. -/
def humpLink : Link where
  numComponents := 1
  curve _ := humpCurve
  smooth _ := contDiff_humpCurve
  periodic _ s := by
    ext j; fin_cases j <;> simp [humpCurve, mul_add, cos_add_two_pi, sin_add_two_pi]
  deriv_ne_zero _ := deriv_humpCurve_ne_zero
  eq_imp i j s t hst := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have h0 : cos (2 * π * s) = cos (2 * π * t) := by
      simpa [humpCurve] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst
    have h2 : sin (2 * π * s) = sin (2 * π * t) := by
      simpa [humpCurve, h0] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hst
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj h0 h2 : ((2 * π * s : ℝ) : Real.Angle) = (2 * π * t : ℝ))
    refine ⟨-k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_⟩
    push_cast
    linear_combination -hk

/-- The hump: an unknot in a vertical plane whose height has two local maxima and two local
minima.

-/
def hump : Knot := ⟨humpLink, rfl⟩

end Kontsevich

end Canon

/-
Three polynomial curves in Euclidean 3-space: a node, a point of tangency and a triple point.
-/
import Canon.Lemmas.Knot.SingularCurves
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Polynomial curves with a node, a tangency and a triple point

Three curves `ℝ → ℝ³` given by polynomials, each passing through the origin more than once:

* `Manifold.nodalCubic`: `t ↦ (t² - 1, t (t² - 1), 0)` passes through the origin at `t = ± 1`
  with the independent velocities `(2, 2, 0)` and `(-2, 2, 0)`;
* `Manifold.tacnodeCurve`: `t ↦ (t² - 1, t (t² - 1)², 0)` passes through the origin at `t = ± 1`
  with the parallel velocities `(2, 0, 0)` and `(-2, 0, 0)`;
* `Manifold.tripleCurve`: `t ↦ (t (t² - 1), t² (t² - 1), 0)` passes through the origin at
  `t = 0, 1, -1` with pairwise independent velocities.

For each of them the file gives the velocity, the parameters sent to the origin, and the
linear dependence or independence of the velocities there.
-/

open scoped ContDiff

noncomputable section

namespace Manifold

/-- The nodal cubic `t ↦ (t² - 1, t (t² - 1), 0)`. -/
def nodalCubic (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[t ^ 2 - 1, t * (t ^ 2 - 1), 0]

/-- The curve `t ↦ (t² - 1, t (t² - 1)², 0)`, which touches itself at the origin. -/
def tacnodeCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[t ^ 2 - 1, t * (t ^ 2 - 1) ^ 2, 0]

/-- The curve `t ↦ (t (t² - 1), t² (t² - 1), 0)`, which passes three times through the
origin. -/
def tripleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t * (t ^ 2 - 1), t ^ 2 * (t ^ 2 - 1), 0]

/-- The derivative of `s ↦ s² - 1`. -/
theorem hasDerivAt_sq_sub_one (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * t) t := by
  simpa using (hasDerivAt_pow 2 t).sub_const 1

/-! ### The nodal cubic -/

/-- The velocity of the nodal cubic at `t` is `(2t, 3t² - 1, 0)`. -/
theorem hasDerivAt_nodalCubic (t : ℝ) :
    HasDerivAt nodalCubic (!₂[2 * t, 3 * t ^ 2 - 1, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_sq_sub_one t
  · have h : HasDerivAt (fun s : ℝ => s * (s ^ 2 - 1)) (3 * t ^ 2 - 1) t :=
      ((hasDerivAt_id' t).mul (hasDerivAt_sq_sub_one t)).congr_deriv (by ring)
    exact h
  · exact hasDerivAt_const t (0 : ℝ)

/-- The nodal cubic is at the origin exactly at the parameters `1` and `-1`. -/
theorem nodalCubic_preimage_zero : nodalCubic ⁻¹' {0} = {1, -1} := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · intro h
    have h0 : t ^ 2 - 1 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (t - 1) * (t + 1) = 0 := by ring_nf; ring_nf at h0; linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;>
    · ext i
      fin_cases i <;> simp [nodalCubic]

/-- The velocities of the two branches of the nodal cubic through the origin are linearly
independent. -/
theorem linearIndependent_deriv_nodalCubic :
    LinearIndependent ℝ ![deriv nodalCubic 1, deriv nodalCubic (-1)] := by
  rw [(hasDerivAt_nodalCubic 1).deriv, (hasDerivAt_nodalCubic (-1)).deriv]
  apply Knot.linearIndependent_two
  intro x y h
  have h0 := h 0
  have h1 := h 1
  simp at h0 h1
  constructor <;> linarith

/-- Two different parameters have the same image under the nodal cubic only at the origin. -/
theorem nodalCubic_eq_zero_of_eq {s t : ℝ} (h : nodalCubic s = nodalCubic t) (hst : s ≠ t) :
    nodalCubic s = 0 := by
  have h0 : s ^ 2 - 1 = t ^ 2 - 1 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : s * (s ^ 2 - 1) = t * (t ^ 2 - 1) := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (s - t) * (s ^ 2 - 1) = 0 := by rw [sub_mul, h1, h0]; ring
  have h3 : s ^ 2 - 1 = 0 := by
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact absurd (sub_eq_zero.1 h4) hst
    · exact h4
  ext i
  fin_cases i <;> simp [nodalCubic, h3]

/-! ### The curve with a point of tangency -/

/-- The velocity of `tacnodeCurve` at `t` is `(2t, (t² - 1)² + 4t² (t² - 1), 0)`. -/
theorem hasDerivAt_tacnodeCurve (t : ℝ) :
    HasDerivAt tacnodeCurve
      (!₂[2 * t, (t ^ 2 - 1) ^ 2 + 4 * t ^ 2 * (t ^ 2 - 1), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_sq_sub_one t
  · have h : HasDerivAt (fun s : ℝ => s * (s ^ 2 - 1) ^ 2)
        ((t ^ 2 - 1) ^ 2 + 4 * t ^ 2 * (t ^ 2 - 1)) t :=
      ((hasDerivAt_id' t).mul ((hasDerivAt_sq_sub_one t).pow 2)).congr_deriv
        (by simp only [Pi.pow_apply]; norm_num; ring)
    exact h
  · exact hasDerivAt_const t (0 : ℝ)

/-- The curve `tacnodeCurve` is at the origin exactly at the parameters `1` and `-1`. -/
theorem tacnodeCurve_preimage_zero : tacnodeCurve ⁻¹' {0} = {1, -1} := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · intro h
    have h0 : t ^ 2 - 1 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (t - 1) * (t + 1) = 0 := by ring_nf; ring_nf at h0; linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;>
    · ext i
      fin_cases i <;> simp [tacnodeCurve]

/-- The velocities of the two branches of `tacnodeCurve` through the origin are parallel. -/
theorem not_linearIndependent_deriv_tacnodeCurve :
    ¬ LinearIndependent ℝ ![deriv tacnodeCurve 1, deriv tacnodeCurve (-1)] := by
  rw [(hasDerivAt_tacnodeCurve 1).deriv, (hasDerivAt_tacnodeCurve (-1)).deriv]
  apply Knot.not_linearIndependent_of_add_eq_zero
  ext i
  fin_cases i <;> simp

/-- The velocities of `tacnodeCurve` at its two passages through the origin are not zero. -/
theorem deriv_tacnodeCurve_ne_zero :
    deriv tacnodeCurve 1 ≠ 0 ∧ deriv tacnodeCurve (-1) ≠ 0 := by
  rw [(hasDerivAt_tacnodeCurve 1).deriv, (hasDerivAt_tacnodeCurve (-1)).deriv]
  constructor
  · intro h
    have h0 : (2 : ℝ) * 1 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num at h0
  · intro h
    have h0 : (2 : ℝ) * (-1) = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num at h0

/-! ### The curve with a triple point -/

/-- The velocity of `tripleCurve` at `t` is `(3t² - 1, 4t³ - 2t, 0)`. -/
theorem hasDerivAt_tripleCurve (t : ℝ) :
    HasDerivAt tripleCurve
      (!₂[3 * t ^ 2 - 1, 4 * t ^ 3 - 2 * t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h : HasDerivAt (fun s : ℝ => s * (s ^ 2 - 1)) (3 * t ^ 2 - 1) t :=
      ((hasDerivAt_id' t).mul (hasDerivAt_sq_sub_one t)).congr_deriv (by ring)
    exact h
  · have h : HasDerivAt (fun s : ℝ => s ^ 2 * (s ^ 2 - 1)) (4 * t ^ 3 - 2 * t) t :=
      ((hasDerivAt_pow 2 t).mul (hasDerivAt_sq_sub_one t)).congr_deriv (by norm_num; ring)
    exact h
  · exact hasDerivAt_const t (0 : ℝ)

/-- The curve `tripleCurve` is at the origin exactly at the parameters `0`, `1` and `-1`. -/
theorem tripleCurve_preimage_zero : tripleCurve ⁻¹' {0} = {0, 1, -1} := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · intro h
    have h0 : t * (t ^ 2 - 1) = 0 := congrFun (congrArg WithLp.ofLp h) 0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl h1
    · have h2 : (t - 1) * (t + 1) = 0 := by ring_nf; ring_nf at h1; linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;>
    · ext i
      fin_cases i <;> simp [tripleCurve]

/-- The velocities of `tripleCurve` at the parameters `0` and `1` are linearly independent. -/
theorem linearIndependent_deriv_tripleCurve :
    LinearIndependent ℝ ![deriv tripleCurve 0, deriv tripleCurve 1] := by
  rw [(hasDerivAt_tripleCurve 0).deriv, (hasDerivAt_tripleCurve 1).deriv]
  apply Knot.linearIndependent_two
  intro x y h
  have h0 := h 0
  have h1 := h 1
  simp at h0 h1
  norm_num at h0 h1
  constructor <;> linarith

end Manifold

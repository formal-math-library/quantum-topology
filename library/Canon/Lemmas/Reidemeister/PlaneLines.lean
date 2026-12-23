/-
Lines in the plane: intersection parameters and the order of the crossings on three lines.
-/
import Canon.Diagram.Plane

/-!
# Lines in the plane and the triple-point event

A line in the plane is given by a base point `p` and a direction `d`; its points are `p + s • d`.
For two lines with independent directions the parameter of the common point on the first line is
`Reidemeister.lineParam`.  For three lines that are pairwise not parallel the three common points
are compared, on each line, by `Reidemeister.tripleDet`: the difference of the two parameters on a
line is `tripleDet` divided by two determinants of directions.  In particular all three orders
change together when `tripleDet` changes sign, which is what happens when a moving edge of a
polygon sweeps over a crossing of two other edges.

## Main results

* `Reidemeister.lineParam_spec`, `Reidemeister.lineParam_unique`: the common point of two lines.
* `Reidemeister.lineParam_sub_lineParam`: the difference of the parameters of the two crossings
  on a line.
* `Reidemeister.tripleDet_rotate`, `Reidemeister.tripleDet_swap`: the symmetries of `tripleDet`.
* `Reidemeister.tripleDet_eq_of_mem`: `tripleDet` measures how far the first line is from the
  common point of the other two.
-/

open Diagram

namespace Reidemeister

/-- The determinant is additive in its first argument. -/
theorem planeDet_add_left (u v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (u + v) w = planeDet u w + planeDet v w := by
  simp [planeDet]; ring

/-- The determinant is additive in its second argument. -/
theorem planeDet_add_right (u v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (v + w) = planeDet u v + planeDet u w := by
  simp [planeDet]; ring

/-- The determinant is subtractive in its first argument. -/
theorem planeDet_sub_left (u v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (u - v) w = planeDet u w - planeDet v w := by
  simp [planeDet]; ring

/-- The determinant is subtractive in its second argument. -/
theorem planeDet_sub_right (u v w : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (v - w) = planeDet u v - planeDet u w := by
  simp [planeDet]; ring

/-- The determinant is homogeneous in its first argument. -/
theorem planeDet_smul_left (c : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    planeDet (c • u) w = c * planeDet u w := by
  simp [planeDet]; ring

/-- The determinant is homogeneous in its second argument. -/
theorem planeDet_smul_right (c : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (c • w) = c * planeDet u w := by
  simp [planeDet]; ring

/-- The determinant of a vector with itself vanishes. -/
theorem planeDet_self (u : EuclideanSpace ℝ (Fin 2)) : planeDet u u = 0 := by
  simp [planeDet]; ring

/-- The determinant changes sign when its arguments are exchanged. -/
theorem planeDet_swap (u w : EuclideanSpace ℝ (Fin 2)) : planeDet w u = -planeDet u w := by
  simp [planeDet]; ring

/-- The determinant with the zero vector on the left vanishes. -/
theorem planeDet_zero_left (w : EuclideanSpace ℝ (Fin 2)) : planeDet 0 w = 0 := by
  simp [planeDet]

/-- The determinant with the zero vector on the right vanishes. -/
theorem planeDet_zero_right (u : EuclideanSpace ℝ (Fin 2)) : planeDet u 0 = 0 := by
  simp [planeDet]

/-- Cramer's rule in the plane: every vector is expressed through two others by determinants. -/
theorem planeDet_smul_eq (u w x : EuclideanSpace ℝ (Fin 2)) :
    planeDet u w • x = planeDet x w • u + planeDet u x • w := by
  ext i; fin_cases i <;> simp [planeDet] <;> ring

/-- The parameter, on the line through `p` with direction `d`, of its common point with the line
through `q` with direction `e`.  It is meant for independent directions; for parallel lines it
is `0`. -/
noncomputable def lineParam (p d q e : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planeDet (q - p) e / planeDet d e

/-- Two lines with independent directions meet at the point given by `lineParam` on either line. -/
theorem lineParam_spec {p d q e : EuclideanSpace ℝ (Fin 2)} (h : planeDet d e ≠ 0) :
    p + lineParam p d q e • d = q + lineParam q e p d • e := by
  have h' : planeDet e d ≠ 0 := by rw [planeDet_swap]; exact neg_ne_zero.mpr h
  have key := planeDet_smul_eq d e (q - p)
  have e1 : lineParam p d q e • d = (planeDet d e)⁻¹ • (planeDet (q - p) e • d) := by
    rw [smul_smul, lineParam, div_eq_inv_mul]
  have e2 : lineParam q e p d • e = -((planeDet d e)⁻¹ • (planeDet d (q - p) • e)) := by
    rw [smul_smul, lineParam, ← neg_smul]
    congr 1
    rw [planeDet_swap d e, planeDet_sub_left, planeDet_sub_right, planeDet_swap d p,
      planeDet_swap d q]
    field_simp
    ring
  have e3 : q - p = (planeDet d e)⁻¹ • (planeDet (q - p) e • d) +
      (planeDet d e)⁻¹ • (planeDet d (q - p) • e) := by
    rw [← smul_add, ← key, smul_smul, inv_mul_cancel₀ h, one_smul]
  rw [e1, e2]
  calc p + (planeDet d e)⁻¹ • (planeDet (q - p) e • d)
      = p + ((q - p) - (planeDet d e)⁻¹ • (planeDet d (q - p) • e)) := by
        congr 1
        exact eq_sub_of_add_eq e3.symm
    _ = q + -((planeDet d e)⁻¹ • (planeDet d (q - p) • e)) := by abel

/-- The parameters of a common point of two lines with independent directions are those given by
`lineParam`. -/
theorem lineParam_unique {p d q e : EuclideanSpace ℝ (Fin 2)} (h : planeDet d e ≠ 0) {s t : ℝ}
    (hst : p + s • d = q + t • e) : s = lineParam p d q e ∧ t = lineParam q e p d := by
  have h' : planeDet e d ≠ 0 := by rw [planeDet_swap]; exact neg_ne_zero.mpr h
  have h1 := congrArg (fun x => planeDet x e) hst
  have h2 := congrArg (fun x => planeDet x d) hst
  simp only [planeDet_add_left, planeDet_smul_left, planeDet_self, mul_zero, add_zero] at h1 h2
  constructor
  · rw [lineParam, planeDet_sub_left, eq_div_iff h]
    linarith
  · rw [lineParam, planeDet_sub_left, eq_div_iff h']
    linarith

/-- The concurrency determinant of three lines, each given by a base point and a direction.  It is
unchanged by a cyclic permutation of the lines and changes sign under a transposition; for lines
that are pairwise not parallel it vanishes exactly when they pass through one point. -/
def tripleDet (p₀ d₀ p₁ d₁ p₂ d₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planeDet p₀ d₀ * planeDet d₁ d₂ + planeDet p₁ d₁ * planeDet d₂ d₀ +
    planeDet p₂ d₂ * planeDet d₀ d₁

/-- `tripleDet` is invariant under a cyclic permutation of the three lines. -/
theorem tripleDet_rotate (p₀ d₀ p₁ d₁ p₂ d₂ : EuclideanSpace ℝ (Fin 2)) :
    tripleDet p₁ d₁ p₂ d₂ p₀ d₀ = tripleDet p₀ d₀ p₁ d₁ p₂ d₂ := by
  simp only [tripleDet]; ring

/-- `tripleDet` changes sign when the last two lines are exchanged. -/
theorem tripleDet_swap (p₀ d₀ p₁ d₁ p₂ d₂ : EuclideanSpace ℝ (Fin 2)) :
    tripleDet p₀ d₀ p₂ d₂ p₁ d₁ = -tripleDet p₀ d₀ p₁ d₁ p₂ d₂ := by
  simp only [tripleDet, planeDet]; ring

/-- The difference of the parameters, on the first of three lines, of its common points with the
second and with the third line. -/
theorem lineParam_sub_lineParam {p₀ d₀ p₁ d₁ p₂ d₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : planeDet d₀ d₁ ≠ 0) (h₂ : planeDet d₀ d₂ ≠ 0) :
    lineParam p₀ d₀ p₁ d₁ - lineParam p₀ d₀ p₂ d₂ =
      -tripleDet p₀ d₀ p₁ d₁ p₂ d₂ / (planeDet d₀ d₁ * planeDet d₀ d₂) := by
  rw [lineParam, lineParam, div_sub_div _ _ h₁ h₂]
  congr 1
  simp only [tripleDet, planeDet]
  simp
  ring

/-- `tripleDet` measures how far the first line is from the common point `x` of the other two. -/
theorem tripleDet_eq_of_mem {p₀ d₀ p₁ d₁ p₂ d₂ x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : planeDet (x - p₁) d₁ = 0) (h₂ : planeDet (x - p₂) d₂ = 0) :
    tripleDet p₀ d₀ p₁ d₁ p₂ d₂ = planeDet (p₀ - x) d₀ * planeDet d₁ d₂ := by
  rw [planeDet_sub_left] at h₁ h₂
  have e₁ : planeDet p₁ d₁ = planeDet x d₁ := by linarith
  have e₂ : planeDet p₂ d₂ = planeDet x d₂ := by linarith
  rw [tripleDet, e₁, e₂]
  simp only [planeDet]
  simp
  ring

end Reidemeister

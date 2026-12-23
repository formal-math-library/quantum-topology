/-
The edges of the standard simplex as paths.
-/
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The edges of the standard simplex

The edge of the standard simplex in `Fin n → ℝ` from the `a`-th to the `b`-th vertex is
parametrised by the unit interval (`AbstractSimplicialComplex.edgePoint`).  Its points make up
the closed face of the two vertices (`AbstractSimplicialComplex.edgePoint_mem_closedFace`,
`AbstractSimplicialComplex.eq_edgePoint_of_mem_closedFace`), and the path has the constant
derivative `Pi.single b 1 - Pi.single a 1` (`AbstractSimplicialComplex.hasDerivAt_edgePoint`).
-/

open Set

namespace AbstractSimplicialComplex

/-- The point with parameter `τ` of the segment from the `a`-th to the `b`-th vertex of the
standard simplex. -/
def edgePoint {n : ℕ} (a b : Fin n) (τ : ℝ) : Fin n → ℝ :=
  (1 - τ) • Pi.single a 1 + τ • Pi.single b 1

/-- The coordinates of a point of an edge of the standard simplex. -/
theorem edgePoint_apply {n : ℕ} (a b : Fin n) (τ : ℝ) (i : Fin n) :
    edgePoint a b τ i =
      (1 - τ) * (Pi.single a 1 : Fin n → ℝ) i + τ * (Pi.single b 1 : Fin n → ℝ) i :=
  rfl

/-- The coordinate at the end vertex of a point of the segment between two distinct vertices
is its parameter. -/
theorem edgePoint_apply_right {n : ℕ} {a b : Fin n} (hab : a ≠ b) (τ : ℝ) :
    edgePoint a b τ b = τ := by
  simp [edgePoint, hab.symm]

/-- The point with parameter `1 - τ` of the edge from `a` to `b` is the point with parameter `τ`
of the edge from `b` to `a`. -/
theorem edgePoint_one_sub {n : ℕ} (a b : Fin n) (τ : ℝ) :
    edgePoint a b (1 - τ) = edgePoint b a τ := by
  rw [edgePoint, edgePoint, sub_sub_cancel, add_comm]

/-- The segment from the `a`-th to the `b`-th vertex of the standard simplex lies in the closed
face spanned by the two vertices. -/
theorem edgePoint_mem_closedFace {n : ℕ} (a b : Fin n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    edgePoint a b τ ∈ closedFace ({a, b} : Finset (Fin n)) :=
  convex_closedFace {a, b} (single_mem_closedFace (by simp)) (single_mem_closedFace (by simp))
    (sub_nonneg.2 hτ.2) hτ.1 (by ring)

/-- A point of the closed face of an edge of the standard simplex is the point of the edge whose
parameter is its second coordinate. -/
theorem eq_edgePoint_of_mem_closedFace {n : ℕ} {a b : Fin n} (hab : a ≠ b) {y : Fin n → ℝ}
    (hy : y ∈ closedFace ({a, b} : Finset (Fin n))) :
    y = edgePoint a b (y b) ∧ y b ∈ Icc (0 : ℝ) 1 := by
  have hsum : y a + y b = 1 := by
    rw [← hy.1.2]
    refine (Fintype.sum_eq_add a b hab fun i hi => hy.2 i ?_).symm
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact hi
  refine ⟨?_, hy.1.1 b, by linarith [hy.1.1 a]⟩
  funext i
  rw [edgePoint_apply]
  by_cases hia : i = a
  · subst hia
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hab]
    linarith
  · by_cases hib : i = b
    · subst hib
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hia]
      ring
    · rw [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hy.2 i]
      · ring
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hia, hib⟩

/-- The segment from the `a`-th to the `b`-th vertex of the standard simplex, as a path, has the
derivative `Pi.single b 1 - Pi.single a 1`. -/
theorem hasDerivAt_edgePoint {n : ℕ} (a b : Fin n) (r : ℝ) :
    HasDerivAt (edgePoint a b) (Pi.single b 1 - Pi.single a 1 : Fin n → ℝ) r := by
  have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) • (Pi.single a 1 : Fin n → ℝ))
      ((-1 : ℝ) • (Pi.single a 1 : Fin n → ℝ)) r :=
    ((hasDerivAt_id r).const_sub 1).smul_const _
  have h2 : HasDerivAt (fun τ : ℝ => τ • (Pi.single b 1 : Fin n → ℝ))
      ((1 : ℝ) • (Pi.single b 1 : Fin n → ℝ)) r :=
    (hasDerivAt_id r).smul_const _
  have h3 := h1.add h2
  have e : (-1 : ℝ) • (Pi.single a 1 : Fin n → ℝ) + (1 : ℝ) • Pi.single b 1 =
      Pi.single b 1 - Pi.single a 1 := by
    rw [neg_one_smul, one_smul]
    abel
  rw [e] at h3
  exact h3

end AbstractSimplicialComplex

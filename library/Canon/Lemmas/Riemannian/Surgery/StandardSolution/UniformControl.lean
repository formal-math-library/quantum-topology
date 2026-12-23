/-
Uniform control of standard solutions before time one.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.UpperBound

/-!
# Uniform control of standard solutions before time one

With `|∂R| ≤ C R²` at high curvature and bounded curvature at bounded distance, the curvature of
standard solutions is bounded up to every `θ < 1` by one constant, since far out it tends to
`1 / (1 - t)`.

* `Riemannian.IsStandardSolution.exists_uniform_derivSq_zero_le`: the bound of the curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

set_option maxSynthPendingDepth 3

namespace Riemannian.IsStandardSolution

open Coord StandardCap

variable {ι : Type*} {G : ι → ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T : ι → ℝ}
  {θ C₀ Q₀ : ℝ}

/-- The curvature of a standard solution is bounded by the scalar curvature. -/
theorem derivSq_zero_le_sq_scal {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T t : ℝ}
    (h : IsStandardSolution G T) (ht : t ∈ Ico 0 T) (y : Space 3) :
    0 ≤ scal (G t) y ∧ derivSq (G t) 0 y ≤ scal (G t) y ^ 2 := by
  have hm := h.isFlowOn.isMetricOn t
  obtain ⟨hR, -, hN⟩ :=
    ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg hm (mem_univ y) (h.nonneg t ht y)
  exact ⟨hR, (curvatureNormSq_eq_derivSq_zero hm (mem_univ y)).symm.le.trans hN⟩

/-- **The uniform bound of the curvature.** The bound `Q` of `hdist` is any one above `Q₀` and
`1 / (1 - θ) + 1`, the bound of the scalar curvature far out. -/
theorem exists_uniform_derivSq_zero_le (hθ : θ < 1) {Q : ℝ} (hC₀ : 0 < C₀) (hQ₀ : Q₀ ≤ Q)
    (hQθ : 1 / (1 - θ) + 1 ≤ Q) (h : ∀ i, IsStandardSolution (G i) (T i))
    (hderiv : ∀ i, ∀ t ∈ Ioo 0 (T i), ∀ y, Q₀ < scal (G i t) y → ∀ d,
      HasDerivAt (fun s => scal (G i s) y) d t → |d| ≤ C₀ * scal (G i t) y ^ 2)
    (hdist : ∀ L, ∃ Φ, ∀ i, ∀ t ∈ Ico 0 (T i), t ≤ θ → ∀ x y : Space 3,
      scal (G i t) x ≤ 2 * Q →
      (∀ s ∈ Icc (0 : ℝ) 1, G i t (x + s • (y - x)) (y - x) (y - x) ≤ L) →
      scal (G i t) y ≤ Φ) :
    ∃ K, ∀ i, ∀ t ∈ Ico 0 (T i), t ≤ θ → ∀ y, derivSq (G i t) 0 y ≤ K := by
  have hQ : 0 < Q := by
    have : 0 < 1 / (1 - θ) := one_div_pos.2 (by linarith)
    linarith
  obtain ⟨K, hK⟩ := exists_uniform_scal_le h hC₀ hQ hQ₀ hderiv (θ := θ) (fun K τ hτ => by
    obtain ⟨A, hA⟩ := exists_abs_scal_sub_le_exp (hτ.2.trans_lt hθ) (K ^ 2)
    obtain ⟨D, -, hD⟩ := exists_mul_exp_neg_radius_le (n := 3) A (inv_pos.2 two_pos) one_pos
    refine ⟨D, fun i hT hK y hy => ?_⟩
    have hb : ∀ s ∈ Icc 0 τ, ∀ z, derivSq (G i s) 0 z ≤ K ^ 2 := fun s hs z => by
      obtain ⟨h1, h2⟩ := (h i).derivSq_zero_le_sq_scal ⟨hs.1, hs.2.trans_lt hT⟩ z
      exact h2.trans (pow_le_pow_left₀ h1 (hK s hs z) 2)
    have h1 := (le_abs_self _).trans ((hA (G i) (T i) (h i) hT hb τ (right_mem_Icc.2 hτ.1) y).trans
      (hD y hy))
    have h2 : 1 / (1 - τ) ≤ 1 / (1 - θ) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [hτ.2])
    linarith) hdist
  exact ⟨K ^ 2, fun i t ht htθ y => ((h i).derivSq_zero_le_sq_scal ht y).2.trans
    (pow_le_pow_left₀ ((h i).derivSq_zero_le_sq_scal ht y).1 (hK i t ht htθ y) 2)⟩

end Riemannian.IsStandardSolution

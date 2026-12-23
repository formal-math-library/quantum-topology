/-
Up to dimension three nonnegative sectional curvature is a nonnegative curvature operator.
-/
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Lemmas.Riemannian.Surgery.Harnack.InitialTime
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Interpolation

/-!
# The curvature operator up to dimension three

Up to dimension three every bivector is simple.

* `TensorCalc.exists_eq_simple_of_le_three`: an antisymmetric matrix of size at most three is
  `u ⊗ v - v ⊗ u`.
* `Riemannian.Global.isNonnegOperator_curvatureOperator_of_le_three`: with nonnegative sectional
  curvature the curvature operator is nonnegative.
-/

open scoped Manifold ContDiff Topology
open Set Function Finset TensorCalc

namespace TensorCalc

/-- An antisymmetric matrix of size at most three is the difference of two products. -/
theorem exists_eq_simple_of_le_three {n : ℕ} (hn : n ≤ 3) {U : Fin n → Fin n → ℝ}
    (hU : ∀ b c, U b c = -U c b) :
    ∃ u v : Fin n → ℝ, ∀ b c, U b c = u b * v c - u c * v b := by
  by_cases h : ∀ b c, U b c = 0
  · exact ⟨0, 0, fun b c => by simp [h]⟩
  push Not at h
  obtain ⟨p, q, hpq⟩ := h
  refine ⟨fun b => U b q / U p q, fun c => U p c, fun b c => ?_⟩
  have hd : ∀ i, U i i = 0 := fun i => by linarith [hU i i]
  have hP : U p q * U b c = U b q * U p c - U c q * U p b := by
    have hcases : b = c ∨ b = p ∨ b = q ∨ c = p ∨ c = q ∨ p = q := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hd]
    · simp [hd]
    · rw [hd, hU c b]; ring
    · rw [hd, hU b c]; ring
    · rw [hd]; ring
    · exact absurd (hd p) hpq
  field_simp
  linear_combination hP

/-- The form of a curvature operator on a simple bivector. -/
theorem IsOperator.quadForm_simple {κ : Type*} [Fintype κ] {T : κ → κ → κ → κ → ℝ}
    (hT : IsOperator T) (u v : κ → ℝ) :
    quadForm T (fun b c => u b * v c - u c * v b) =
      4 * ∑ b, ∑ c, ∑ p, ∑ q, T b c p q * (u b * v c * (v p * u q)) := by
  let F : (κ → ℝ) → (κ → ℝ) → (κ → ℝ) → (κ → ℝ) → ℝ := fun a b' c' d =>
    ∑ b, ∑ c, ∑ p, ∑ q, T b c p q * (a b * b' c * (c' p * d q))
  have hl : ∀ a b' c' d, F b' a c' d = -F a b' c' d := fun a b' c' d => by
    simp only [F, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
      sum_congr rfl fun q _ => by rw [hT.antisymm c b p q]; ring
  have hr : ∀ a b' c' d, F a b' d c' = -F a b' c' d := fun a b' c' d => by
    simp only [F, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
      rw [hT.antisymm_right b c q p]; ring
  have e : quadForm T (fun b c => u b * v c - u c * v b) =
      F u v v u - F u v u v - F v u v u + F v u u v := by
    simp only [quadForm, F, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
      sum_congr rfl fun q _ => by ring
  rw [e, hr u v v u, hl u v v u, hl u v u v, hr u v v u]
  ring

end TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ} {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The lowered curvature components have the symmetries of an operator on bivectors. -/
theorem isOperator_rmComp (hm : IsMetricOn m U) (hy : y ∈ U) :
    IsOperator fun i j k l => rmComp m ![i, j, k, l] y where
  antisymm i j k l := by
    simp only [rmComp, Matrix.cons_val, riem_swap m i j, neg_mul, sum_neg_distrib]
  antisymm_right i j k l := by
    simp only [rmComp, Matrix.cons_val]
    exact sum_riem_gram_swap hm hy i j k l
  pair i j k l := by
    simp only [rmComp, Matrix.cons_val]
    exact sum_riem_gram_pair hm hy i j k l

/-- **Up to dimension three nonnegative sectional curvature makes the curvature operator
nonnegative.** -/
theorem isNonnegOperator_rmComp_of_le_three (hn : n ≤ 3) (hm : IsMetricOn m U) (hy : y ∈ U)
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature m y u v) :
    IsNonnegOperator fun i j k l => rmComp m ![i, j, k, l] y := by
  have hop := isOperator_rmComp hm hy
  refine ⟨hop, fun W hW => ?_⟩
  obtain ⟨u, v, huv⟩ := exists_eq_simple_of_le_three hn hW
  rw [show W = fun b c => u b * v c - u c * v b from funext fun b => funext (huv b),
    hop.quadForm_simple]
  refine mul_nonneg (by norm_num) ((hm.apply_curvature_nonneg hy hK (∑ b, u b • vec b)
    (∑ c, v c • vec c)).trans_eq ?_)
  let R := curvatureLM hm hy
  have e : m y (curvature m y (∑ b, u b • vec b) (∑ c, v c • vec c) (∑ c, v c • vec c))
      (∑ b, u b • vec b) = ∑ q, ∑ p, ∑ c, ∑ b,
        u q * (v p * (v c * (u b * m y (R (vec b) (vec c) (vec p)) (vec q)))) := by
    rw [← curvatureLM_apply hm hy]
    simp only [R, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.smul_sum]
  rw [e]
  simp only [R, curvatureLM_apply, rmComp_eq, Matrix.cons_val]
  refine (sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_comm).trans ?_
  refine (sum_congr rfl fun q _ => sum_comm).trans (sum_comm.trans ?_)
  refine sum_congr rfl fun b _ => ?_
  refine (sum_congr rfl fun q _ => sum_comm).trans (sum_comm.trans ?_)
  refine sum_congr rfl fun c _ => sum_comm.trans ?_
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **Up to dimension three nonnegative sectional curvature makes the curvature operator
nonnegative.** -/
theorem isNonnegOperator_curvatureOperator_of_le_three (hn : n ≤ 3) {x : M}
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartG g x) (chartPt x) u v) :
    IsNonnegOperator (curvatureOperator g x) :=
  Coord.isNonnegOperator_rmComp_of_le_three hn (isMetricOn_chartG g x) (chartPt_mem x) hK

end Global

end Riemannian

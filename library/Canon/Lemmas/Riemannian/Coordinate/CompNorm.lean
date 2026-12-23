/-
Norms of tensors in components against the components and against vectors.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Tensor.Inner
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The norm of a tensor in coordinates

`Riemannian.Coord.compInner` at a point is `TensorCalc.inner` for the inverse metric, so it is
nonnegative and obeys the inequality of Cauchy and Schwarz.

* `Riemannian.Coord.sq_sum_le`: `S(v₁, …, v_m)² ≤ |S|² g(v₁, v₁) ⋯ g(v_m, v_m)`.
* `Riemannian.Coord.sq_apply_le`: the same for a component.
* `Riemannian.Coord.compSq_le_sum_sq`: where `c |v|² ≤ g(v, v)` the norm is at most `(n/c)^m` times
  the sum of the squares of the components.
-/

open scoped ContDiff Topology
open Finset

namespace Riemannian

namespace Coord

variable {n m : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n}

/-- The inner product at a point is the contraction of the values by the inverse metric. -/
theorem compInner_eq (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (S S' : Comp n m)
    (y : Space n) : compInner g S S' y =
      TensorCalc.inner (fun a b => ginv g a b y) (fun a => S a y) (fun a => S' a y) := rfl

/-- The squared norm at a point. -/
theorem compSq_eq (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (S : Comp n m) (y : Space n) :
    compSq g S y =
      TensorCalc.inner (fun a b => ginv g a b y) (fun a => S a y) (fun a => S a y) := rfl

/-- The inverse metric has the form `Bᵀ B`. -/
theorem isGram_ginv (hg : IsMetricOn g U) (hy : y ∈ U) :
    TensorCalc.IsGram fun a b => ginv g a b y :=
  TensorCalc.isGram_of_posSemidef (posDef_gram hg hy).inv.posSemidef

/-- The squared norm is nonnegative. -/
theorem compSq_nonneg (hg : IsMetricOn g U) (hy : y ∈ U) (S : Comp n m) : 0 ≤ compSq g S y :=
  TensorCalc.inner_self_nonneg (isGram_ginv hg hy) _

/-- The inequality of Cauchy and Schwarz. -/
theorem abs_compInner_le (hg : IsMetricOn g U) (hy : y ∈ U) (S S' : Comp n m) :
    |compInner g S S' y| ≤ √(compSq g S y) * √(compSq g S' y) :=
  TensorCalc.abs_inner_le (isGram_ginv hg hy) _ _

/-- The metric applied to a vector in the basis. -/
theorem apply_eq_sum_vec (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y w v : Space n) :
    g y w v = ∑ i, w i * g y (vec i) v := by
  conv_lhs => rw [← sum_smul_vec w]
  rw [map_sum, _root_.sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_apply, smul_eq_mul]

/-- A vector in terms of its image under the metric and the inverse metric. -/
theorem eq_sum_ginv_mul (hg : IsMetricOn g U) (hy : y ∈ U) (v : Space n) (i : Fin n) :
    v i = ∑ k, ginv g i k y * g y (vec k) v := by
  have h : ∀ k, g y (vec k) v = ∑ p, v p * gram g y k p := fun k => by
    conv_lhs => rw [← sum_smul_vec v, map_sum]
    exact sum_congr rfl fun p _ => by simp [gram]
  calc v i = ∑ p, v p * ∑ k, ginv g i k y * gram g y k p := by
        simp [sum_ginv_mul_gram hg hy]
    _ = _ := by
        simp only [h, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun p _ => by ring

/-- A tensor on vectors is bounded by its norm and the lengths of the vectors. -/
theorem sq_sum_le (hg : IsMetricOn g U) (hy : y ∈ U) (S : Comp n m) (v : Fin m → Space n) :
    (∑ I : Fin m → Fin n, (∏ s, v s (I s)) * S I y) ^ 2 ≤
      compSq g S y * ∏ s, g y (v s) (v s) := by
  obtain ⟨B, hB⟩ := isGram_ginv hg hy
  set α : Fin m → Fin n → ℝ := fun s c => ∑ k, B c k * g y (vec k) (v s) with hα
  have hv : ∀ s i, v s i = ∑ c, α s c * B c i := fun s i => by
    rw [eq_sum_ginv_mul hg hy (v s) i]
    simp only [hB, hα, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring
  have hlen : ∀ s, g y (v s) (v s) = ∑ c, α s c ^ 2 := fun s => by
    have h1 := apply_eq_sum_vec g y (v s) (v s)
    rw [h1]
    simp only [hv, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sq]
    conv_rhs => enter [2]; simp only [hα]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hsum : ∑ I : Fin m → Fin n, (∏ s, v s (I s)) * S I y =
      ∑ J : Fin m → Fin n, (∏ s, α s (J s)) * TensorCalc.frame B (fun a => S a y) J := by
    simp only [hv, Fintype.prod_sum, sum_mul, TensorCalc.frame, mul_sum, prod_mul_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun J _ => sum_congr rfl fun I _ => by ring
  rw [hsum, compSq_eq, TensorCalc.inner_eq_sum_frame hB]
  simp only [hlen, ← sq]
  rw [Fintype.prod_sum]
  simp only [prod_pow]
  rw [mul_comm]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- A component is bounded by the norm and the diagonal of the metric. -/
theorem sq_apply_le (hg : IsMetricOn g U) (hy : y ∈ U) (S : Comp n m) (a : Fin m → Fin n) :
    S a y ^ 2 ≤ compSq g S y * ∏ s, gram g y (a s) (a s) := by
  have h := sq_sum_le hg hy S fun s => vec (a s)
  have e : ∑ I : Fin m → Fin n, (∏ s, (vec (a s) : Space n) (I s)) * S I y = S a y := by
    rw [sum_eq_single a]
    · simp
    · intro I _ hI
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hI
      rw [prod_eq_zero (mem_univ s) (by simp [hs]), zero_mul]
    · simp
  rwa [e] at h

/-- The trace of the inverse metric where the metric is bounded below. -/
theorem sum_ginv_self_le (hg : IsMetricOn g U) (hy : y ∈ U) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v, c * ‖v‖ ^ 2 ≤ g y v v) : ∑ i, ginv g i i y ≤ n / c := by
  have h1 : ∀ i, ginv g i i y ≤ 1 / c := fun i => by
    set v : Space n := WithLp.toLp 2 fun j => ginv g j i y with hv
    have hgv : ∀ k, g y (vec k) v = if k = i then 1 else 0 := fun k => by
      rw [← sum_gram_mul_ginv hg hy k i]
      conv_lhs => rw [← sum_smul_vec v, map_sum]
      refine sum_congr rfl fun p _ => ?_
      simp [gram, hv, mul_comm]
    have hvv : g y v v = ginv g i i y := by
      have h := apply_eq_sum_vec g y v v
      simp only [h, hgv, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      rfl
    have habs : |ginv g i i y| ≤ ‖v‖ := PiLp.norm_apply_le v i
    have h0 : 0 ≤ ginv g i i y := hvv ▸ le_trans (by positivity) (hlo v)
    have h2 : c * ginv g i i y ^ 2 ≤ ginv g i i y :=
      le_trans (mul_le_mul_of_nonneg_left (by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2) hc.le) (hvv ▸ hlo v)
    rw [le_div_iff₀ hc]
    nlinarith [h2, h0]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  simp [div_eq_mul_inv]

/-- The norm is bounded by the components where the metric is bounded below. -/
theorem compSq_le_sum_sq (hg : IsMetricOn g U) (hy : y ∈ U) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v, c * ‖v‖ ^ 2 ≤ g y v v) (S : Comp n m) :
    compSq g S y ≤ (n / c) ^ m * ∑ a, S a y ^ 2 := by
  obtain ⟨B, hB⟩ := isGram_ginv hg hy
  rw [compSq_eq, TensorCalc.inner_eq_sum_frame hB]
  simp only [← sq, TensorCalc.frame]
  calc ∑ J : Fin m → Fin n, (∑ I : Fin m → Fin n, (∏ s, B (J s) (I s)) * S I y) ^ 2
      ≤ ∑ J : Fin m → Fin n,
          (∑ I : Fin m → Fin n, (∏ s, B (J s) (I s)) ^ 2) * ∑ I, S I y ^ 2 :=
        sum_le_sum fun J _ => sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ J : Fin m → Fin n, ∏ s, ∑ i, B (J s) i ^ 2) * ∑ I, S I y ^ 2 := by
        rw [sum_mul]
        refine sum_congr rfl fun J _ => ?_
        rw [Fintype.prod_sum]
        simp only [prod_pow]
    _ = (∑ i, ginv g i i y) ^ m * ∑ I, S I y ^ 2 := by
        congr 1
        rw [← Fintype.prod_sum (f := fun (_ : Fin m) a => ∑ i, B a i ^ 2), prod_const,
          card_univ, Fintype.card_fin, sum_comm]
        exact congrArg (· ^ m) (sum_congr rfl fun i _ => by simp [hB, sq])
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun i _ => le_of_le_of_eq
          (sum_nonneg fun a _ => mul_self_nonneg (B a i)) (hB i i).symm) (sum_ginv_self_le hg hy hc hlo) m)
        (sum_nonneg fun _ _ => sq_nonneg _)

/-- The inner product of two-tensors in both notations. -/
theorem compInner_two (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (S S' : Fin n → Fin n → Space n → ℝ) (y : Space n) :
    compInner g (m := 2) (fun a => S (a 0) (a 1)) (fun a => S' (a 0) (a 1)) y = tensorInner g S S' y := by
  have e : ∀ F : (Fin 2 → Fin n) → ℝ, ∑ a, F a = ∑ i, ∑ j, F ![i, j] := fun F => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin n) _ _ fun a => by
      congr 1
      funext s
      fin_cases s <;> rfl
  simp only [compInner, tensorInner, e, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- The inner product of differentials in both notations. -/
theorem compInner_pd (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (f h : Space n → ℝ)
    (y : Space n) :
    compInner g (m := 1) (fun a => pd (a 0) f) (fun a => pd (a 0) h) y = gradInner g f h y := by
  have e : ∀ F : (Fin 1 → Fin n) → ℝ, ∑ a, F a = ∑ i, F ![i] := fun F =>
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun a => by
      congr 1
      funext s
      fin_cases s
      rfl
  simp only [compInner, gradInner, e, Fin.prod_univ_one, Matrix.cons_val_zero]

/-- The partial derivatives are bounded by the length of the differential. -/
theorem sq_pd_le (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) (i : Fin n) :
    pd i f y ^ 2 ≤ gradInner g f f y * gram g y i i := by
  have h := sq_apply_le hg hy (fun a => pd (a 0) f) ![i]
  rwa [compSq, compInner_pd, Fin.prod_univ_one] at h

end Coord

end Riemannian

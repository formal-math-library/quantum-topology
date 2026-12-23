/-
Derivatives of the norms of tensors in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Lemmas.Riemannian.Tensor.SmoothAlgebra

/-!
# The differential of an inner product of tensors

* `Riemannian.Coord.compInner_cons`: an inner product through the values on the first index.
* `Riemannian.Coord.pd_compInner`: `∂ᵢ⟨S, S'⟩ = ⟨∇ᵢS, S'⟩ + ⟨S, ∇ᵢS'⟩`.
* `Riemannian.Coord.gradInner_compSq_le`: Kato's inequality `|d|S|²|² ≤ 4 |S|² |∇S|²`.
-/

open scoped ContDiff
open Finset Function

namespace Riemannian

namespace Coord

variable {n m : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n}

/-- An inner product as the trace over the first index. -/
theorem compInner_cons (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (T T' : Comp n (m + 1))
    (y : Space n) : compInner g T T' y = ∑ a, ∑ b, ginv g a b y *
      compInner g (fun I => T (Fin.cons a I)) (fun J => T' (Fin.cons b J)) y := by
  have e : ∀ F : (Fin (m + 1) → Fin n) → ℝ, ∑ J, F J = ∑ a, ∑ I, F (Fin.cons a I) := fun F => by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ fun _ => rfl).symm
  simp only [compInner, e, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum, mul_assoc]
  exact sum_congr rfl fun a _ => sum_comm

/-- The derivative of an inner product is given by the covariant derivatives. -/
theorem pd_compInner (hg : IsMetricOn g U) (hy : y ∈ U) {S S' : Comp n m}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) (hS' : ∀ a, ContDiffOn ℝ ∞ (S' a) U) (i : Fin n) :
    pd i (compInner g S S') y = compInner g (fun I => cov g S (Fin.cons i I)) S' y +
      compInner g S (fun I => cov g S' (Fin.cons i I)) y := by
  set D := TensorCalc.dirDeriv hg.isOpen.uniqueDiffOn (vec i) with hD
  set G : Fin n → Fin n → TensorCalc.smoothAlgebra U :=
    fun a b => TensorCalc.smoothFun (ginv g a b) (contDiffOn_ginv hg a b) with hG
  set M : Fin n → Fin n → TensorCalc.smoothAlgebra U :=
    fun c a => TensorCalc.smoothFun (fun z => -gamma g a i c z) (contDiffOn_gamma hg a i c).neg
    with hM
  have hv : ∀ (f : TensorCalc.smoothAlgebra U) (F : Space n → ℝ) (z : U),
      (∀ w : U, TensorCalc.evalAt w f = F w) → TensorCalc.evalAt z (D f) = pd i F z := by
    intro f F z hf
    rw [hD, TensorCalc.evalAt_dirDeriv, fderivWithin_of_isOpen hg.isOpen z.2]
    refine pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds z.2) fun w hw => ?_) i
    exact (TensorCalc.extendZero_of_mem f.1 hw).trans (hf ⟨w, hw⟩)
  have hDG : ∀ a b, D (G a b) = ∑ c, (M c a * G c b + M c b * G a c) := fun a b =>
    TensorCalc.smoothAlgebra_ext fun z => by
      rw [hv _ (ginv g a b) z fun w => rfl, pd_ginv hg z.2]
      simp only [map_sum, map_add, map_mul, hG, hM, TensorCalc.evalAt_apply,
        TensorCalc.smoothFun_apply, sum_add_distrib, neg_mul, sum_neg_distrib]
      ring
  set T : (Fin m → Fin n) → TensorCalc.smoothAlgebra U :=
    fun I => TensorCalc.smoothFun (S I) (hS I) with hT
  set T' : (Fin m → Fin n) → TensorCalc.smoothAlgebra U :=
    fun I => TensorCalc.smoothFun (S' I) (hS' I) with hT'
  set p : U := ⟨y, hy⟩ with hp
  have h := congrArg (TensorCalc.evalAt p) (TensorCalc.derivation_inner D M hDG T T')
  have hc : ∀ (R : Comp n m) (hR : ∀ I, ContDiffOn ℝ ∞ (R I) U),
      (fun I => TensorCalc.evalAt p (((fun I => D (TensorCalc.smoothFun (R I) (hR I))) +
        ∑ s, TensorCalc.slotMul M s (fun I => TensorCalc.smoothFun (R I) (hR I))) I)) =
      fun I => cov g R (Fin.cons i I) y := fun R hR => funext fun I => by
    simp only [Pi.add_apply, Finset.sum_apply, TensorCalc.slotMul, map_add, map_sum, map_mul,
      hM, TensorCalc.evalAt_apply, TensorCalc.smoothFun_apply, hp, cov,
      Fin.cons_zero, Fin.tail_cons, neg_mul, sum_neg_distrib, sub_eq_add_neg]
    exact congrArg₂ (· + ·) (hv (TensorCalc.smoothFun (R I) (hR I)) (R I) p fun _ => rfl) rfl
  rw [map_add, TensorCalc.map_inner (TensorCalc.evalAt p), TensorCalc.map_inner
    (TensorCalc.evalAt p), hc S hS, hc S' hS', hv _ (compInner g S S') p fun w => by
      rw [TensorCalc.map_inner (TensorCalc.evalAt w)]
      rfl] at h
  exact h

/-- The inner product is linear in the multiples of the values at the point. -/
theorem compInner_mul_values (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (S S' : Comp n m)
    (f h : Space n → ℝ) (y : Space n) :
    compInner g (fun I z => f z * S I z) (fun I z => h z * S' I z) y =
      f y * h y * compInner g S S' y := by
  simp only [compInner, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **Kato's inequality** for the squared norm of a tensor. -/
theorem gradInner_compSq_le (hg : IsMetricOn g U) (hy : y ∈ U) {S : Comp n m}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) :
    gradInner g (compSq g S) (compSq g S) y ≤ 4 * compSq g S y * compSq g (cov g S) y := by
  set q := gradInner g (compSq g S) (compSq g S) y with hq
  set P : Comp n (m + 1) := fun a z => pd (a 0) (compSq g S) z * S (Fin.tail a) z with hP
  have hu : ∀ a, pd a (compSq g S) y = 2 * compInner g (fun I => cov g S (Fin.cons a I)) S y :=
    fun a => by
      have h := pd_compInner hg hy hS hS a
      have hc : compInner g S (fun I => cov g S (Fin.cons a I)) y =
          compInner g (fun I => cov g S (Fin.cons a I)) S y :=
        TensorCalc.inner_comm (fun c d => ginv_symm hg y c d) _ _
      rw [hc, ← two_mul] at h
      exact h
  have h1 : compInner g (cov g S) P y = q / 2 := by
    rw [compInner_cons, hq, gradInner, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun b _ => ?_
    have e := compInner_mul_values g (fun I => cov g S (Fin.cons a I)) S (fun _ => 1)
      (pd b (compSq g S)) y
    simp only [one_mul] at e
    simp only [hP, Fin.cons_zero, Fin.tail_cons]
    rw [e, hu a]
    ring
  have h2 : compSq g P y = q * compSq g S y := by
    rw [compSq, compInner_cons, hq, gradInner, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [hP, Fin.cons_zero, Fin.tail_cons, compInner_mul_values, compSq]
    ring
  have h0 : 0 ≤ compSq g S y := compSq_nonneg hg hy _
  have h3 : 0 ≤ compSq g (cov g S) y := compSq_nonneg hg hy _
  have hq0 : 0 ≤ q := by
    have := compSq_nonneg hg hy (fun a : Fin 1 → Fin n => pd (a 0) (compSq g S))
    rwa [compSq, compInner_pd] at this
  have h4 := pow_le_pow_left₀ (abs_nonneg _) (abs_compInner_le hg hy (cov g S) P) 2
  rw [h1, h2, mul_pow, Real.sq_sqrt h3, Real.sq_sqrt (mul_nonneg hq0 h0), sq_abs] at h4
  rcases hq0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left (by linarith [h4]) h

end Coord

end Riemannian

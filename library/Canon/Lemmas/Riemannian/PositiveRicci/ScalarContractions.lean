/-
Traces by the metric commute with covariant differentiation and are bounded by the norm.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility

/-!
# Traces of tensors in components and the derivatives of Ricci and scalar curvature

* `Riemannian.Coord.reslot`, `trace₂`: reordering of the slots, and the trace of the first two
  slots by the metric.
* `Riemannian.Coord.compSq_covIter_trace₂_le`: `|∇^k tr S|² ≤ n² |∇^k S|²`.
* `Riemannian.Coord.compSq_covIter_ricComp_le`: `|∇^k Ric|² ≤ n² |∇^k Rm|²`.
* `Riemannian.Coord.gradInner_scal_le_derivSq_one`, `sq_lap_scal_le`: `|dR|² ≤ n⁴ |∇Rm|²` and
  `(ΔR)² ≤ n⁶ |∇²Rm|²`.
-/

open scoped ContDiff Topology
open Finset

namespace Riemannian

namespace Coord

variable {n m m' : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n}

/-- The tensor with its slots reordered along an equivalence. -/
def reslot (e : Fin m ≃ Fin m') (S : Comp n m) : Comp n m' := fun a => S (a ∘ e)

/-- The trace of the first two slots by the metric. -/
noncomputable def trace₂ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (S : Comp n (m + 2)) :
    Comp n m := fun a y =>
  ∑ p, ∑ q, ginv g p q y * S (Fin.cons p (Fin.cons q a)) y

/-- The squared norm at a point depends only on the values there. -/
theorem compSq_congr {S S' : Comp n m} (h : ∀ a, S a y = S' a y) :
    compSq g S y = compSq g S' y := by
  simp only [compSq, compInner, h]

/-- The norm does not depend on the order of the slots. -/
theorem compSq_reslot (e : Fin m ≃ Fin m') (S : Comp n m) (y : Space n) :
    compSq g (reslot e S) y = compSq g S y :=
  TensorCalc.inner_reindex e (fun a => S a y) fun a => S a y

/-- The covariant derivative at a point depends only on the values on the domain. -/
theorem cov_congr (hg : IsMetricOn g U) (hy : y ∈ U) {S S' : Comp n m}
    (h : ∀ z ∈ U, ∀ a, S a z = S' a z) (a : Fin (m + 1) → Fin n) :
    cov g S a y = cov g S' a y := by
  have e : S (Fin.tail a) =ᶠ[𝓝 y] S' (Fin.tail a) :=
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => h z hz _
  simp only [cov, pd_congr e, h y hy]

/-- The iterated covariant derivatives depend only on the values on the domain. -/
theorem covIter_congr (hg : IsMetricOn g U) {S S' : Comp n m}
    (h : ∀ z ∈ U, ∀ a, S a z = S' a z) :
    ∀ (k : ℕ), ∀ z ∈ U, ∀ a, covIter g k S a z = covIter g k S' a z
  | 0 => h
  | k + 1 => fun _ hz => cov_congr hg hz (covIter_congr hg h k)

/-- The reordering induced on the slots of the covariant derivative. -/
def succSlots (e : Fin m ≃ Fin m') : Fin (m + 1) ≃ Fin (m' + 1) :=
  (finSuccEquiv m).trans (e.optionCongr.trans (finSuccEquiv m').symm)

/-- The new slot stays in front. -/
@[simp] theorem succSlots_zero (e : Fin m ≃ Fin m') : succSlots e 0 = 0 := by
  simp [succSlots]

/-- The other slots are reordered as before. -/
@[simp] theorem succSlots_succ (e : Fin m ≃ Fin m') (i : Fin m) :
    succSlots e i.succ = (e i).succ := by
  simp [succSlots]

/-- Covariant differentiation commutes with reordering of the slots. -/
theorem cov_reslot (e : Fin m ≃ Fin m') (S : Comp n m) (a : Fin (m' + 1) → Fin n) :
    cov g (reslot e S) a y = reslot (succSlots e) (cov g S) a y := by
  have ht : Fin.tail (a ∘ succSlots e) = Fin.tail a ∘ e := by
    funext i
    simp [Fin.tail]
  simp only [cov, reslot, ht, Function.comp_apply, succSlots_zero]
  congr 1
  rw [← e.sum_comp]
  refine sum_congr rfl fun s _ => sum_congr rfl fun l _ => ?_
  rw [Function.update_comp_eq_of_injective _ e.injective]

/-- The derivative of a trace, slot by slot. -/
theorem cov_trace₂_apply (hg : IsMetricOn g U) (hy : y ∈ U) {S : Comp n (m + 2)}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) (a : Fin (m + 1) → Fin n) :
    cov g (trace₂ g S) a y =
      ∑ p, ∑ q, ginv g p q y *
        cov g S (Fin.cons (a 0) (Fin.cons p (Fin.cons q (Fin.tail a)))) y := by
  set t := Fin.tail a
  have hpd : pd (a 0) (trace₂ g S t) y = ∑ p, ∑ q, ginv g p q y *
      cov2 g (fun p q => S (Fin.cons p (Fin.cons q t))) (a 0) p q y :=
    pd_sum_ginv_mul hg hy (S := fun p q => S (Fin.cons p (Fin.cons q t)))
      (fun p q => differentiableAt_of_contDiffOn hg.isOpen (hS _) hy) (a 0)
  have h2 : ∀ F : Fin m → Fin n → Fin n → Fin n → ℝ,
      ∑ s, ∑ l, ∑ p, ∑ q, F s l p q = ∑ p, ∑ q, ∑ s, ∑ l, F s l p q := fun F => by
    calc ∑ s, ∑ l, ∑ p, ∑ q, F s l p q = ∑ s, ∑ p, ∑ q, ∑ l, F s l p q :=
          sum_congr rfl fun s _ => sum_comm.trans (sum_congr rfl fun p _ => sum_comm)
      _ = _ := sum_comm.trans (sum_congr rfl fun p _ => sum_comm)
  rw [cov, hpd]
  simp only [trace₂, mul_sum]
  rw [h2, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp only [cov, cov2, Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_succ (n := m + 1),
    Fin.sum_univ_succ (n := m), Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update,
    mul_sub, sub_sub]
  congr 1
  simp only [mul_add, mul_sum, add_assoc]
  congr 2
  exact sum_congr rfl fun s _ => sum_congr rfl fun l _ => by ring

/-- The order of the slots after differentiation of a trace. -/
def traceSlots (m : ℕ) : Fin (m + 2 + 1) ≃ Fin (m + 1 + 2) :=
  (Fin.cycleRange (n := m + 2 + 1) (Fin.succ (Fin.succ 0))).symm

/-- The traced slots move behind the direction of differentiation. -/
theorem cons_cons_comp_traceSlots (a : Fin (m + 1) → Fin n) (p q : Fin n) :
    (Fin.cons p (Fin.cons q a) : Fin (m + 1 + 2) → Fin n) ∘ traceSlots m =
      Fin.cons (a 0) (Fin.cons p (Fin.cons q (Fin.tail a))) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Function.comp_apply, traceSlots, Fin.cycleRange_symm_zero, Fin.cons_zero]
    show (Fin.cons p (Fin.cons q a : Fin (m + 1 + 1) → Fin n) : Fin (m + 1 + 1 + 1) → Fin n)
      (Fin.succ (Fin.succ (0 : Fin (m + 1)))) = _
    simp only [Fin.cons_succ]
  · simp only [Function.comp_apply, traceSlots, Fin.cycleRange_symm_succ, Fin.cons_succ]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [Fin.succ_succAbove_zero, Fin.cons_zero]
      rfl
    · rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
      simp only [Fin.cons_succ, Fin.cons_zero]
    · rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_succ, Fin.zero_succAbove]
      simp only [Fin.cons_succ]
      rfl

/-- Covariant differentiation commutes with the trace by the metric. -/
theorem cov_trace₂ (hg : IsMetricOn g U) (hy : y ∈ U) {S : Comp n (m + 2)}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) (a : Fin (m + 1) → Fin n) :
    cov g (trace₂ g S) a y = trace₂ g (reslot (traceSlots m) (cov g S)) a y := by
  simp only [cov_trace₂_apply hg hy hS, trace₂, reslot, cons_cons_comp_traceSlots]

/-- The trace of the first two slots is bounded by the norm. -/
theorem compSq_trace₂_le (hg : IsMetricOn g U) (hy : y ∈ U) (S : Comp n (m + 2)) :
    compSq g (trace₂ g S) y ≤ (n : ℝ) ^ 2 * compSq g S y := by
  set G := fun a b => ginv g a b y
  have hG : TensorCalc.IsGram G := isGram_ginv hg hy
  set e : Fin (m + 2) ≃ Option (Option (Fin m)) :=
    (finSuccEquiv (m + 1)).trans (finSuccEquiv m).optionCongr with he
  have h : (fun a => trace₂ g S a y) =
      TensorCalc.contr G (TensorCalc.reindex e fun a => S a y) := by
    funext a
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [G, TensorCalc.reindex]
    congr 2
    funext j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) j <;>
      simp only [he, Equiv.trans_apply, Equiv.optionCongr_apply, finSuccEquiv_zero,
        finSuccEquiv_succ, Option.map_none, Option.map_some, TensorCalc.cons_none,
        TensorCalc.cons_some, Fin.cons_zero, Fin.cons_succ]
  have key := TensorCalc.tensorNorm_contr_le hG (TensorCalc.reindex e fun a => S a y)
  rw [← h, TensorCalc.tensorNorm_reindex, Fintype.card_fin] at key
  have := pow_le_pow_left₀ (TensorCalc.tensorNorm_nonneg _) key 2
  rwa [mul_pow, TensorCalc.sq_tensorNorm hG, TensorCalc.sq_tensorNorm hG] at this

/-- Iterated covariant differentiation commutes with reordering of the slots. -/
theorem exists_covIter_reslot (hg : IsMetricOn g U) (e : Fin m ≃ Fin m') (S : Comp n m) :
    ∀ k, ∃ e' : Fin (m + k) ≃ Fin (m' + k), ∀ z ∈ U, ∀ a,
      covIter g k (reslot e S) a z = reslot e' (covIter g k S) a z
  | 0 => ⟨e, fun _ _ _ => rfl⟩
  | k + 1 => by
    obtain ⟨e', he'⟩ := exists_covIter_reslot hg e S k
    exact ⟨succSlots e', fun z hz a => (cov_congr hg hz he' a).trans (cov_reslot e' _ a)⟩

/-- Reordering the slots does not change the norms of the derivatives. -/
theorem compSq_covIter_reslot (hg : IsMetricOn g U) (hy : y ∈ U) (e : Fin m ≃ Fin m')
    (S : Comp n m) (k : ℕ) :
    compSq g (covIter g k (reslot e S)) y = compSq g (covIter g k S) y := by
  obtain ⟨e', he'⟩ := exists_covIter_reslot hg e S k
  rw [compSq_congr (he' y hy), compSq_reslot]

/-- Iterated covariant differentiation commutes with the trace by the metric. -/
theorem exists_covIter_trace₂ (hg : IsMetricOn g U) {S : Comp n (m + 2)}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) :
    ∀ k, ∃ e : Fin (m + 2 + k) ≃ Fin (m + k + 2), ∀ z ∈ U, ∀ a,
      covIter g k (trace₂ g S) a z = trace₂ g (reslot e (covIter g k S)) a z
  | 0 => ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  | k + 1 => by
    obtain ⟨e, he⟩ := exists_covIter_trace₂ hg hS k
    refine ⟨(succSlots e).trans (traceSlots (m + k)), fun z hz a => ?_⟩
    rw [covIter_succ, cov_congr hg hz he,
      cov_trace₂ hg hz (S := reslot e (covIter g k S)) (fun _ => contDiffOn_covIter hg hS k _)]
    simp only [trace₂, reslot, cov_reslot]
    rfl

/-- The derivatives of a trace are bounded by those of the tensor. -/
theorem compSq_covIter_trace₂_le (hg : IsMetricOn g U) (hy : y ∈ U) {S : Comp n (m + 2)}
    (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) (k : ℕ) :
    compSq g (covIter g k (trace₂ g S)) y ≤ (n : ℝ) ^ 2 * compSq g (covIter g k S) y := by
  obtain ⟨e, he⟩ := exists_covIter_trace₂ hg hS k
  rw [compSq_congr (he y hy)]
  exact (compSq_trace₂_le hg hy _).trans_eq (by rw [compSq_reslot])

/-- The order of the slots that makes the Ricci tensor a trace of the first two. -/
def ricSlots : Fin 4 ≃ Fin 4 :=
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

/-- The Ricci tensor is a trace of the lowered curvature tensor. -/
theorem ricComp_eq_trace₂ (hg : IsMetricOn g U) (hy : y ∈ U) (a : Fin 2 → Fin n) :
    ricComp g a y = trace₂ g (reslot ricSlots (rmComp g)) a y := by
  have hc : ∀ p q : Fin n,
      (Fin.cons p (Fin.cons q a) : Fin 4 → Fin n) ∘ ricSlots = ![p, a 0, a 1, q] := fun p q => by
    funext j
    fin_cases j <;> rfl
  have h : ∀ i, riem g i (a 0) (a 1) i y =
      ∑ q, ginv g i q y * rmComp g ![i, a 0, a 1, q] y := fun i => by
    calc riem g i (a 0) (a 1) i y
        = ∑ l, (∑ q, gram g y l q * ginv g q i y) * riem g i (a 0) (a 1) l y := by
          simp [sum_gram_mul_ginv hg hy]
      _ = ∑ q, ∑ l, gram g y l q * ginv g q i y * riem g i (a 0) (a 1) l y := by
          simp only [sum_mul]
          exact sum_comm
      _ = _ := by
          refine sum_congr rfl fun q _ => ?_
          simp only [rmComp, mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [ginv_symm hg y q i]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
  simp only [trace₂, reslot, hc, ricComp, ric, h]

/-- The derivatives of the Ricci tensor are bounded by those of the curvature. -/
theorem compSq_covIter_ricComp_le (hg : IsMetricOn g U) (hy : y ∈ U) (k : ℕ) :
    compSq g (covIter g k (ricComp g)) y ≤ (n : ℝ) ^ 2 * derivSq g k y := by
  rw [compSq_congr (covIter_congr hg (fun z hz => ricComp_eq_trace₂ hg hz) k y hy)]
  exact (compSq_covIter_trace₂_le hg hy (S := reslot ricSlots (rmComp g))
    (fun _ => contDiffOn_rmComp hg _) k).trans_eq
    (by rw [compSq_covIter_reslot hg hy]; rfl)

/-- The first derivative of the Ricci tensor is bounded by that of the curvature. -/
theorem compSq_cov_ricComp_le_derivSq_one (hg : IsMetricOn g U) (hy : y ∈ U) :
    compSq g (cov g (ricComp g)) y ≤ (n : ℝ) ^ 2 * derivSq g 1 y :=
  compSq_covIter_ricComp_le hg hy 1

/-- The derivatives of the scalar curvature are bounded by those of the curvature. -/
theorem compSq_covIter_scal_le (hg : IsMetricOn g U) (hy : y ∈ U) (k : ℕ) :
    compSq g (covIter g k (fun _ : Fin 0 → Fin n => scal g)) y ≤
      (n : ℝ) ^ 4 * derivSq g k y := by
  have e : (fun _ : Fin 0 → Fin n => scal g) = trace₂ g (ricComp g) := by
    funext a z
    simp [trace₂, scal, ricComp]
  rw [e]
  refine (compSq_covIter_trace₂_le hg hy (contDiffOn_ricComp hg) k).trans ?_
  refine (mul_le_mul_of_nonneg_left (compSq_covIter_ricComp_le hg hy k) (sq_nonneg _)).trans_eq ?_
  ring

/-- The differential of the scalar curvature is bounded by the derivative of the curvature. -/
theorem gradInner_scal_le_derivSq_one (hg : IsMetricOn g U) (hy : y ∈ U) :
    gradInner g (scal g) (scal g) y ≤ (n : ℝ) ^ 4 * derivSq g 1 y := by
  refine le_of_eq_of_le ?_ (compSq_covIter_scal_le hg hy 1)
  rw [← compInner_pd g (scal g) (scal g) y]
  exact compSq_congr fun a => by simp [covIter, cov]

/-- The second covariant derivative of a function is its Hessian. -/
theorem covIter_two_eq_hess (f : Space n → ℝ) (a : Fin 2 → Fin n) (z : Space n) :
    covIter g 2 (fun _ : Fin 0 → Fin n => f) a z = hess g f (a 0) (a 1) z := by
  have h : cov g (fun _ : Fin 0 → Fin n => f) = fun b => pd (b 0) f := by
    funext b w
    simp [cov]
  simp [covIter, h, cov, hess, cov1, Fin.tail]

/-- The square of the Laplacian is bounded by the norm of the Hessian. -/
theorem sq_lap_le (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) :
    lap g f y ^ 2 ≤ (n : ℝ) ^ 2 * compSq g (covIter g 2 fun _ : Fin 0 → Fin n => f) y := by
  refine le_of_eq_of_le ?_ (compSq_trace₂_le hg hy (m := 0) _)
  simp only [compSq, compInner, trace₂, covIter_two_eq_hess, Finset.univ_unique,
    sum_singleton, Finset.prod_empty, Finset.univ_eq_empty, one_mul, sq]
  rfl

/-- The Laplacian of the scalar curvature is bounded by the second derivative of the curvature. -/
theorem sq_lap_scal_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    lap g (scal g) y ^ 2 ≤ (n : ℝ) ^ 6 * derivSq g 2 y := by
  refine (sq_lap_le hg hy _).trans ?_
  refine (mul_le_mul_of_nonneg_left (compSq_covIter_scal_le hg hy 2) (sq_nonneg _)).trans_eq ?_
  ring

end Coord

end Riemannian

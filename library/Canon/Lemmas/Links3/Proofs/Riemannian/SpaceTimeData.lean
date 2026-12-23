import Canon.Lemmas.Links3.Proofs.Riemannian.SpaceTimeStructure

/-!
# Space-time structures as data over smooth functions

The proof of the Harnack inequality for the Ricci flow computes with the components of a connection
on space-time in any algebra of functions: `TensorCalc.SpaceTime`. Over the smooth functions on an
open subset of `ℝⁿ⁺¹`, with the partial derivatives, these data contain every official space-time
structure for `μ = 1 / 2` with smooth components. They are wider, because they do not ask that the
inverse metric is non-negative and degenerate in the direction of time.

The data contain one condition that the official notion leaves out: the derivative of the Ricci
tensor is symmetric on the vector of time. It follows from the others, because the Ricci tensor on
the vector of time is half the derivative of the scalar curvature.

## Main results

* `Published3.Links.SpaceTimeData.isSpaceTimeStructure_iff`
* `Published3.Links.SpaceTimeData.closed`: the condition that follows from the others.
-/

open TensorCalc Finset

namespace Published3.Links.SpaceTimeData

section Closed

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℝ A] {d : κ → Derivation ℝ A A}
  {Γ : κ → κ → κ → A} {H : κ → κ → A} {T : κ → κ → κ → κ → A}
  (parallel_H : ∀ i a b, d i (H a b) + ∑ l, (Γ i l a * H l b + Γ i l b * H a l) = 0)

include parallel_H

/-- Raising an index with a parallel matrix commutes with the covariant derivative. -/
theorem sum_raise (x m : κ) (F : κ → A) :
    ∑ p, H p m * (d x (F p) - ∑ l, Γ x p l * F l) =
      d x (∑ p, H p m * F p) + ∑ l, Γ x l m * ∑ p, H p l * F p := by
  have h1 : ∑ p, H p m * ∑ l, Γ x p l * F l = ∑ p, (∑ l, Γ x l p * H l m) * F p := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun l _ => by ring
  have h2 : ∑ l, Γ x l m * ∑ p, H p l * F p = ∑ p, (∑ l, Γ x l m * H p l) * F p := by
    simp only [mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  simp only [mul_sub, sum_sub_distrib, map_sum]
  rw [h1, h2, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h := parallel_H x p m
  rw [sum_add_distrib] at h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination -F p * h

/-- Contraction with a parallel matrix commutes with the covariant derivative. -/
theorem sum_contract (x : κ) (F : κ → κ → A) :
    ∑ k, ∑ j, H j k * (d x (F j k) - ∑ l, Γ x j l * F l k - ∑ l, Γ x k l * F j l) =
      d x (∑ k, ∑ j, H j k * F j k) := by
  have h : ∑ k, ∑ j, H j k * ∑ l, Γ x k l * F j l = ∑ k, ∑ l, Γ x l k * ∑ j, H j l * F j k := by
    rw [sum_comm]
    simp only [mul_sum]
    calc _ = ∑ j, ∑ l, ∑ k, H j k * (Γ x k l * F j l) := sum_congr rfl fun j _ => sum_comm
      _ = ∑ l, ∑ j, ∑ k, H j k * (Γ x k l * F j l) := sum_comm
      _ = ∑ l, ∑ k, ∑ j, H j k * (Γ x k l * F j l) := sum_congr rfl fun l _ => sum_comm
      _ = _ := by simp only [mul_left_comm]
  simp only [mul_sub _ _ (∑ l, Γ x _ l * F _ l), sum_sub_distrib, h,
    sum_raise parallel_H x _ fun j => F j _, sum_add_distrib, map_sum, add_sub_cancel_right]

variable [DecidableEq κ] {o : κ} (d_comm : ∀ i j f, d i (d j f) = d j (d i f))
  (Γ_symm : ∀ i j l, Γ i j l = Γ j i l) (H_symm : ∀ a b, H a b = H b a)
  (curv_eq : ∀ i j k l, curv d Γ i j k l = ∑ a, H a l * T i j k a)
  (antisymm : ∀ i j k l, T i j k l = -T j i k l) (pair : ∀ i j k l, T i j k l = T k l i j)
  (Γ_time : ∀ a m, Γ a o m = -(∑ p, H p m * ricContr H T a p) -
    if a = m then algebraMap ℝ A (1 / 2) else 0)

include d_comm Γ_symm H_symm curv_eq antisymm pair Γ_time

/-- The Ricci tensor on the vector of time is half the derivative of the scalar curvature. -/
theorem two_mul_ricContr (j : κ) :
    2 * ricContr H T j o = d j (∑ k, ∑ p, H p k * ricContr H T k p) := by
  have antisymm_right : ∀ i j k l, T i j k l = -T i j l k := fun i j k l => by
    rw [pair, antisymm, pair l k i j]
  -- `M` is the Ricci tensor with an index up, `W` its derivative
  let M : κ → κ → A := fun i m => ∑ p, H p m * ricContr H T i p
  let W : κ → κ → κ → A := fun x i m =>
    d x (M i m) + ∑ l, Γ x l m * M i l - ∑ l, Γ x i l * M l m
  have hric : ∀ i k, ∑ m, curv d Γ m i k m = ricContr H T i k := fun i k => by
    simp only [curv_eq, ricContr]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [H_symm b a]
  have hM : ∀ i m, ∑ k, ∑ j, H j k * curv d Γ i j k m = M i m := fun i m => by
    have h : ∀ k j, H j k * curv d Γ i j k m = ∑ a, H a m * (H j k * T j i a k) := fun k j => by
      rw [curv_eq, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [antisymm, antisymm_right]
      ring
    simp only [h, M, ricContr, mul_sum]
    rw [sum_comm, sum_comm_cycle]
  have hW : ∀ a i m, ∑ k, ∑ j, H j k * covCurv d Γ a i j k m = W a i m := fun a i m => by
    have hs : ∀ (c : κ → A) (F : κ → κ → κ → A),
        ∑ l, c l * ∑ k, ∑ j, H j k * F l j k = ∑ k, ∑ j, H j k * ∑ l, c l * F l j k := fun c F => by
      simp only [mul_sum, mul_left_comm (c _)]
      exact sum_comm.trans (sum_congr rfl fun k _ => sum_comm)
    simp only [W, ← hM, ← sum_contract parallel_H a fun j k => curv d Γ i j k m, hs,
      ← sum_add_distrib, ← sum_sub_distrib, ← mul_add, ← mul_sub]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [covCurv]
    ring
  have hN : ∀ x i m, ∑ p, H p m * ∑ n, covCurv d Γ x n i p n = W x i m := fun x i m => by
    have h : ∑ p, H p m * ∑ l, Γ x i l * ricContr H T l p = ∑ l, Γ x i l * M l m := by
      simp only [M, mul_sum, mul_left_comm (H _ m)]
      exact sum_comm
    simp only [W, ← h, sum_covCurv, hric]
    simp only [M, ← sum_raise parallel_H, ← sum_sub_distrib, sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have htime : ∀ i m, curv d Γ i j o m = W j i m - W i j m := fun i m => by
    have hc : ∀ x m n : κ, d x (if m = n then algebraMap ℝ A (1 / 2) else 0) = 0 :=
      fun x m n => by split <;> simp
    simp only [curv, Γ_time, map_sub, map_neg, hc, sub_zero, mul_sub, mul_neg, sum_sub_distrib,
      sum_neg_distrib, W, M, Γ_symm j i]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, Γ_symm j i]
    ring
  have htr : ∑ m, W j m m = d j (∑ k, M k k) := by
    simp only [W, sum_add_distrib, sum_sub_distrib, map_sum]
    rw [sum_comm (f := fun m l => Γ j l m * M m l), add_sub_cancel_right]
  have hdiv : 2 * ∑ m, W m j m = d j (∑ k, M k k) := by
    have h : ∀ i k m, covCurv d Γ m j i k m = covCurv d Γ j m i k m - covCurv d Γ i m j k m :=
        fun i k m => by
      have h1 : covCurv d Γ j i m k m = -covCurv d Γ j m i k m := by
        simp only [covCurv, curv_antisymm i m, curv_antisymm i _, curv_antisymm _ m, map_neg,
          mul_neg, sum_neg_distrib]
        ring
      linear_combination covCurv_bianchi d_comm Γ_symm m j i k m - h1
    have h2 : ∑ m, W m j m = ∑ k, ∑ i, H i k * ∑ m, covCurv d Γ m j i k m := by
      simp only [← hW, mul_sum]
      exact sum_comm.trans (sum_congr rfl fun k _ => sum_comm)
    have h3 : ∀ x z : κ → κ, ∑ k, ∑ i, H i k * ∑ m, covCurv d Γ (x i) m (z i) k m =
        ∑ i, W (x i) (z i) i := fun x z => by
      simp only [← hN]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [H_symm]
    simp only [h, sum_sub_distrib, mul_sub] at h2
    linear_combination h2 + h3 (fun _ => j) (fun i => i) - h3 (fun i => i) (fun _ => j) + htr
  rw [← hric]
  simp only [htime, sum_sub_distrib, mul_sub, hdiv, htr]
  ring

/-- The last condition on a space-time structure of the proofs follows from the others. -/
theorem closed (i j : κ) :
    d i (ricContr H T j o) - ∑ p, Γ i o p * ricContr H T j p =
      d j (ricContr H T i o) - ∑ p, Γ j o p * ricContr H T i p := by
  have hs : ∀ i j, ricContr H T i j = ricContr H T j i := fun i j => by
    rw [ricContr, ricContr, sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [H_symm, antisymm, pair, antisymm, neg_neg]
  have h1 : ∑ p, Γ i o p * ricContr H T j p = ∑ p, Γ j o p * ricContr H T i p := by
    have h : ∀ i j, ∑ p, (∑ q, H q p * ricContr H T i q) * ricContr H T j p =
      ∑ p, ∑ q, H q p * (ricContr H T i q * ricContr H T j p) := fun i j => by
        simp only [sum_mul, mul_assoc]
    simp only [Γ_time, sub_mul, neg_mul, sum_sub_distrib, sum_neg_distrib, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, h, hs i j]
    rw [sum_comm]
    simp only [H_symm _, mul_comm (ricContr H T i _)]
  have h2 : ∀ i j, d i (ricContr H T j o) = (1 / 2 : ℝ) • d i (d j (∑ k, ∑ p, H p k *
      ricContr H T k p)) := fun i j => by
    rw [← two_mul_ricContr parallel_H d_comm Γ_symm H_symm curv_eq antisymm pair Γ_time j, two_mul,
      ← two_smul ℝ, Derivation.map_smul, smul_smul]
    norm_num
  rw [h1, h2, h2, d_comm]

end Closed

open ComponentCalculus Riemannian.Coord
open scoped ContDiff

variable {n : ℕ} {U : Set (Space (n + 1))} (hU : IsOpen U)
  {Γ : Space (n + 1) → Space (n + 1) →ₗ[ℝ] Space (n + 1) →ₗ[ℝ] Space (n + 1)}
  {H : Space (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {S : Riemannian.CovariantTensor (n + 1) 4}

section Values

variable {Γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → smoothAlgebra U}
  {H' : Fin (n + 1) → Fin (n + 1) → smoothAlgebra U}
  {T' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → smoothAlgebra U}
  (hH : ∀ (z : U) a b, evalAt z (H' a b) = H z a b)

include hH

/-- The derivative of the inverse metric in components. -/
theorem evalAt_parallel (hΓ : SameSymbols Γ' Γ) (z : U) (i a b : Fin (n + 1)) :
    evalAt z (partials hU i (H' a b) + ∑ l, (Γ' i l a * H' l b + Γ' i l b * H' a l)) =
      Riemannian.contravariantDerivative (fun y u v => Γ y u v) H z (vec i) a b := by
  have h := evalAt_partials hU (F := fun z => H z a b) (fun q => hH q a b) z i
  simp only [map_add, map_sum, map_mul, h, hΓ z, hH, sum_add_distrib, ← add_assoc]
  rfl

variable (hS : ∀ (z : U) a b c d, evalAt z (T' a b c d) = S ![a, b, c, d] z)

include hS

/-- The four-tensor with an index up in components. -/
theorem evalAt_raise (z : U) (a b c d : Fin (n + 1)) :
    evalAt z (∑ m, H' m d * T' a b c m) = ∑ m, S ![a, b, c, m] z * H z m d := by
  simp only [map_sum, map_mul, hH, hS, mul_comm (H _ _ _)]

/-- The derivative of the field of time in components. -/
theorem evalAt_time (z : U) (a b : Fin (n + 1)) :
    evalAt z (-(∑ p, H' p b * ricContr H' T' a p) -
        if a = b then algebraMap ℝ (smoothAlgebra U) (1 / 2) else 0) =
      -(Riemannian.ricciContraction (H z) (fun I => S I z) * H z) a b -
        if a = b then 1 / 2 else 0 := by
  have h : evalAt z (if a = b then algebraMap ℝ (smoothAlgebra U) (1 / 2) else 0) =
      if a = b then 1 / 2 else 0 := by
    split
    · exact (evalAt z).commutes _
    · exact map_zero _
  simp only [map_sub, map_neg, map_sum, map_mul, h, hH, ricContr, hS, mul_comm (H _ _ b)]
  rfl

end Values

variable (hΓ : ∀ a b c, ContDiffOn ℝ ∞ (fun z => Γ z (vec a) (vec b) c) U)
  (hH : ∀ a b, ContDiffOn ℝ ∞ (fun z => H z a b) U) (hS : ∀ I, ContDiffOn ℝ ∞ (S I) U)

include hU hΓ hH hS

/-- Official space-time structures with smooth components are space-times of the proofs. -/
theorem exists_spaceTime
    (h : Riemannian.IsSpaceTimeStructure (1 / 2) (fun z u v => Γ z u v) H S U) :
    ∃ P : SpaceTime (Fin (n + 1)) (smoothAlgebra U), P.o = 0 ∧
      SymbolLaplacian.IsRealised P.d P.Γ P.H (.refl _) U evalAt (fun z u v => Γ z u v) H ∧
      ∀ z a b c d, evalAt z (P.T a b c d) = S ![a, b, c, d] z := by
  let Γ' a b c := smoothFun _ (hΓ a b c)
  let H' a b := smoothFun _ (hH a b)
  let T' a b c d := smoothFun _ (hS ![a, b, c, d])
  have hΓ' : SameSymbols Γ' Γ := sameSymbols_smoothFun hΓ
  have hH' : ∀ (z : U) a b, evalAt z (H' a b) = H z a b := fun _ _ _ => rfl
  have hS' : ∀ (z : U) a b c d, evalAt z (T' a b c d) = S ![a, b, c, d] z := fun _ _ _ _ _ => rfl
  have d_comm : ∀ i j f, partials hU i (partials hU j f) = partials hU j (partials hU i f) :=
    fun i j f => dirDeriv_comm _ (hU.interior_eq.symm ▸ subset_closure) _ _ f
  have Γ_symm : ∀ i j l, Γ' i j l = Γ' j i l := fun i j l =>
    smoothAlgebra_ext fun z => congrArg (· l) (h.symm z z.2 _ _)
  have H_symm : ∀ a b, H' a b = H' b a := fun a b =>
    smoothAlgebra_ext fun z => (h.posSemidef z z.2).isHermitian.apply b a
  have parallel_H : ∀ i a b, partials hU i (H' a b) +
      ∑ l, (Γ' i l a * H' l b + Γ' i l b * H' a l) = 0 := fun i a b =>
    smoothAlgebra_ext fun z => by
      rw [evalAt_parallel hU hH' hΓ', h.parallel z z.2, map_zero, Matrix.zero_apply]
  have hcurv : ∀ i j k l, curv (partials hU) Γ' i j k l = ∑ a, H' a l * T' i j k a :=
    fun i j k l => smoothAlgebra_ext fun z => by
      rw [curv_eq hU hΓ', h.curvature_eq z z.2, evalAt_raise hH' hS']
  have antisymm : ∀ i j k l, T' i j k l = -T' j i k l := fun i j k l =>
    smoothAlgebra_ext fun z => (h.isCurvatureOperator z z.2).antisymm j i k l
  have pair : ∀ i j k l, T' i j k l = T' k l i j := fun i j k l =>
    smoothAlgebra_ext fun z => (h.isCurvatureOperator z z.2).pair_symm k l i j
  have antisymm_right : ∀ i j k l, T' i j k l = -T' i j l k := fun i j k l => by
    rw [pair, antisymm, pair l k i j]
  have Γ_time : ∀ a m, Γ' a 0 m = -(∑ p, H' p m * ricContr H' T' a p) -
      if a = m then algebraMap ℝ (smoothAlgebra U) (1 / 2) else 0 := fun a m =>
    smoothAlgebra_ext fun z => by
      rw [hΓ', h.time_eq z z.2, evalAt_time hH' hS']
  have eq_zero : ∀ f : Fin (n + 1) → smoothAlgebra U, (∀ l, ∑ a, H' a l * f a = 0) →
      ∀ a, a ≠ 0 → f a = 0 := fun f hf a ha => smoothAlgebra_ext fun z => by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 ha
    refine (h.mulVec_eq_zero_iff z z.2 fun a => evalAt z (f a)).1 (funext fun l => ?_) i
    rw [Pi.zero_apply, ← map_zero (evalAt z), ← hf l]
    simp only [H_symm _ l, map_sum, map_mul, hH']
    rfl
  have hB : ∀ i j k l, l ≠ 0 → T' i j k l + T' j k i l + T' k i j l = 0 := fun i j k =>
    eq_zero _ fun m => by
      simp only [mul_add, sum_add_distrib, ← hcurv]
      exact curv_bianchi Γ_symm i j k m
  have bianchi : ∀ i j k l, T' i j k l + T' j k i l + T' k i j l = 0 := fun i j k l => by
    rcases eq_or_ne l 0 with rfl | hl
    · rcases eq_or_ne k 0 with rfl | hk
      · have h0 : T' i j 0 0 = 0 := smoothAlgebra_ext fun z => by
          have h1 := congrArg (evalAt z) (antisymm_right i j 0 0)
          rw [map_neg] at h1
          rw [map_zero]
          linarith
        linear_combination h0 + pair 0 i j 0 + antisymm_right j 0 0 i
      · linear_combination antisymm_right i j k 0 + pair j k i 0 + antisymm i 0 j k + pair k i j 0 +
          antisymm_right j 0 k i - hB i j 0 k hk
    · exact hB i j k l hl
  exact ⟨{
    d := partials hU
    Γ := Γ'
    H := H'
    T := T'
    o := 0
    d_comm := d_comm
    Γ_symm := Γ_symm
    H_symm := H_symm
    parallel_H := parallel_H
    curv_eq := hcurv
    antisymm := antisymm
    antisymm_right := antisymm_right
    pair := pair
    bianchi := bianchi
    Γ_time := Γ_time
    eq_zero := eq_zero
    closed := closed parallel_H d_comm Γ_symm H_symm hcurv antisymm pair Γ_time },
    rfl, ⟨fun _ _ hF i z => evalAt_partials hU hF z i, hΓ', hH'⟩, hS'⟩

/-- **Space-time structures.** On an open set of space-time let a connection, an inverse metric and
a four-tensor with smooth components be given. They form an official space-time structure with
`μ = 1 / 2` if and only if they are the components of a space-time of the proofs and the inverse
metric is non-negative and degenerate in the direction of time alone. -/
theorem isSpaceTimeStructure_iff :
    Riemannian.IsSpaceTimeStructure (1 / 2) (fun z u v => Γ z u v) H S U ↔
      (∃ P : SpaceTime (Fin (n + 1)) (smoothAlgebra U), P.o = 0 ∧
        SymbolLaplacian.IsRealised P.d P.Γ P.H (.refl _) U evalAt (fun z u v => Γ z u v) H ∧
        ∀ z a b c d, evalAt z (P.T a b c d) = S ![a, b, c, d] z) ∧
      ∀ z ∈ U, (H z).PosSemidef ∧ ∀ θ, (H z).mulVec θ = 0 ↔ ∀ i : Fin n, θ i.succ = 0 := by
  refine ⟨fun h => ⟨exists_spaceTime hU hΓ hH hS h,
    fun z hz => ⟨h.posSemidef z hz, h.mulVec_eq_zero_iff z hz⟩⟩, fun ⟨⟨P, ho, hP, hT⟩, h⟩ => ?_⟩
  exact (SpaceTimeStructure.isSpaceTimeStructure_iff P hP
    (fun _ _ hF z => differentiableAt_of_evalAt hU hF z) (fun z u => (Γ z u).isLinear)
    (fun z v => ((Γ z).flip v).isLinear) hT ho).2 h

end Published3.Links.SpaceTimeData

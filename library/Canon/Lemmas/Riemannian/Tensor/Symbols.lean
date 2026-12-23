/-
Identities of a symmetric connection given by its symbols, with no metric.
-/
import Canon.Lemmas.Riemannian.Tensor.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Symmetric connections in components

For commuting derivations `d i` of an algebra `A` and symbols `Γ i j l`, symmetric in `i` and `j`
(the component `l` of `∇_i e_j`), this file has the identities that need no metric.

* `TensorCalc.curv`: the curvature `R i j k l`, the component `l` of `R(e_i, e_j) e_k`.
* `TensorCalc.cov_cov_sub`: the identity of Ricci.
* `TensorCalc.curv_antisymm`, `TensorCalc.curv_bianchi`: the algebraic identities.
* `TensorCalc.covCurv`, `TensorCalc.covCurv_bianchi`: the covariant derivative of the curvature and
  the second identity of Bianchi.
* `TensorCalc.sum_covCurv`: the trace of that derivative is the derivative of the Ricci tensor.
-/

namespace TensorCalc

open Finset Function

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℝ A]

/-- The curvature of the symbols. -/
def curv (d : ι → Derivation ℝ A A) (Γ : ι → ι → ι → A) (i j k l : ι) : A :=
  d i (Γ j k l) - d j (Γ i k l) + ∑ m, (Γ i m l * Γ j k m - Γ j m l * Γ i k m)

/-- The covariant derivative of the curvature: the last index is up. -/
def covCurv (d : ι → Derivation ℝ A A) (Γ : ι → ι → ι → A) (a i j k l : ι) : A :=
  d a (curv d Γ i j k l) + ∑ m, Γ a m l * curv d Γ i j k m - ∑ m, Γ a k m * curv d Γ i j m l -
    ∑ m, Γ a i m * curv d Γ m j k l - ∑ m, Γ a j m * curv d Γ i m k l

variable {d : ι → Derivation ℝ A A} {Γ : ι → ι → ι → A}
  (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hΓ : ∀ i j l, Γ i j l = Γ j i l)

/-- The curvature is antisymmetric in the plane. -/
theorem curv_antisymm (i j k l : ι) : curv d Γ i j k l = -curv d Γ j i k l := by
  simp only [curv, sum_sub_distrib]
  ring

include hΓ in
/-- The first identity of Bianchi. -/
theorem curv_bianchi (i j k l : ι) :
    curv d Γ i j k l + curv d Γ j k i l + curv d Γ k i j l = 0 := by
  simp only [curv, sum_sub_distrib, hΓ k j, hΓ k i, hΓ j i]
  ring

include hd hΓ in
/-- The identity of Ricci. -/
theorem cov_cov_sub {κ : Type*} [Fintype κ] [DecidableEq κ] (T : (κ → ι) → A) (i j : ι)
    (I : κ → ι) :
    cov d Γ (cov d Γ T) (cons i (cons j I)) - cov d Γ (cov d Γ T) (cons j (cons i I)) =
      -∑ s, ∑ l, curv d Γ i j (I s) l * T (update I s l) := by
  let f : ι → ι → A := fun i j => ∑ s, ∑ l, Γ i (I s) l * d j (T (update I s l))
  let E : ι → ι → κ → A := fun i j s => ∑ l, d i (Γ j (I s) l) * T (update I s l)
  let W : ι → ι → κ → A := fun i j s => ∑ l,
    (∑ m, Γ i m l * Γ j (I s) m) * T (update I s l)
  let H : ι → ι → A := fun i j => ∑ l, Γ i j l * cov d Γ T (cons l I)
  let Q : ι → ι → κ → κ → A := fun i j s t => if t = s then 0 else
    ∑ l, ∑ m, Γ i (I s) l * (Γ j (I t) m * T (update (update I s l) t m))
  have expand : ∀ i j, cov d Γ (cov d Γ T) (cons i (cons j I)) =
      d i (d j (T I)) - ((∑ s, E i j s) + f j i) -
        (H i j + (f i j - ((∑ s, W j i s) + ∑ s, ∑ t, Q i j s t))) := fun i j => by
    have hin : ∀ s, ∑ l, Γ i (I s) l * cov d Γ T (cons j (update I s l)) =
        (∑ l, Γ i (I s) l * d j (T (update I s l))) - (W j i s + ∑ t, Q i j s t) := fun s => by
      have hsplit : ∀ l, (∑ t, ∑ m, Γ j (update I s l t) m *
          T (update (update I s l) t m)) = (∑ m, Γ j l m * T (update I s m)) +
            ∑ t, if t = s then 0 else
              ∑ m, Γ j (I t) m * T (update (update I s l) t m) := fun l => by
        rw [← add_sum_erase univ _ (mem_univ s)]
        simp only [update_self, update_idem]
        congr 1
        rw [← add_sum_erase univ (fun t => if t = s then (0 : A) else
          ∑ m, Γ j (I t) m * T (update (update I s l) t m)) (mem_univ s)]
        rw [if_pos rfl, zero_add]
        exact sum_congr rfl fun t ht => by
          rw [if_neg (ne_of_mem_erase ht), update_of_ne (ne_of_mem_erase ht)]
      have hW : W j i s = ∑ l, Γ i (I s) l * ∑ m, Γ j l m * T (update I s m) := by
        simp only [W, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
      have hQ : (∑ t, Q i j s t) = ∑ l, Γ i (I s) l * ∑ t, if t = s then 0 else
          ∑ m, Γ j (I t) m * T (update (update I s l) t m) := by
        simp only [Q, mul_sum, mul_ite, mul_zero]
        rw [sum_comm (γ := ι)]
        exact sum_congr rfl fun t _ => by split <;> simp
      rw [hW, hQ, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [cov_cons, hsplit]
      ring
    rw [cov_cons, Fintype.sum_option]
    simp only [cons_none, cons_some, update_cons_none, update_cons_some] at hin ⊢
    rw [cov_cons, map_sub, map_sum]
    simp only [hin, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, sum_sub_distrib]
    simp only [E, f, H, cov_cons, mul_comm (T _)]
    ring
  have hR : ∑ s, ∑ l, curv d Γ i j (I s) l * T (update I s l) =
      (∑ s, E i j s) - (∑ s, E j i s) + ((∑ s, W i j s) - ∑ s, W j i s) := by
    simp only [curv, E, W, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  have hH : H i j = H j i := sum_congr rfl fun l _ => by rw [hΓ]
  have hQ : ∑ s, ∑ t, Q i j s t = ∑ s, ∑ t, Q j i s t := by
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
    by_cases hts : t = s
    · simp [Q, hts]
    · simp only [Q, hts, Ne.symm hts, if_false]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => sum_congr rfl fun l _ => ?_
      rw [update_comm hts]
      ring
  rw [expand i j, expand j i, hR, hH, hQ, hd i j]
  ring

include hd hΓ in
/-- The second identity of Bianchi. -/
theorem covCurv_bianchi (a i j k l : ι) :
    covCurv d Γ a i j k l + covCurv d Γ i j a k l + covCurv d Γ j a i k l = 0 := by
  let δ : ι → Matrix ι ι A → Matrix ι ι A := fun x M => Matrix.of fun p q => d x (M p q)
  let g : ι → Matrix ι ι A := fun x => Matrix.of fun p q => Γ x q p
  let ω : ι → ι → Matrix ι ι A := fun x z => δ x (g z) - δ z (g x) + (g x * g z - g z * g x)
  have δsub : ∀ x M N, δ x (M - N) = δ x M - δ x N := fun x M N => by
    ext p q
    simp [δ]
  have δadd : ∀ x M N, δ x (M + N) = δ x M + δ x N := fun x M N => by
    ext p q
    simp [δ]
  have δmul : ∀ x M N, δ x (M * N) = δ x M * N + M * δ x N := fun x M N => by
    ext p q
    simp only [δ, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, sum_add_distrib]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun m _ => mul_comm _ _
  have δcomm : ∀ x z M, δ x (δ z M) = δ z (δ x M) := fun x z M => by
    ext p q
    simp [δ, hd x z]
  have key : δ a (ω i j) + δ i (ω j a) + δ j (ω a i) + ((g a * ω i j - ω i j * g a) +
      (g i * ω j a - ω j a * g i) + (g j * ω a i - ω a i * g j)) = 0 := by
    simp only [ω, δsub, δadd, δmul, δcomm i a, δcomm j a, δcomm j i]
    noncomm_ring
  have hω : ∀ x z p q, ω x z p q = curv d Γ x z q p := fun x z p q => by
    simp [ω, δ, g, curv, Matrix.mul_apply, sum_sub_distrib]
  have h := congrFun (congrFun key l) k
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, δ, g, Matrix.of_apply, hω,
    Matrix.zero_apply, mul_comm (curv d Γ _ _ _ _) (Γ _ _ _)] at h
  have e : ∀ x z w, ∑ m, Γ x z m * curv d Γ w m k l = -∑ m, Γ z x m * curv d Γ m w k l :=
    fun x z w => by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun m _ => by rw [hΓ x z, curv_antisymm w m, mul_neg]
  simp only [covCurv]
  linear_combination h - e a j i - e i a j - e j i a

/-- The trace of the derivative of the curvature is the derivative of its trace. -/
theorem sum_covCurv (a i k : ι) :
    ∑ m, covCurv d Γ a m i k m = d a (∑ m, curv d Γ m i k m) -
      ∑ p, (Γ a i p * (∑ m, curv d Γ m p k m) + Γ a k p * (∑ m, curv d Γ m i p m)) := by
  have e1 : ∑ m, ∑ p, Γ a p m * curv d Γ m i k p = ∑ m, ∑ p, Γ a m p * curv d Γ p i k m :=
    sum_comm
  simp only [covCurv, map_sum, sum_add_distrib, sum_sub_distrib, mul_sum]
  rw [e1, sum_comm (f := fun m p => Γ a k p * curv d Γ m i p m),
    sum_comm (f := fun m p => Γ a i p * curv d Γ m p k m)]
  ring

end TensorCalc

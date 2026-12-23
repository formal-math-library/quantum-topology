/-
Functional calculus of the commutator with an element of integer spectrum.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Commutators with an element of integer spectrum

An element `S` of a complex algebra is annihilated by `∏_{k ≤ N} (X - k)` when it is, for
instance, a sum of `N` commuting idempotents.  It then has eigen-idempotents `P_k`, and a function
`f` on the integers acts on the algebra through the commutator with `S`, sending `a` to
`∑ f (k - l) • P_k * a * P_l`.

* `CommutingProjector.fallPoly N`: the polynomial `∏_{k ≤ N} (X - k)`.
* `CommutingProjector.aeval_fallPoly_sum`: it annihilates a sum of `N` commuting idempotents.
* `CommutingProjector.eigIdem N S k`: the eigen-idempotent of `S` for the eigenvalue `k`.
* `CommutingProjector.adCalc N S f`: the action of `f` through the commutator with `S`.
* `CommutingProjector.adCalc_eq_sum`: this action on a sum of eigenvectors of the commutator.
* `CommutingProjector.adCalc_add_left`: adding to `S` an element that commutes with `a` does not
  change the action on `a`.
-/

open Polynomial Finset

namespace CommutingProjector

/-- The polynomial with simple roots `0, …, N`. -/
noncomputable def fallPoly (N : ℕ) : ℂ[X] := Lagrange.nodal (range (N + 1)) fun k : ℕ => (k : ℂ)

/-- The polynomial with roots `0, …, N + 1` has one linear factor more. -/
theorem fallPoly_succ (N : ℕ) : fallPoly (N + 1) = fallPoly N * (X - C ((N : ℂ) + 1)) := by
  simp [fallPoly, Lagrange.nodal, prod_range_succ _ (N + 1)]

/-- Shifting by one, the polynomial with roots `0, …, N + 1` is a multiple of the one with roots
`0, …, N`. -/
theorem fallPoly_succ_comp (N : ℕ) :
    (fallPoly (N + 1)).comp (X + C 1) = fallPoly N * (X + C 1) := by
  simp only [fallPoly, Lagrange.nodal, Polynomial.prod_comp, sub_comp, X_comp, C_comp]
  rw [prod_range_succ' _ (N + 1)]
  refine congr_arg₂ (· * ·) (prod_congr rfl fun k _ => ?_) (by simp)
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

section Ring

variable {B : Type*} [Ring B] [Algebra ℂ B] {N : ℕ} {S : B}

/-- A polynomial of a sum with a commuting idempotent splits along the idempotent. -/
theorem aeval_add_idem {p : B} (hp : IsIdempotentElem p) (hc : Commute S p) (f : ℂ[X]) :
    aeval (S + p) f = aeval S f * (1 - p) + aeval S (f.comp (X + C 1)) * p := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, add_comp]; noncomm_ring
  | monomial n c =>
    have key : (S + p) ^ n = S ^ n * (1 - p) + (S + 1) ^ n * p := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : (1 - p) * (S + p) = S * (1 - p) := by
          rw [sub_mul, one_mul, mul_add, hp.eq, mul_sub, mul_one, hc.eq]; abel
        have h2 : p * (S + p) = (S + 1) * p := by
          rw [mul_add, hp.eq, add_mul, one_mul, hc.eq]
        rw [pow_succ (S + p), ih, add_mul, mul_assoc, h1, mul_assoc _ p, h2, ← mul_assoc,
          ← mul_assoc, ← pow_succ, ← pow_succ]
    simp [← C_mul_X_pow_eq_monomial, mul_comp, key, mul_add, mul_assoc]

/-- A sum of at most `N` commuting idempotents is annihilated by `∏_{k ≤ N} (X - k)`. -/
theorem aeval_fallPoly_sum {κ : Type*} (s : Finset κ) (p : κ → B)
    (hp : ∀ i ∈ s, IsIdempotentElem (p i)) (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (p i) (p j)) :
    aeval (∑ i ∈ s, p i) (fallPoly s.card) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fallPoly, Lagrange.nodal]
  | @insert a s ha ih =>
    have h0 := ih (fun i hi => hp i (mem_insert_of_mem hi))
      fun i hi j hj => hc i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hcs : Commute (∑ i ∈ s, p i) (p a) :=
      Commute.sum_left _ _ _ fun i hi => hc i (mem_insert_of_mem hi) a (mem_insert_self a s)
    rw [card_insert_of_notMem ha, sum_insert ha, add_comm (p a),
      aeval_add_idem (hp a (mem_insert_self a s)) hcs, fallPoly_succ_comp, fallPoly_succ]
    simp [h0]

variable (N S) in
/-- The eigen-idempotent of `S` for the eigenvalue `k ≤ N`. -/
noncomputable def eigIdem (k : ℕ) : B :=
  aeval S (Lagrange.basis (range (N + 1)) (fun j : ℕ => (j : ℂ)) k)

/-- A polynomial that vanishes at `0, …, N` annihilates an element annihilated by
`∏_{k ≤ N} (X - k)`. -/
theorem aeval_eq_zero_of_eval (hS : aeval S (fallPoly N) = 0) {f : ℂ[X]}
    (hf : ∀ k ≤ N, f.eval (k : ℂ) = 0) : aeval S f = 0 := by
  have h1 : ((range (N + 1) : Finset ℕ) : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun k : ℕ => X - C (k : ℂ)) := fun i _ j _ hij =>
    pairwise_coprime_X_sub_C (Nat.cast_injective (R := ℂ)) hij
  have h2 : ∀ k ∈ range (N + 1), X - C (k : ℂ) ∣ f := fun k hk =>
    dvd_iff_isRoot.2 (hf k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  obtain ⟨g, rfl⟩ := Finset.prod_dvd_of_coprime h1 h2
  rw [map_mul, show (∏ k ∈ range (N + 1), (X - C (k : ℂ))) = fallPoly N from rfl, hS, zero_mul]

/-- The Lagrange polynomial of the node `k` at the node `j`. -/
theorem eval_basis {k j : ℕ} (hk : k ≤ N) (hj : j ≤ N) :
    (Lagrange.basis (range (N + 1)) (fun i : ℕ => (i : ℂ)) k).eval (j : ℂ) =
      if k = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (v := fun i : ℕ => (i : ℂ))
      (Set.injOn_of_injective Nat.cast_injective) (mem_range.2 (Nat.lt_succ_iff.2 hk))
  · exact Lagrange.eval_basis_of_ne h (mem_range.2 (Nat.lt_succ_iff.2 hj))

/-- The eigen-idempotents add up to one. -/
theorem sum_eigIdem (N : ℕ) (S : B) : ∑ k ∈ range (N + 1), eigIdem N S k = 1 := by
  have h := Lagrange.sum_basis (F := ℂ) (s := range (N + 1)) (v := fun i : ℕ => (i : ℂ))
    (Set.injOn_of_injective Nat.cast_injective) nonempty_range_add_one
  simp only [eigIdem]
  rw [← map_sum, h, map_one]

/-- A polynomial in an element of a subalgebra lies in the subalgebra. -/
theorem aeval_mem_subalgebra {T : Subalgebra ℂ B} (hT : S ∈ T) (f : ℂ[X]) : aeval S f ∈ T :=
  aeval_algHom_apply T.val (⟨S, hT⟩ : T) f ▸ (aeval (⟨S, hT⟩ : T) f).2

/-- The eigen-idempotents commute with whatever commutes with `S`. -/
theorem eigIdem_commute {x : B} (h : Commute S x) (k : ℕ) : Commute (eigIdem N S k) x := by
  have hS : S ∈ Subalgebra.centralizer ℂ ({x} : Set B) :=
    Subalgebra.mem_centralizer_iff ℂ |>.2 fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h.eq.symm
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 (aeval_mem_subalgebra hS _) x rfl).symm

/-- The eigen-idempotents are orthogonal idempotents. -/
theorem eigIdem_mul (hS : aeval S (fallPoly N) = 0) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    eigIdem N S k * eigIdem N S l = if k = l then eigIdem N S k else 0 := by
  set b := Lagrange.basis (range (N + 1)) fun i : ℕ => (i : ℂ)
  have : aeval S (b k * b l - if k = l then b k else 0) = 0 := by
    refine aeval_eq_zero_of_eval hS fun j hj => ?_
    split_ifs with h
    · subst h
      simp [b, eval_basis hk hj]
      split_ifs <;> simp
    · simp [b, eval_basis hk hj, eval_basis hl hj]
      omega
  rw [map_sub, map_mul, sub_eq_zero] at this
  split_ifs with h <;> simpa [h, eigIdem, b] using this

/-- The eigen-idempotents are eigenvectors of `S`. -/
theorem mul_eigIdem (hS : aeval S (fallPoly N) = 0) {k : ℕ} (hk : k ≤ N) :
    S * eigIdem N S k = (k : ℂ) • eigIdem N S k := by
  have := aeval_eq_zero_of_eval hS (f := (X - C (k : ℂ)) *
    Lagrange.basis (range (N + 1)) (fun i : ℕ => (i : ℂ)) k) fun j hj => by
    rw [eval_mul, eval_basis hk hj]
    split_ifs with h <;> simp [h]
  simpa [eigIdem, sub_mul, sub_eq_zero, Algebra.smul_def] using this

/-- The eigen-idempotents are eigenvectors of `S` on the other side as well. -/
theorem eigIdem_mul_self (hS : aeval S (fallPoly N) = 0) {k : ℕ} (hk : k ≤ N) :
    eigIdem N S k * S = (k : ℂ) • eigIdem N S k := by
  rw [(eigIdem_commute (Commute.refl S) k).eq, mul_eigIdem hS hk]

variable (N S) in
/-- The action of the function `f` through the commutator with `S`. -/
noncomputable def adCalc (f : ℤ → ℂ) : B →ₗ[ℂ] B :=
  ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
    f ((k : ℤ) - l) • (LinearMap.mulLeft ℂ (eigIdem N S k)).comp
      (LinearMap.mulRight ℂ (eigIdem N S l))

/-- The action of `f` on an element. -/
theorem adCalc_apply (f : ℤ → ℂ) (a : B) : adCalc N S f a = ∑ k ∈ range (N + 1),
    ∑ l ∈ range (N + 1), f ((k : ℤ) - l) • (eigIdem N S k * a * eigIdem N S l) := by
  simp [adCalc, LinearMap.sum_apply, mul_assoc]

/-- Every element is the sum of its components between the eigen-idempotents. -/
theorem sum_components (a : B) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), eigIdem N S k * a * eigIdem N S l = a := by
  simp only [← mul_sum, sum_eigIdem, mul_one]
  rw [← sum_mul, sum_eigIdem, one_mul]

/-- A component of `a` is an eigenvector of the commutator with `S`. -/
theorem commutator_component (hS : aeval S (fallPoly N) = 0) {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N)
    (a : B) : S * (eigIdem N S k * a * eigIdem N S l) - eigIdem N S k * a * eigIdem N S l * S =
      (((k : ℤ) - l : ℤ) : ℂ) • (eigIdem N S k * a * eigIdem N S l) := by
  rw [← mul_assoc, ← mul_assoc, mul_eigIdem hS hk, mul_assoc _ _ S, eigIdem_mul_self hS hl,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← sub_smul]
  push_cast
  rfl

/-- The action of `f` on an eigenvector of the commutator with `S`. -/
theorem adCalc_of_eigen (hS : aeval S (fallPoly N) = 0) (f : ℤ → ℂ) {a : B} {j : ℤ}
    (ha : S * a - a * S = (j : ℂ) • a) : adCalc N S f a = f j • a := by
  rw [adCalc_apply]
  conv_rhs => rw [← sum_components (N := N) (S := S) a]
  simp only [smul_sum]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  rw [mem_range, Nat.lt_succ_iff] at hk hl
  by_cases h : (k : ℤ) - l = j
  · rw [h]
  · suffices h0 : eigIdem N S k * a * eigIdem N S l = 0 by simp [h0]
    have he : ((((k : ℤ) - l : ℤ) : ℂ) - j) • (eigIdem N S k * a * eigIdem N S l) = 0 := by
      rw [sub_smul, ← commutator_component hS hk hl a, sub_eq_zero]
      calc S * (eigIdem N S k * a * eigIdem N S l) - eigIdem N S k * a * eigIdem N S l * S
          = eigIdem N S k * (S * a - a * S) * eigIdem N S l := by
            rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← (eigIdem_commute (Commute.refl S) k).eq,
              mul_assoc _ _ S, (eigIdem_commute (Commute.refl S) l).eq]
            simp only [mul_assoc]
        _ = _ := by rw [ha, mul_smul_comm, smul_mul_assoc]
    refine (smul_eq_zero.1 he).resolve_left (sub_ne_zero.2 fun hh => h ?_)
    exact_mod_cast hh

/-- The action of `f` on a sum of eigenvectors of the commutator with `S`. -/
theorem adCalc_eq_sum (hS : aeval S (fallPoly N) = 0) (f : ℤ → ℂ) {κ : Type*} (s : Finset κ)
    (a : κ → B) (j : κ → ℤ) (ha : ∀ i ∈ s, S * a i - a i * S = (j i : ℂ) • a i) :
    adCalc N S f (∑ i ∈ s, a i) = ∑ i ∈ s, f (j i) • a i := by
  rw [map_sum]
  exact sum_congr rfl fun i hi => adCalc_of_eigen hS f (ha i hi)

/-- Adding to `S` an element that commutes with `S` and with `a` does not change the action of
`f` on `a`. -/
theorem adCalc_add_left (hS : aeval S (fallPoly N) = 0) {N' : ℕ} {S' : B}
    (hS' : aeval (S + S') (fallPoly N') = 0) (hc : Commute S S') {a : B} (ha : Commute a S')
    (f : ℤ → ℂ) : adCalc N' (S + S') f a = adCalc N S f a := by
  conv_lhs => rw [← sum_components (N := N) (S := S) a, ← sum_product']
  rw [adCalc_eq_sum hS' f _ _ fun x => (x.1 : ℤ) - x.2, adCalc_apply, ← sum_product']
  intro x hx
  simp only [mem_product, mem_range, Nat.lt_succ_iff] at hx
  have h : Commute S' (eigIdem N S x.1 * a * eigIdem N S x.2) :=
    ((eigIdem_commute hc _).symm.mul_right ha.symm).mul_right (eigIdem_commute hc _).symm
  rw [add_mul, mul_add, h.eq, add_sub_add_right_eq_sub, commutator_component hS hx.1 hx.2]

/-- An algebra homomorphism carries the eigen-idempotents to those of the image. -/
theorem map_eigIdem {B' : Type*} [Ring B'] [Algebra ℂ B'] {F : Type*} [FunLike F B B']
    [AlgHomClass F ℂ B B'] (φ : F) (N : ℕ) (S : B) (k : ℕ) :
    φ (eigIdem N S k) = eigIdem N (φ S) k :=
  (aeval_algHom_apply φ S _).symm

/-- An algebra homomorphism intertwines the actions of a function. -/
theorem map_adCalc {B' : Type*} [Ring B'] [Algebra ℂ B'] {F : Type*} [FunLike F B B']
    [AlgHomClass F ℂ B B'] (φ : F) (N : ℕ) (S : B) (f : ℤ → ℂ) (a : B) :
    φ (adCalc N S f a) = adCalc N (φ S) f (φ a) := by
  simp [adCalc_apply, map_sum, map_eigIdem φ]

/-- The action of a function stays in a subalgebra that contains `S` and the element. -/
theorem adCalc_mem {T : Subalgebra ℂ B} (hT : S ∈ T) {a : B} (ha : a ∈ T) (f : ℤ → ℂ) :
    adCalc N S f a ∈ T := by
  rw [adCalc_apply]
  exact sum_mem fun k _ => sum_mem fun l _ => Subalgebra.smul_mem _ (mul_mem (mul_mem
    (aeval_mem_subalgebra hT _) ha) (aeval_mem_subalgebra hT _)) _

end Ring

section Star

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {N : ℕ} {S : B}

/-- The star of a polynomial in a self-adjoint element has the conjugate coefficients. -/
theorem star_aeval (hs : IsSelfAdjoint S) (f : ℂ[X]) :
    star (aeval S f) = aeval S (f.map (starRingEnd ℂ)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n c =>
    simp only [Polynomial.map_monomial, aeval_monomial, star_mul, star_pow, hs.star_eq,
      ← algebraMap_star_comm, starRingEnd_apply]
    exact (Algebra.commutes _ _).symm

/-- The eigen-idempotents of a self-adjoint element are self-adjoint. -/
theorem star_eigIdem (hs : IsSelfAdjoint S) (k : ℕ) : star (eigIdem N S k) = eigIdem N S k := by
  rw [eigIdem, star_aeval hs]
  congr 1
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, map_inv₀]

end Star

end CommutingProjector

import Canon.QHolonomic.RecursionIdeal
import Canon.Lemmas.QHolonomic.Relations
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The action of the `q`-Weyl algebra on discrete functions, in coordinates

This file computes the action of products of generators of the `q`-Weyl algebra on a discrete
function `f : (ι → ℕ) → M`: a product of `m` generators sends `f` to a power of `q` times a
twisted shift `n ↦ q ^ (a ⬝ n) • f (n + b)` with exponents `a`, `b` bounded by `m`. It also shows
that the action commutes with linear maps of the module of values, so that the recursion ideal
can only grow under such maps. In one variable, when the ground ring is a domain and the powers
of `q` are pairwise distinct, the action on the functions with values in the ground ring is
faithful, and the indicator function of the powers of two satisfies no recursion relation: the
gaps between the powers of two grow, so that an operator of a given order sees at most one
nonzero value at a time.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QHolonomic

namespace QWeylAlgebra

variable {R : Type*} [CommRing R] {q : R} {ι : Type*} [DecidableEq ι] {M : Type*}
  [AddCommMonoid M] [Module R M]

/-- The generator `Q i` multiplies the value at `n` by `q ^ n i`. -/
theorem toEnd_Q_apply (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (Q q i) f n = q ^ n i • f n := by
  rw [toEnd, lift_Q]
  rfl

/-- The generator `E i` shifts the `i`-th variable by one. -/
theorem toEnd_E_apply (i : ι) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (E q i) f n = f (n + Pi.single i 1) := by
  rw [toEnd, lift_E]
  rfl

/-- The action commutes with linear maps of the module of values. -/
theorem toEnd_comp_linearMap {M' : Type*} [AddCommMonoid M'] [Module R M'] (ψ : M →ₗ[R] M')
    (P : QWeylAlgebra R q ι) (f : (ι → ℕ) → M) :
    toEnd M' q P (fun n => ψ (f n)) = fun n => ψ (toEnd M q P f n) := by
  induction P using induction generalizing f with
  | h_alg r =>
    funext n
    simp [Algebra.algebraMap_eq_smul_one]
  | hQ i =>
    funext n
    simp [toEnd_Q_apply]
  | hE i =>
    funext n
    simp [toEnd_E_apply]
  | h_add x y hx hy =>
    funext n
    simp [hx, hy]
  | h_mul x y hx hy =>
    simp only [map_mul, Module.End.mul_apply]
    rw [hy f, hx]

end QWeylAlgebra

variable {R : Type*} [CommRing R] {q : R} {ι : Type*} [DecidableEq ι]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- The recursion ideal can only grow under a linear map of the module of values. -/
theorem recursionIdeal_le_comp {M' : Type*} [AddCommMonoid M'] [Module R M'] (ψ : M →ₗ[R] M')
    (f : (ι → ℕ) → M) : recursionIdeal q f ≤ recursionIdeal q fun n => ψ (f n) := by
  intro P hP
  rw [mem_recursionIdeal] at hP ⊢
  rw [QWeylAlgebra.toEnd_comp_linearMap, hP]
  funext n
  simp

/-- The recursion ideal does not change under an injective linear map of the module of
values. -/
theorem recursionIdeal_comp_of_injective {M' : Type*} [AddCommMonoid M'] [Module R M']
    (ψ : M →ₗ[R] M') (hψ : Function.Injective ψ) (f : (ι → ℕ) → M) :
    recursionIdeal q (fun n => ψ (f n)) = recursionIdeal q f := by
  refine le_antisymm ?_ (recursionIdeal_le_comp ψ f)
  intro P hP
  rw [mem_recursionIdeal] at hP ⊢
  rw [QWeylAlgebra.toEnd_comp_linearMap] at hP
  funext n
  apply hψ
  have := congrFun hP n
  simpa using this

/-- Evaluation of the operators at a discrete function `f`: the `R`-linear map `P ↦ P • f`. -/
def evalAt (q : R) (f : (ι → ℕ) → M) : QWeylAlgebra R q ι →ₗ[R] ((ι → ℕ) → M) :=
  (LinearMap.applyₗ f).comp (QWeylAlgebra.toEnd M q).toLinearMap

theorem evalAt_apply (f : (ι → ℕ) → M) (P : QWeylAlgebra R q ι) :
    evalAt q f P = QWeylAlgebra.toEnd M q P f :=
  rfl

/-- The kernel of the evaluation at `f` is the recursion ideal of `f`. -/
theorem ker_evalAt (f : (ι → ℕ) → M) :
    LinearMap.ker (evalAt q f) = (recursionIdeal q f).restrictScalars R := by
  ext P
  rfl

variable [Fintype ι]

/-- The twisted shift `n ↦ q ^ (a ⬝ n) • f (n + b)` of a discrete function `f`. -/
def twist (q : R) (a b : ι → ℕ) (f : (ι → ℕ) → M) : (ι → ℕ) → M :=
  fun n => q ^ (∑ i, a i * n i) • f (n + b)

omit [DecidableEq ι] in
theorem twist_zero (f : (ι → ℕ) → M) : twist q 0 0 f = f := by
  funext n
  simp [twist]

theorem toEnd_Q_twist (i : ι) (a b : ι → ℕ) (f : (ι → ℕ) → M) :
    QWeylAlgebra.toEnd M q (QWeylAlgebra.Q q i) (twist q a b f) =
      twist q (a + Pi.single i 1) b f := by
  funext n
  rw [QWeylAlgebra.toEnd_Q_apply]
  simp only [twist, smul_smul, ← pow_add]
  congr 2
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, add_comm]

theorem toEnd_E_twist (i : ι) (a b : ι → ℕ) (f : (ι → ℕ) → M) :
    QWeylAlgebra.toEnd M q (QWeylAlgebra.E q i) (twist q a b f) =
      q ^ a i • twist q a (b + Pi.single i 1) f := by
  funext n
  rw [QWeylAlgebra.toEnd_E_apply]
  simp only [twist, Pi.smul_apply, smul_smul, ← pow_add]
  have h1 : n + Pi.single i 1 + b = n + (b + Pi.single i 1) := by
    rw [add_assoc, add_comm (Pi.single i 1) b]
  rw [h1]
  congr 2
  simp [mul_add, Finset.sum_add_distrib, Pi.single_apply, add_comm]

/-- A product of generators of the `q`-Weyl algebra sends `f` to a power of `q` times a twisted
shift of `f` whose exponents are bounded by the number of factors. -/
theorem exists_toEnd_listProd (l : List (ι ⊕ ι)) :
    ∃ (c : ℕ) (a b : ι → ℕ), (∀ i, a i ≤ l.length) ∧ (∀ i, b i ≤ l.length) ∧
      ∀ f : (ι → ℕ) → M, QWeylAlgebra.toEnd M q
        (l.map (Sum.elim (QWeylAlgebra.Q q) (QWeylAlgebra.E q))).prod f =
          q ^ c • twist q a b f := by
  induction l with
  | nil =>
    refine ⟨0, 0, 0, fun i => le_rfl, fun i => le_rfl, fun f => ?_⟩
    simp [twist_zero]
  | cons x l ih =>
    obtain ⟨c, a, b, ha, hb, h⟩ := ih
    rcases x with i | i
    · refine ⟨c, a + Pi.single i 1, b, fun j => ?_, fun j => (hb j).trans (by simp), fun f => ?_⟩
      · have h1 : (Pi.single i 1 : ι → ℕ) j ≤ 1 := by
          by_cases hj : j = i
          · subst hj
            simp
          · simp [hj]
        simp only [Pi.add_apply, List.length_cons]
        exact Nat.add_le_add (ha j) h1
      · simp only [List.map_cons, List.prod_cons, Sum.elim_inl, map_mul, Module.End.mul_apply]
        rw [h f, map_smul, toEnd_Q_twist]
    · refine ⟨c + a i, a, b + Pi.single i 1, fun j => (ha j).trans (by simp), fun j => ?_,
        fun f => ?_⟩
      · have h1 : (Pi.single i 1 : ι → ℕ) j ≤ 1 := by
          by_cases hj : j = i
          · subst hj
            simp
          · simp [hj]
        simp only [Pi.add_apply, List.length_cons]
        exact Nat.add_le_add (hb j) h1
      · simp only [List.map_cons, List.prod_cons, Sum.elim_inr, map_mul, Module.End.mul_apply]
        rw [h f, map_smul, toEnd_E_twist, smul_smul, pow_add]

namespace QWeylAlgebra

variable {R : Type*} [CommRing R] {q : R} {ι : Type*} [DecidableEq ι] {M : Type*}
  [AddCommMonoid M] [Module R M]

/-- The power `Q i ^ a` multiplies the value at `n` by `q ^ (a * n i)`. -/
theorem toEnd_Q_pow_apply (i : ι) (a : ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (Q q i ^ a) f n = q ^ (a * n i) • f n := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, ih, toEnd_Q_apply, smul_smul, ← pow_add]
    congr 2
    ring

/-- The power `E i ^ b` shifts the `i`-th variable by `b`. -/
theorem toEnd_E_pow_apply (i : ι) (b : ℕ) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (E q i ^ b) f n = f (n + Pi.single i b) := by
  induction b generalizing f with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, ih, toEnd_E_apply, add_assoc, ← Pi.single_add]

/-- A polynomial in `Q i` multiplies the value at `n` by its value at `q ^ n i`. -/
theorem toEnd_aeval_Q_apply (i : ι) (p : Polynomial R) (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (Polynomial.aeval (Q q i) p) f n = p.eval (q ^ n i) • f n := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, h₁, h₂, Polynomial.eval_add, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, map_mul, Module.End.mul_apply, AlgHom.commutes,
      Module.algebraMap_end_apply, Pi.smul_apply, toEnd_Q_pow_apply, Polynomial.eval_monomial,
      smul_smul, ← pow_mul, mul_comm k]

/-- The action of a linear combination of the monomials `Q i ^ a * E i ^ b`. -/
theorem toEnd_sum_monomials_apply (i : ι) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R)
    (f : (ι → ℕ) → M) (n : ι → ℕ) :
    toEnd M q (∑ p ∈ s, c p • (Q q i ^ p.1 * E q i ^ p.2)) f n =
      ∑ p ∈ s, (c p * q ^ (p.1 * n i)) • f (n + Pi.single i p.2) := by
  simp only [map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Finset.sum_apply, Pi.smul_apply, toEnd_Q_pow_apply, toEnd_E_pow_apply,
    smul_smul]

/-- A vanishing criterion for coefficients: if for infinitely many `N` the sum of the
`c p * q ^ (p.1 * N)` over the `p` in `s` with second entry `p₀.2` is zero, then `c p₀ = 0`, when
`R` is a domain and the powers of `q` are pairwise distinct. -/
theorem eq_zero_of_infinite_sum_pow_eq_zero [IsDomain R]
    (hq : Function.Injective fun n : ℕ => q ^ n) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R)
    {p₀ : ℕ × ℕ} (hp₀ : p₀ ∈ s)
    (h : {N : ℕ | ∑ p ∈ s with p.2 = p₀.2, c p * q ^ (p.1 * N) = 0}.Infinite) : c p₀ = 0 := by
  classical
  -- the polynomial whose coefficients are the `c p` with `p.2 = p₀.2`
  set P : Polynomial R := ∑ p ∈ s with p.2 = p₀.2, Polynomial.monomial p.1 (c p) with hP
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ((h.image hq.injOn).mono ?_)
    rintro _ ⟨N, hN, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) hN
    rw [Polynomial.eval_monomial, ← pow_mul, mul_comm N]
  have h2 := congrArg (fun A => Polynomial.coeff A p₀.1) hP0
  simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h2
  rw [Finset.sum_eq_single p₀] at h2
  · simpa using h2
  · intro p hp hne
    rw [Finset.mem_filter] at hp
    rw [if_neg]
    intro h
    exact hne (Prod.ext h hp.2)
  · intro h
    exact (h (Finset.mem_filter.2 ⟨hp₀, rfl⟩)).elim

/-- A linear combination of the monomials `Q i ^ a * E i ^ b` that acts as zero on the
`R`-valued discrete functions has all its coefficients zero, when `R` is a domain and the powers
of `q` are pairwise distinct. -/
theorem eq_zero_of_toEnd_sum_monomials_eq_zero [IsDomain R]
    (hq : Function.Injective fun n : ℕ => q ^ n) (i : ι) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R)
    (h : toEnd R q (∑ p ∈ s, c p • (Q q i ^ p.1 * E q i ^ p.2)) = 0) : ∀ p ∈ s, c p = 0 := by
  classical
  intro p₀ hp₀
  refine eq_zero_of_infinite_sum_pow_eq_zero hq s c hp₀ (Set.infinite_of_forall_exists_gt
    fun N₀ => ⟨N₀ + 1, ?_, Nat.lt_succ_self N₀⟩)
  -- apply the operator to the indicator function of `n i = N + p₀.2` at `n i = N`
  have h1 := congrArg (fun A : Module.End R ((ι → ℕ) → R) => A
    (fun n : ι → ℕ => if n i = N₀ + 1 + p₀.2 then (1 : R) else 0) (Pi.single i (N₀ + 1))) h
  simp only [toEnd_sum_monomials_apply, LinearMap.zero_apply, Pi.zero_apply, Pi.add_apply,
    Pi.single_eq_same, smul_eq_mul, mul_ite, mul_one, mul_zero, add_right_inj] at h1
  rw [Set.mem_ofPred_eq, Finset.sum_filter]
  exact h1

/-- In one variable the `q`-Weyl algebra acts faithfully on the discrete functions with values
in the ground ring, when this ring is a domain and the powers of `q` are pairwise distinct. -/
theorem toEnd_injective [Unique ι] [IsDomain R] (hq : Function.Injective fun n : ℕ => q ^ n) :
    Function.Injective (toEnd R q : QWeylAlgebra R q ι →ₐ[R] Module.End R ((ι → ℕ) → R)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hmem : P ∈ Submodule.span R (Set.range fun p : ℕ × ℕ =>
      Q q (default : ι) ^ p.1 * E q (default : ι) ^ p.2) := by
    rw [span_Q_pow_mul_E_pow]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  rw [Finsupp.sum] at hP ⊢
  have h0 := eq_zero_of_toEnd_sum_monomials_eq_zero hq (default : ι) c.support c hP
  exact Finset.sum_eq_zero fun p hp => by rw [h0 p hp, zero_smul]

end QWeylAlgebra

open QWeylAlgebra

variable {R : Type*} [CommRing R] {q : R} {ι : Type*} [DecidableEq ι]

/-- A power of two strictly between `2 ^ k / 2` and `2 * 2 ^ k` is `2 ^ k`. -/
theorem pow_two_eq_of_lt_of_lt {j k : ℕ} (h1 : 2 ^ k < 2 * 2 ^ j) (h2 : 2 ^ j < 2 * 2 ^ k) :
    j = k := by
  rw [← pow_succ'] at h1 h2
  have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
  omega

/-- The indicator function of the powers of two satisfies no recursion relation: its recursion
ideal in the `q`-Weyl algebra of one variable is zero, when the ground ring is a domain and the
powers of `q` are pairwise distinct. -/
theorem recursionIdeal_indicator_pow_two [Unique ι] [IsDomain R]
    (hq : Function.Injective fun n : ℕ => q ^ n) :
    recursionIdeal q
      (Set.indicator {n : ι → ℕ | ∃ k : ℕ, n default = 2 ^ k} fun _ => (1 : R)) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro P hP
  rw [mem_recursionIdeal] at hP
  have hmem : P ∈ Submodule.span R (Set.range fun p : ℕ × ℕ =>
      Q q (default : ι) ^ p.1 * E q (default : ι) ^ p.2) := by
    rw [span_Q_pow_mul_E_pow]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  rw [Finsupp.sum] at hP ⊢
  -- the values of the function
  have hval : ∀ N b : ℕ, Set.indicator {n : ι → ℕ | ∃ k : ℕ, n default = 2 ^ k}
      (fun _ => (1 : R)) ((fun _ => N) + Pi.single default b) =
        if ∃ j : ℕ, N + b = 2 ^ j then 1 else 0 := by
    intro N b
    rw [Set.indicator_apply]
    simp
  -- a bound for the orders of the shifts that occur
  set B := c.support.sup Prod.snd with hB
  have hBle : ∀ p ∈ c.support, p.2 ≤ B := fun p hp => Finset.le_sup (f := Prod.snd) hp
  have h0 : ∀ p₀ ∈ c.support, c p₀ = 0 := by
    intro p₀ hp₀
    refine eq_zero_of_infinite_sum_pow_eq_zero hq c.support c hp₀
      (Set.infinite_of_forall_exists_gt fun N₀ => ?_)
    -- evaluate at `N = 2 ^ k - p₀.2` with `k` large
    set k := N₀ + B + 2 with hk
    have hpow : N₀ + B + 2 < 2 ^ k := Nat.lt_two_pow_self
    have hpow' : 2 ^ k = 2 * 2 ^ (N₀ + B + 1) := by rw [hk, pow_succ']
    have hpow'' : N₀ + B + 1 < 2 ^ (N₀ + B + 1) := Nat.lt_two_pow_self
    have hp₀B := hBle p₀ hp₀
    refine ⟨2 ^ k - p₀.2, ?_, by omega⟩
    have h1 := congrFun hP (fun _ => 2 ^ k - p₀.2)
    rw [toEnd_sum_monomials_apply] at h1
    rw [Set.mem_ofPred_eq, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h1
    have hpB := hBle p hp
    rw [hval, smul_eq_mul]
    by_cases hp2 : p.2 = p₀.2
    · have hex : ∃ j : ℕ, 2 ^ k - p₀.2 + p.2 = 2 ^ j := ⟨k, by omega⟩
      rw [if_pos hp2, if_pos hex, mul_one]
    · have hnex : ¬∃ j : ℕ, 2 ^ k - p₀.2 + p.2 = 2 ^ j := by
        rintro ⟨j, hj⟩
        have hjk : j = k := by
          refine pow_two_eq_of_lt_of_lt ?_ ?_ <;> omega
        subst hjk
        omega
      rw [if_neg hp2, if_neg hnex, mul_zero]
  exact Finset.sum_eq_zero fun p hp => by rw [h0 p hp, zero_smul]

end QHolonomic

end

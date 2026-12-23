import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Extreme degrees of a Kauffman state sum

Model-free lemmas on Laurent polynomials of the form
`∑ S, T ^ (n - 2 |S|) * (-T ^ 2 - T ^ (-2)) ^ (c S)`, the sum running over all subsets `S` of a
finite set of `n` crossings and `c S` being a natural number (the number of circles of the state
in which exactly the crossings of `S` are `B`-smoothed).  Nothing is assumed about where `c`
comes from except that it changes by at most one when one crossing is switched.

* `StateSum.stateSum_supportedIn`: all exponents lie in `[-n - 2 c(univ), n + 2 c(∅)]`.
* `StateSum.coeff_stateSum_top`, `StateSum.coeff_stateSum_bot`: under adequacy the two extreme
  coefficients are `(-1) ^ c(∅)` and `(-1) ^ c(univ)`.
* `StateSum.card_le_card_of_unit_mul`: the comparison of crossing numbers behind the
  Kauffman–Murasugi–Thistlethwaite theorem.
-/

namespace StateSum

open LaurentPolynomial

/-! ### Laurent polynomials with exponents in an interval -/

/-- All exponents of the Laurent polynomial `f` lie in the interval `[a, b]`. -/
def SupportedIn (f : ℤ[T;T⁻¹]) (a b : ℤ) : Prop :=
  ∀ k : ℤ, f.coeff k ≠ 0 → a ≤ k ∧ k ≤ b

/-- A Laurent polynomial with exponents in `[a, b]` has zero coefficient above `b`. -/
theorem SupportedIn.coeff_eq_zero_of_lt {f : ℤ[T;T⁻¹]} {a b k : ℤ} (h : SupportedIn f a b)
    (hk : b < k) : f.coeff k = 0 := by
  by_contra h0
  exact absurd (h k h0).2 (not_le.mpr hk)

/-- A Laurent polynomial with exponents in `[a, b]` has zero coefficient below `a`. -/
theorem SupportedIn.coeff_eq_zero_of_gt {f : ℤ[T;T⁻¹]} {a b k : ℤ} (h : SupportedIn f a b)
    (hk : k < a) : f.coeff k = 0 := by
  by_contra h0
  exact absurd (h k h0).1 (not_le.mpr hk)

/-- The zero polynomial has its exponents in every interval. -/
theorem supportedIn_zero (a b : ℤ) : SupportedIn 0 a b := by
  intro k hk
  simp at hk

/-- Enlarging the interval keeps the exponents inside. -/
theorem SupportedIn.mono {f : ℤ[T;T⁻¹]} {a b a' b' : ℤ} (h : SupportedIn f a b) (ha : a' ≤ a)
    (hb : b ≤ b') : SupportedIn f a' b' := fun k hk =>
  ⟨ha.trans (h k hk).1, (h k hk).2.trans hb⟩

/-- A sum of two Laurent polynomials with exponents in `[a, b]` has exponents in `[a, b]`. -/
theorem SupportedIn.add {f g : ℤ[T;T⁻¹]} {a b : ℤ} (hf : SupportedIn f a b)
    (hg : SupportedIn g a b) : SupportedIn (f + g) a b := by
  intro k hk
  by_cases h : f.coeff k = 0
  · refine hg k fun h' => hk ?_
    simp [h, h']
  · exact hf k h

/-- The negative of a Laurent polynomial with exponents in `[a, b]` has exponents in `[a, b]`. -/
theorem SupportedIn.neg {f : ℤ[T;T⁻¹]} {a b : ℤ} (hf : SupportedIn f a b) :
    SupportedIn (-f) a b := by
  intro k hk
  refine hf k fun h' => hk ?_
  simp [h']

/-- A finite sum of Laurent polynomials with exponents in `[a, b]` has exponents in `[a, b]`. -/
theorem supportedIn_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹]) {a b : ℤ}
    (h : ∀ i ∈ s, SupportedIn (f i) a b) : SupportedIn (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedIn_zero a b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Multiplying by `T ^ m` shifts every coefficient by `m`. -/
theorem coeff_T_mul (f : ℤ[T;T⁻¹]) (m k : ℤ) : (T m * f).coeff k = f.coeff (k - m) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  ring

/-- Multiplying by `T ^ m` shifts the interval of exponents by `m`. -/
theorem SupportedIn.T_mul {f : ℤ[T;T⁻¹]} {a b : ℤ} (hf : SupportedIn f a b) (m : ℤ) :
    SupportedIn (T m * f) (a + m) (b + m) := by
  intro k hk
  rw [coeff_T_mul] at hk
  have := hf _ hk
  constructor <;> linarith [this.1, this.2]

/-! ### The loop value -/

/-- The value `δ = -T ^ 2 - T ^ (-2)` of a circle in the Kauffman bracket. -/
noncomputable def loopValue : ℤ[T;T⁻¹] := -T 2 - T (-2)

/-- Multiplying by `δ` combines the coefficients two steps below and two steps above. -/
theorem coeff_loopValue_mul (f : ℤ[T;T⁻¹]) (k : ℤ) :
    (loopValue * f).coeff k = -f.coeff (k - 2) - f.coeff (k + 2) := by
  rw [loopValue, sub_mul, neg_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg]
  simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, coeff_T_mul,
    sub_neg_eq_add]

/-- The `c`-th power of the loop value has its exponents in `[-2c, 2c]`. -/
theorem supportedIn_loopValue_pow (c : ℕ) :
    SupportedIn (loopValue ^ c) (-(2 * (c : ℤ))) (2 * (c : ℤ)) := by
  induction c with
  | zero =>
    intro k hk
    rw [pow_zero, ← T_zero, T, AddMonoidAlgebra.coeff_single] at hk
    have hk0 : k = 0 := by
      by_contra hne
      exact hk (Finsupp.single_eq_of_ne (by simpa using hne))
    subst hk0
    simp
  | succ c ih =>
    intro k hk
    rw [pow_succ', coeff_loopValue_mul] at hk
    by_cases h1 : (loopValue ^ c).coeff (k - 2) = 0
    · have h2 : (loopValue ^ c).coeff (k + 2) ≠ 0 := fun h2 => hk (by simp [h1, h2])
      have := ih _ h2
      push_cast
      constructor <;> linarith [this.1, this.2]
    · have := ih _ h1
      push_cast
      constructor <;> linarith [this.1, this.2]

/-- The top coefficient of the `c`-th power of the loop value is `(-1) ^ c`. -/
theorem coeff_loopValue_pow_top (c : ℕ) :
    (loopValue ^ c).coeff (2 * (c : ℤ)) = (-1) ^ c := by
  induction c with
  | zero =>
    rw [pow_zero, ← T_zero, T, AddMonoidAlgebra.coeff_single]
    simp
  | succ c ih =>
    rw [pow_succ', coeff_loopValue_mul]
    have h1 : (2 * ((c + 1 : ℕ) : ℤ)) - 2 = 2 * (c : ℤ) := by push_cast; ring
    have h2 : (loopValue ^ c).coeff (2 * ((c + 1 : ℕ) : ℤ) + 2) = 0 :=
      (supportedIn_loopValue_pow c).coeff_eq_zero_of_lt (by push_cast; linarith)
    rw [h1, h2, ih, pow_succ]
    ring

/-- The bottom coefficient of the `c`-th power of the loop value is `(-1) ^ c`. -/
theorem coeff_loopValue_pow_bot (c : ℕ) :
    (loopValue ^ c).coeff (-(2 * (c : ℤ))) = (-1) ^ c := by
  induction c with
  | zero =>
    rw [pow_zero, ← T_zero, T, AddMonoidAlgebra.coeff_single]
    simp
  | succ c ih =>
    rw [pow_succ', coeff_loopValue_mul]
    have h1 : -(2 * ((c + 1 : ℕ) : ℤ)) + 2 = -(2 * (c : ℤ)) := by push_cast; ring
    have h2 : (loopValue ^ c).coeff (-(2 * ((c + 1 : ℕ) : ℤ)) - 2) = 0 :=
      (supportedIn_loopValue_pow c).coeff_eq_zero_of_gt (by push_cast; linarith)
    rw [h1, h2, ih, pow_succ]
    ring

/-! ### Least and greatest exponents -/

/-- `a` is the least and `b` the greatest exponent of the Laurent polynomial `f`. -/
def Extremes (f : ℤ[T;T⁻¹]) (a b : ℤ) : Prop :=
  f.coeff a ≠ 0 ∧ f.coeff b ≠ 0 ∧ SupportedIn f a b

/-- The extreme exponents lie inside every interval that contains all exponents. -/
theorem Extremes.le_of_supportedIn {f : ℤ[T;T⁻¹]} {a b a' b' : ℤ} (h : Extremes f a b)
    (h' : SupportedIn f a' b') : a' ≤ a ∧ b ≤ b' :=
  ⟨(h' a h.1).1, (h' b h.2.1).2⟩

/-- The least and the greatest exponent of a Laurent polynomial are unique. -/
theorem Extremes.unique {f : ℤ[T;T⁻¹]} {a b a' b' : ℤ} (h : Extremes f a b)
    (h' : Extremes f a' b') : a = a' ∧ b = b' := by
  have h1 := h.le_of_supportedIn h'.2.2
  have h2 := h'.le_of_supportedIn h.2.2
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h1.2 h2.2⟩

/-- Multiplying by `T ^ k` shifts the extreme exponents by `k`. -/
theorem Extremes.T_mul {f : ℤ[T;T⁻¹]} {a b : ℤ} (h : Extremes f a b) (k : ℤ) :
    Extremes (T k * f) (a + k) (b + k) := by
  refine ⟨?_, ?_, h.2.2.T_mul k⟩
  · rw [coeff_T_mul, add_sub_cancel_right]
    exact h.1
  · rw [coeff_T_mul, add_sub_cancel_right]
    exact h.2.1

/-- Changing the sign does not change the extreme exponents. -/
theorem Extremes.neg {f : ℤ[T;T⁻¹]} {a b : ℤ} (h : Extremes f a b) : Extremes (-f) a b := by
  refine ⟨?_, ?_, h.2.2.neg⟩
  · simpa using h.1
  · simpa using h.2.1

/-! ### The state sum -/

section StateSum

/-- The Kauffman state sum of a circle count `c`: the sum over all sets `S` of crossings (the
crossings that are `B`-smoothed) of `T ^ (n - 2 |S|) * δ ^ (c S)`, where `n` is the number of
crossings. -/
noncomputable def stateSum {C : Type*} [Fintype C] (c : Finset C → ℕ) : ℤ[T;T⁻¹] :=
  ∑ S : Finset C, T ((Fintype.card C : ℤ) - 2 * (S.card : ℤ)) * loopValue ^ c S

/-- Switching one crossing changes the count `c` by at most one. -/
def Lipschitz {C : Type*} [DecidableEq C] (c : Finset C → ℕ) : Prop :=
  ∀ (S : Finset C) (x : C), x ∉ S → c (insert x S) ≤ c S + 1 ∧ c S ≤ c (insert x S) + 1

/-- Switching the crossings of a set `U` changes a Lipschitz count by at most `|U|`. -/
theorem Lipschitz.union_disjoint {C : Type*} [DecidableEq C] {c : Finset C → ℕ}
    (hc : Lipschitz c) (S U : Finset C) (h : Disjoint S U) :
    c (S ∪ U) ≤ c S + U.card ∧ c S ≤ c (S ∪ U) + U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert x U hx ih =>
    rw [Finset.disjoint_insert_right] at h
    have ih' := ih h.2
    have hxSU : x ∉ S ∪ U := by
      simp only [Finset.mem_union, not_or]
      exact ⟨h.1, hx⟩
    have hstep := hc (S ∪ U) x hxSU
    rw [Finset.union_insert, Finset.card_insert_of_notMem hx]
    omega

/-- For `S ⊆ R` a Lipschitz count changes by at most `|R| - |S|` from `S` to `R`. -/
theorem Lipschitz.of_subset {C : Type*} [DecidableEq C] {c : Finset C → ℕ} (hc : Lipschitz c)
    {S R : Finset C} (h : S ⊆ R) :
    c R + S.card ≤ c S + R.card ∧ c S + S.card ≤ c R + R.card := by
  have hd : Disjoint S (R \ S) := Finset.disjoint_sdiff
  have hu : S ∪ (R \ S) = R := Finset.union_sdiff_of_subset h
  have hcard : (R \ S).card + S.card = R.card := Finset.card_sdiff_add_card_eq_card h
  have := hc.union_disjoint S (R \ S) hd
  rw [hu] at this
  omega

/-- The summand of a state `S` has its exponents in `[n - 2|S| - 2 c(S), n - 2|S| + 2 c(S)]`. -/
theorem supportedIn_summand {C : Type*} [Fintype C] (c : Finset C → ℕ) (S : Finset C) :
    SupportedIn (T ((Fintype.card C : ℤ) - 2 * (S.card : ℤ)) * loopValue ^ c S)
      ((Fintype.card C : ℤ) - 2 * (S.card : ℤ) - 2 * (c S : ℤ))
      ((Fintype.card C : ℤ) - 2 * (S.card : ℤ) + 2 * (c S : ℤ)) := by
  have := (supportedIn_loopValue_pow (c S)).T_mul ((Fintype.card C : ℤ) - 2 * (S.card : ℤ))
  refine this.mono ?_ ?_ <;> linarith

/-- **Degree bounds for a state sum** (Lickorish, Lemma 5.4): if switching one crossing changes
the circle count by at most one, every exponent of the state sum lies between
`-n - 2 c(univ)` and `n + 2 c(∅)`. -/
theorem stateSum_supportedIn {C : Type*} [Fintype C] [DecidableEq C] {c : Finset C → ℕ}
    (hc : Lipschitz c) :
    SupportedIn (stateSum c) (-(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ))
      ((Fintype.card C : ℤ) + 2 * (c ∅ : ℤ)) := by
  refine supportedIn_sum _ _ fun S _ => (supportedIn_summand c S).mono ?_ ?_
  · have h := (hc.of_subset (Finset.subset_univ S)).2
    rw [Finset.card_univ] at h
    have h' : (c S : ℤ) + S.card ≤ c Finset.univ + Fintype.card C := by exact_mod_cast h
    linarith
  · have h := (hc.of_subset (Finset.empty_subset S)).1
    rw [Finset.card_empty] at h
    have h' : (c S : ℤ) ≤ c ∅ + S.card := by exact_mod_cast h
    linarith

/-- **Top coefficient of an `A`-adequate state sum** (Lickorish, Lemma 5.5): if moreover
switching any single crossing of the all-`A` state lowers the circle count, the coefficient of
`T ^ (n + 2 c(∅))` is `(-1) ^ c(∅)`. -/
theorem coeff_stateSum_top {C : Type*} [Fintype C] [DecidableEq C] {c : Finset C → ℕ}
    (hc : Lipschitz c) (hA : ∀ x : C, c {x} < c ∅) :
    (stateSum c).coeff ((Fintype.card C : ℤ) + 2 * (c ∅ : ℤ)) = (-1) ^ c ∅ := by
  rw [stateSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (∅ : Finset C)]
  · rw [coeff_T_mul, Finset.card_empty]
    have : (Fintype.card C : ℤ) + 2 * (c ∅ : ℤ) - ((Fintype.card C : ℤ) - 2 * ((0 : ℕ) : ℤ))
        = 2 * (c ∅ : ℤ) := by push_cast; ring
    rw [this, coeff_loopValue_pow_top]
  · intro S _ hS
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have h1 := (hc.of_subset (Finset.singleton_subset_iff.mpr hx)).1
    rw [Finset.card_singleton] at h1
    have h2 := hA x
    have h3 : (c S : ℤ) + 2 ≤ c ∅ + S.card := by exact_mod_cast (by omega : c S + 2 ≤ c ∅ + S.card)
    exact (supportedIn_summand c S).coeff_eq_zero_of_lt (by linarith)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Bottom coefficient of a `B`-adequate state sum**: if switching any single crossing of the
all-`B` state lowers the circle count, the coefficient of `T ^ (-n - 2 c(univ))` is
`(-1) ^ c(univ)`. -/
theorem coeff_stateSum_bot {C : Type*} [Fintype C] [DecidableEq C] {c : Finset C → ℕ}
    (hc : Lipschitz c)
    (hB : ∀ x : C, c (Finset.univ.erase x) < c Finset.univ) :
    (stateSum c).coeff (-(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ)) =
      (-1) ^ c Finset.univ := by
  rw [stateSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (Finset.univ : Finset C)]
  · rw [coeff_T_mul, Finset.card_univ]
    have : -(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ)
        - ((Fintype.card C : ℤ) - 2 * (Fintype.card C : ℤ)) = -(2 * (c Finset.univ : ℤ)) := by ring
    rw [this, coeff_loopValue_pow_bot]
  · intro S _ hS
    obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
      by_contra hall
      exact hS (Finset.eq_univ_iff_forall.mpr fun y => by_contra fun hy => hall ⟨y, hy⟩)
    have hsub : S ⊆ Finset.univ.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨fun hyx => hx (hyx ▸ hy), Finset.mem_univ y⟩
    have h1 := (hc.of_subset hsub).2
    have hcard : (Finset.univ.erase x).card + 1 = Fintype.card C := by
      rw [Finset.card_erase_add_one (Finset.mem_univ x), Finset.card_univ]
    have h2 := hB x
    have h3 : (c S : ℤ) + S.card + 2 ≤ c Finset.univ + Fintype.card C := by
      exact_mod_cast (by omega : c S + S.card + 2 ≤ c Finset.univ + Fintype.card C)
    exact (supportedIn_summand c S).coeff_eq_zero_of_gt (by linarith)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The least and greatest exponents of an adequate state sum: `-n - 2 c(univ)` and
`n + 2 c(∅)`. -/
theorem extremes_stateSum {C : Type*} [Fintype C] [DecidableEq C] {c : Finset C → ℕ}
    (hc : Lipschitz c) (hA : ∀ x : C, c {x} < c ∅)
    (hB : ∀ x : C, c (Finset.univ.erase x) < c Finset.univ) :
    Extremes (stateSum c) (-(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ))
      ((Fintype.card C : ℤ) + 2 * (c ∅ : ℤ)) := by
  refine ⟨?_, ?_, stateSum_supportedIn hc⟩
  · rw [coeff_stateSum_bot hc hB]
    exact pow_ne_zero _ (by norm_num)
  · rw [coeff_stateSum_top hc hA]
    exact pow_ne_zero _ (by norm_num)

end StateSum

/-! ### Comparison of crossing numbers -/

section Compare

variable {C C' : Type*} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- **The Kauffman–Murasugi–Thistlethwaite comparison.**  Let `c` and `c'` be circle counts on
`n` and `n'` crossings which change by at most one when one crossing is switched.  Suppose that
`c` is adequate on both sides and has `c(∅) + c(univ) = n + 2`, that `c'` satisfies the dual
state inequality `c'(∅) + c'(univ) ≤ n' + 2`, and that the two state sums differ by a factor
`± T ^ k`.  Then `n ≤ n'`. -/
theorem card_le_card_of_unit_mul {c : Finset C → ℕ} {c' : Finset C' → ℕ} (hc : Lipschitz c)
    (hc' : Lipschitz c') (hA : ∀ x : C, c {x} < c ∅)
    (hB : ∀ x : C, c (Finset.univ.erase x) < c Finset.univ)
    (hsum : c ∅ + c Finset.univ = Fintype.card C + 2)
    (hsum' : c' ∅ + c' Finset.univ ≤ Fintype.card C' + 2) (k : ℤ)
    (hrel : stateSum c' = T k * stateSum c ∨ stateSum c' = -(T k * stateSum c)) :
    Fintype.card C ≤ Fintype.card C' := by
  have hE := (extremes_stateSum hc hA hB).T_mul k
  have hE' : Extremes (stateSum c') (-(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ) + k)
      ((Fintype.card C : ℤ) + 2 * (c ∅ : ℤ) + k) := by
    rcases hrel with h | h
    · rw [h]; exact hE
    · rw [h]; exact hE.neg
  have hle := hE'.le_of_supportedIn (stateSum_supportedIn hc')
  have h1 : (c ∅ : ℤ) + c Finset.univ = Fintype.card C + 2 := by exact_mod_cast hsum
  have h2 : (c' ∅ : ℤ) + c' Finset.univ ≤ Fintype.card C' + 2 := by exact_mod_cast hsum'
  have : (Fintype.card C : ℤ) ≤ Fintype.card C' := by linarith [hle.1, hle.2]
  exact_mod_cast this

end Compare

end StateSum

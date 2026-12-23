/-
Recurrences of a function after the square of the variable is taken as the variable.
-/
import Canon.Lemmas.ColoredJones.RecurrenceIdeal
import Canon.Lemmas.QHolonomic.RecurrenceCriteria

/-!
# Recurrences in the squared variable

The coloured Jones function of a knot takes values in `K[t², t⁻²]`.  Read in the variable
`T = t²`, it has a nonzero recurrence ideal in the quantum torus of `T`, hence a recurrence
polynomial: an operator that kills it in the variable `t` with `M` acting by `t ^ (4 n)` splits
into the parts with even and with odd powers of `t`.

* `QHolonomic.HasGrowth.sq_unit`: linear growth passes to the square of the unit.
* `QHolonomic.exists_isRecurrencePolynomial_of_eval₂_sq`: the recurrence polynomial in `T = t²`.
-/

noncomputable section

open LaurentPolynomial Finset

namespace QHolonomic

/-- A function of bounded growth for a unit has bounded growth for its square. -/
theorem HasGrowth.sq_unit {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Kˣ}
    {F : (ι → ℤ) → K} (hF : HasGrowth v 1 F) : HasGrowth (v ^ (2 : ℤ)) 1 F := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨2 * C, fun m => ?_⟩
  have := finiteDimensional_shiftSpan v (2 * m) F
  have hle : shiftSpan (v ^ (2 : ℤ)) m F ≤ shiftSpan v (2 * m) F := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    refine Submodule.subset_span ⟨2 • a, b, ?_, ?_, funext fun x => ?_⟩
    · rw [mem_box] at ha ⊢
      intro i
      have := ha i
      simp only [Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.cast_ofNat, abs_two]
      push_cast
      omega
    · rw [mem_box] at hb ⊢
      intro i
      have := hb i
      push_cast
      omega
    · congr 1
      rw [qchar, qchar, ← zpow_mul, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_assoc]
  refine (Submodule.finrank_mono hle).trans ((hC (2 * m)).trans ?_)
  rw [pow_one, pow_one]
  nlinarith

variable {K : Type*} [Field K] (t : K[T;T⁻¹]ˣ)

/-- The substitution of `T ^ 2` for `T` in a monomial. -/
theorem eval₂_sq_C_mul_T (ht : (t : K[T;T⁻¹]) = T 1) (a : K) (k : ℤ) :
    eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) (C a * T k) = C a * T (2 * k) := by
  rw [eval₂_C_mul_T, ← laurent_val_zpow t ht, ← zpow_natCast, ← zpow_mul]
  norm_num

/-- The substitution puts a coefficient at twice its exponent. -/
theorem coeff_eval₂_sq (ht : (t : K[T;T⁻¹]) = T 1) (x : K[T;T⁻¹]) (k : ℤ) :
    (eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) x).coeff (2 * k) = x.coeff k ∧
      (eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) x).coeff (2 * k + 1) = 0 := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.add_apply, hp.1, hp.2, hq.1, hq.2]
    simp
  | C_mul_T j a =>
    rw [eval₂_sq_C_mul_T t ht, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.single_apply, if_neg (show ¬ 2 * j = 2 * k + 1 by omega)]
    simp

/-- The even and the odd part of a Laurent polynomial. -/
theorem exists_eval₂_sq_add (ht : (t : K[T;T⁻¹]) = T 1) (c : K[T;T⁻¹]) :
    ∃ x y, c = eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) x +
      T 1 * eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) y := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, y, rfl⟩ := hp
    obtain ⟨x', y', rfl⟩ := hq
    exact ⟨x + x', y + y', by rw [map_add, map_add]; ring⟩
  | C_mul_T j a =>
    rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
    · exact ⟨C a * T i, 0, by rw [eval₂_sq_C_mul_T t ht, map_zero, mul_zero, add_zero]⟩
    · refine ⟨0, C a * T i, ?_⟩
      rw [eval₂_sq_C_mul_T t ht, map_zero, zero_add, mul_left_comm, ← T_add, add_comm (1 : ℤ)]

/-- The even and the odd part are unique. -/
theorem eq_zero_of_eval₂_sq_add (ht : (t : K[T;T⁻¹]) = T 1) {x y : K[T;T⁻¹]}
    (h : eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) x +
      T 1 * eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) y = 0) : x = 0 ∧ y = 0 := by
  have hk : ∀ k, x.coeff k = 0 ∧ y.coeff k = 0 := by
    intro k
    have h0 := congrArg (fun p : K[T;T⁻¹] => p.coeff (2 * k)) h
    have h1 := congrArg (fun p : K[T;T⁻¹] => p.coeff (2 * k + 1)) h
    have hT : ∀ (p : K[T;T⁻¹]) (j : ℤ), (T 1 * p).coeff j = p.coeff (j - 1) := fun p j => by
      rw [T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := j - 1) (fun i _ => by omega), one_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hT, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h0 h1
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by ring, (coeff_eval₂_sq t ht y _).2, add_zero,
      (coeff_eval₂_sq t ht x _).1] at h0
    rw [add_sub_cancel_right, (coeff_eval₂_sq t ht y _).1, (coeff_eval₂_sq t ht x _).2,
      zero_add] at h1
    exact ⟨h0, h1⟩
  exact ⟨by ext k; exact (hk k).1, by ext k; exact (hk k).2⟩

/-- **A recurrence polynomial in `T = t²`.**  A function with values in `K[T, T⁻¹]` that becomes
at `T = t²` the coloured Jones function of a braid word has a recurrence polynomial. -/
theorem exists_isRecurrencePolynomial_of_eval₂_sq (ht : (t : K[T;T⁻¹]) = T 1) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (f : ℤ → K[T;T⁻¹])
    (hf : (fun n => eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) (f n)) =
      ColoredJones.wordFunction K m w) :
    ∃ α : Polynomial (Polynomial K[T;T⁻¹]), IsRecurrencePolynomial t f α := by
  rw [exists_isRecurrencePolynomial_laurent_iff_ne_bot]
  set φ := eval₂ (C : K →+* K[T;T⁻¹]) (t ^ 2) with hφ
  set v := Units.map (algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])).toMonoidHom t⁻¹ with hv
  have hne : recurrenceIdeal (t ^ 2) (ColoredJones.wordFunction K m w) ≠ ⊥ :=
    recurrenceIdeal_ne_bot_of_hasGrowth (t ^ 2) (v := v ^ (2 : ℤ)) (e := -1) (Or.inr rfl)
      (by simp [hv]) (ColoredJones.hasGrowth_wordFunction t ht m w).sq_unit
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set b := Skein.QuantumTorus.basis (t ^ 2) Skein.detForm with hb
  set s := (b.repr P).support with hs
  choose x y hxy using fun p => exists_eval₂_sq_add t ht (b.repr P p)
  have hz : ∀ k : ℤ, φ ((t ^ k : (K[T;T⁻¹])ˣ) : K[T;T⁻¹]) =
      (((t ^ 2) ^ k : (K[T;T⁻¹])ˣ) : K[T;T⁻¹]) := fun k => by
    rw [laurent_val_zpow t ht, hφ, eval₂_T]
  have hkill : ∀ n, (∑ p ∈ s, x p * ((t ^ (2 * p.2 * n + p.1 * p.2) : (K[T;T⁻¹])ˣ) : K[T;T⁻¹]) *
        f (n + p.1)) = 0 ∧
      (∑ p ∈ s, y p * ((t ^ (2 * p.2 * n + p.1 * p.2) : (K[T;T⁻¹])ˣ) : K[T;T⁻¹]) *
        f (n + p.1)) = 0 := by
    intro n
    refine eq_zero_of_eval₂_sq_add t ht ?_
    have h := congrFun ((mem_recurrenceIdeal _ _ _).1 hP) n
    rw [← b.linearCombination_repr P, Finsupp.linearCombination_apply, Finsupp.sum] at h
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hb, Skein.QuantumTorus.basis_apply, torusAction_e,
      Pi.zero_apply] at h
    rw [← hφ, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
    rw [map_mul, map_mul, map_mul, map_mul, hz, hxy, ← congrFun hf]
    ring
  intro hbot
  have hzero : ∀ z : ℤ × ℤ → K[T;T⁻¹],
      (∀ n, (∑ p ∈ s, z p * ((t ^ (2 * p.2 * n + p.1 * p.2) : (K[T;T⁻¹])ˣ) : K[T;T⁻¹]) *
        f (n + p.1)) = 0) → ∀ p ∈ s, z p = 0 := by
    intro z hzk p hp
    have hmem : (∑ q ∈ s, z q • Skein.QuantumTorus.e t Skein.detForm q) ∈
        recurrenceIdeal t f := by
      rw [mem_recurrenceIdeal]
      funext n
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, torusAction_e, Pi.zero_apply, ← mul_assoc]
      exact hzk n
    rw [hbot, Ideal.mem_bot] at hmem
    have h := congrArg (fun Q => (Skein.QuantumTorus.basis t Skein.detForm).repr Q p) hmem
    simpa [← Skein.QuantumTorus.basis_apply, Finsupp.single_apply, hp] using h
  refine hP0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun p => ?_))
  by_contra hp
  have hp' : p ∈ s := Finsupp.mem_support_iff.2 hp
  rw [hxy, hzero x (fun n => (hkill n).1) p hp', hzero y (fun n => (hkill n).2) p hp', ← hφ,
    map_zero, mul_zero, add_zero] at hp
  exact hp rfl

end QHolonomic

end

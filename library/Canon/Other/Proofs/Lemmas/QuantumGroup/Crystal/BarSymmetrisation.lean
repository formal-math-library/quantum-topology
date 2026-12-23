import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Expansion

/-!
# Symmetrisation of Laurent polynomials under `q ↦ q⁻¹`

Every element of `ℤ[q, q⁻¹]` is congruent modulo `qℤ[q]` to exactly one element fixed by
`q ↦ q⁻¹`.

## Main statements

* `Canon.CrystalLattice.exists_barQ_fixed_sub_isSmall`
* `Canon.CrystalLattice.eq_zero_of_barQ_eq`
* `Canon.CrystalLattice.exists_eq_algebraMap_of_mem_regularAtZero`
-/

noncomputable section

open scoped LaurentSeries

namespace Canon.CrystalLattice

open LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Every Laurent polynomial differs from an invariant one by a polynomial in `T` without
constant term. -/
lemma exists_invert_eq_coeff_sub (p : R[T;T⁻¹]) :
    ∃ c : R[T;T⁻¹], invert c = c ∧ ∀ n ≤ 0, (p - c).coeff n = 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨c, hc, hc'⟩ := ha
    obtain ⟨c', hd, hd'⟩ := hb
    exact ⟨c + c', by rw [map_add, hc, hd], fun n hn => by
      rw [show a + b - (c + c') = a - c + (b - c') by abel, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hc' n hn, hd' n hn, add_zero]⟩
  | C_mul_T n a =>
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · refine ⟨C a * T n + C a * T (-n), ?_, fun m hm => ?_⟩
      · rw [map_add, map_mul, map_mul, invert_C, invert_T, invert_T, neg_neg, add_comm]
      · rw [show C a * T n - (C a * T n + C a * T (-n)) = -(C a * T (-n)) by ring,
          ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega), neg_zero]
    · exact ⟨C a * T 0, by simp, fun m _ => by simp⟩
    · refine ⟨0, map_zero _, fun m hm => ?_⟩
      rw [sub_zero, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (by omega)]

/-- An invariant Laurent polynomial with only positive powers is zero. -/
lemma eq_zero_of_invert_eq {p : R[T;T⁻¹]} (h : invert p = p)
    (h' : ∀ n ≤ 0, p.coeff n = 0) : p = 0 := by
  ext n
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rcases le_total n 0 with hn | hn
  · exact h' n hn
  · rw [← h, invert_apply]
    exact h' _ (by omega)

/-- The evaluation of Laurent polynomials at `q`, for coefficients mapped to `ℚ`. -/
def laurentEval (φ : R →+* ℚ) : R[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ ((algebraMap ℚ (RatFunc ℚ)).comp φ) qVar

lemma laurentEval_C_mul_T (φ : R →+* ℚ) (a : R) (n : ℤ) :
    laurentEval φ (C a * T n) =
      algebraMap ℚ (RatFunc ℚ) (φ a) * ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
  LaurentPolynomial.eval₂_C_mul_T _ _ _ _

/-- The expansion of a Laurent polynomial is itself. -/
lemma coeff_laurentEval (φ : R →+* ℚ) (p : R[T;T⁻¹]) (n : ℤ) :
    (laurentEval φ p : ℚ⸨X⸩).coeff n = φ (p.coeff n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | C_mul_T m a =>
    rw [laurentEval_C_mul_T, map_mul, coe_qVar_zpow, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single,
      eq_ratCast (algebraMap ℚ (RatFunc ℚ)), map_ratCast,
      ← map_ratCast (HahnSeries.C (Γ := ℤ) (R := ℚ)), Rat.cast_id, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one,
      HahnSeries.coeff_single, Finsupp.single_apply]
    rcases eq_or_ne n m with rfl | hnm
    · simp
    · rw [if_neg hnm, if_neg hnm.symm, map_zero]

lemma barQ_laurentEval (φ : R →+* ℚ) (p : R[T;T⁻¹]) :
    barQ (laurentEval φ p) = laurentEval φ (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | C_mul_T m a =>
    rw [map_mul (invert (R := R)), invert_C, invert_T, laurentEval_C_mul_T, laurentEval_C_mul_T,
      map_mul, barQ_qVar_zpow]
    congr 1
    exact RingHom.congr_fun
      (RingHom.ext_rat (barQ.toRingHom.comp (algebraMap ℚ (RatFunc ℚ))) _) (φ a)

lemma isSmall_laurentEval_iff {φ : R →+* ℚ} (hφ : Function.Injective φ) (p : R[T;T⁻¹]) :
    IsSmall (laurentEval φ p) ↔ ∀ n ≤ 0, p.coeff n = 0 := by
  rw [isSmall_iff_coeff]
  exact forall₂_congr fun n _ => by rw [coeff_laurentEval, map_eq_zero_iff φ hφ]

lemma integralLaurentHom_eq : integralLaurentHom = laurentEval (Int.castRingHom ℚ) := by
  rw [integralLaurentHom, laurentEval,
    RingHom.ext_int ((algebraMap ℚ (RatFunc ℚ)).comp (Int.castRingHom ℚ))
      (Int.castRingHom (RatFunc ℚ))]

lemma exists_laurentEval_eq {x : RatFunc ℚ} (hx : x ∈ rationalLaurent) :
    ∃ p, laurentEval (RingHom.id ℚ) p = x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨C 1 * T 1, by rw [laurentEval_C_mul_T]; simp⟩
    · exact ⟨C 1 * T (-1), by rw [laurentEval_C_mul_T]; simp⟩
  | algebraMap c => exact ⟨C c * T 0, by rw [laurentEval_C_mul_T]; simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := hb
    exact ⟨p + r, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := hb
    exact ⟨p * r, map_mul _ _ _⟩

lemma laurentEval_mem_rationalLaurent (φ : R →+* ℚ) (p : R[T;T⁻¹]) :
    laurentEval φ p ∈ rationalLaurent := by
  induction p using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | C_mul_T m a =>
    rw [laurentEval_C_mul_T]
    refine mul_mem (Subalgebra.algebraMap_mem _ _) ?_
    rw [Units.val_zpow_eq_zpow_val, coe_qVar]
    have hX : (RatFunc.X : RatFunc ℚ) ∈ rationalLaurent := Algebra.subset_adjoin (Or.inl rfl)
    have hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ rationalLaurent := Algebra.subset_adjoin (Or.inr rfl)
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem hX n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact pow_mem hX' _

lemma mem_rationalLaurent_of_mem_integralLaurent {x : RatFunc ℚ} (hx : x ∈ integralLaurent) :
    x ∈ rationalLaurent := by
  obtain ⟨p, rfl⟩ := hx
  rw [integralLaurentHom_eq]
  exact laurentEval_mem_rationalLaurent _ p

/-- Every element of `ℤ[q, q⁻¹]` is congruent modulo `q` to a bar-invariant one. -/
theorem exists_barQ_fixed_sub_isSmall {x : RatFunc ℚ} (hx : x ∈ integralLaurent) :
    ∃ c ∈ integralLaurent, barQ c = c ∧ IsSmall (x - c) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨c, hc, hc'⟩ := exists_invert_eq_coeff_sub p
  refine ⟨_, ⟨c, rfl⟩, ?_, ?_⟩
  · rw [integralLaurentHom_eq, barQ_laurentEval, hc]
  · rw [← map_sub, integralLaurentHom_eq,
      isSmall_laurentEval_iff (Int.castRingHom ℚ).injective_int]
    exact hc'

/-- A bar-invariant Laurent polynomial that vanishes modulo `q` is zero. -/
theorem eq_zero_of_barQ_eq {x : RatFunc ℚ} (hx : x ∈ rationalLaurent) (hbar : barQ x = x)
    (hs : IsSmall x) : x = 0 := by
  obtain ⟨p, rfl⟩ := exists_laurentEval_eq hx
  have hinj : ∀ n, (invert p).coeff n = p.coeff n := fun n => by
    have h1 := coeff_laurentEval (RingHom.id ℚ) (invert p) n
    rwa [← barQ_laurentEval, hbar, coeff_laurentEval, RingHom.id_apply, RingHom.id_apply,
      eq_comm] at h1
  rw [eq_zero_of_invert_eq (AddMonoidAlgebra.ext (Finsupp.ext hinj))
    ((isSmall_laurentEval_iff Function.injective_id p).1 hs), map_zero]

/-- A Laurent polynomial over `ℚ` that is regular at `0` together with its conjugate is
constant. -/
theorem exists_eq_algebraMap_of_mem_regularAtZero {x : RatFunc ℚ} (hx : x ∈ rationalLaurent)
    (h : x ∈ regularAtZero) (h' : barQ x ∈ regularAtZero) :
    ∃ r : ℚ, x = algebraMap ℚ (RatFunc ℚ) r := by
  obtain ⟨p, rfl⟩ := exists_laurentEval_eq hx
  rw [barQ_laurentEval] at h'
  rw [mem_regularAtZero_iff_coeff] at h h'
  refine ⟨p.coeff 0, ?_⟩
  have hp : p = C (p.coeff 0) * T 0 := by
    ext n
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [if_neg (by omega)]
      simpa [coeff_laurentEval] using h n hn
    · rw [if_pos rfl]
    · rw [if_neg (by omega)]
      simpa [coeff_laurentEval, invert_apply] using h' (-n) (by omega)
  conv_lhs => rw [hp, laurentEval_C_mul_T]
  simp

end Canon.CrystalLattice

end

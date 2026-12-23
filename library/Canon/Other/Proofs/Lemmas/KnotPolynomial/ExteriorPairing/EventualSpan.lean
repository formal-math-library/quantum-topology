import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.Descent

/-!
# Recurrences from spanning over the functions of the meridian eigenvalue

If, at all but finitely many colours, a nonzero Laurent polynomial in `M = A ^ (2 n)` carries the
pairing of every threaded curve into the span of `d` sequences over such polynomials, then some
nonzero operator of degree at most `d` in `L` annihilates the paired sequence. This is the form
in which spanning of a localised skein module reaches the coloured Jones function.

## Main results

* `Canon.KnotPolynomial.exists_annihilator_of_eventual_span`
-/

noncomputable section

open Filter LaurentPolynomial Canon.Skein Canon.Skein.Torus Canon.QuantumTorus

namespace Canon.KnotPolynomial

variable {R : Type*} [CommRing R] {A : Rˣ}
  {Φ : SkeinAlgebra Torus.orientation R A →ₗ[R] ℤ → R}

/-- The parallels `(k, 0)` and `(k, 1)` isolate the shift by `k`. -/
lemma parallels_isolate_shift (hΦ : IsPeripheralPairing Φ)
    (hA : IsSMulRegular R ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) (k n : ℤ) :
    Φ (threaded A k 0) n + ((A ^ (2 * n) : Rˣ) : R) * ((A ^ (-k) : Rˣ) : R) *
        Φ (threaded A k 1) n =
      (((-1 : Rˣ) ^ k : Rˣ) : R) * (1 - ((A ^ (4 * n) : Rˣ) : R)) * Φ 1 (n + k) := by
  rw [← mul_one (threaded A k 0), ← mul_one (threaded A k 1), hΦ.apply_threaded_mul hA (k, 0),
    hΦ.apply_threaded_mul hA (k, 1), Vacuum.symm_apply, Vacuum.symm_apply]
  simp only [turned, Vacuum.factor, Prod.fst_neg, Prod.snd_neg]
  have hneg : ∀ m : ℤ, (-1 : Rˣ) ^ (-m) = (-1) ^ m := fun m => by
    rw [← inv_zpow', inv_neg, inv_one]
  have e₀ : ∀ m : ℤ, ((A ^ m : Rˣ) : R) * ((A ^ (-m) : Rˣ) : R) = 1 := fun m => by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [show A ^ (4 * n) = A ^ (2 * n) * A ^ (2 * n) by rw [← zpow_add]; ring_nf]
  simp only [zero_mul, mul_zero, neg_zero, zero_add, one_mul, neg_mul,
    mul_neg, mul_one, neg_neg, sub_eq_add_neg, zpow_ofNat, pow_one, pow_zero, zpow_add,
    hneg, Units.val_mul, Units.val_neg]
  have hw : ((A ^ (-k) : Rˣ) : R) * ((A ^ k : Rˣ) : R) = 1 := by rw [mul_comm, e₀]
  have huv := e₀ (2 * n)
  linear_combination
    -(((-1 : Rˣ) ^ k : Rˣ) : R) * ((A ^ (2 * n) : Rˣ) : R) *
      (((A ^ (-(2 * n)) : Rˣ) : R) * Φ 1 (n + -k) + ((A ^ (2 * n) : Rˣ) : R) * Φ 1 (n + k)) * hw -
    (((-1 : Rˣ) ^ k : Rˣ) : R) * Φ 1 (n + -k) * huv

variable [IsDomain R]

/-- If at all but finitely many colours each threaded curve is carried by a nonzero polynomial in
`M` into the span of `d` sequences over such polynomials, some nonzero operator in the
`L`-degrees `0, …, d` annihilates the sequence of the empty link. -/
theorem exists_annihilator_of_eventual_span (hΦ : IsPeripheralPairing Φ)
    (hA : (A : R) ^ 2 - (↑A⁻¹ : R) ^ 2 ≠ 0) {d : ℕ} (v : Fin d → ℤ → R)
    (hv : ∀ y, ∃ (c : R[T;T⁻¹]) (b : Fin d → R[T;T⁻¹]), c ≠ 0 ∧
      ∀ᶠ n in cofinite, eval₂ (RingHom.id R) ((A ^ 2) ^ n) c * Φ y n =
        ∑ i, eval₂ (RingHom.id R) ((A ^ 2) ^ n) (b i) * v i n) :
    ∃ P : Canon.QuantumTorus R (A ^ 2),
      P ≠ 0 ∧ InWindow (A ^ 2) (d + 1) P ∧ act (A ^ 2) P (Φ 1) = 0 := by
  classical
  choose c b hc hev using hv
  let e : Fin (d + 1) → SkeinAlgebra Torus.orientation R A := fun k => threaded A (k : ℕ) 0
  let f : Fin (d + 1) → SkeinAlgebra Torus.orientation R A := fun k => threaded A (k : ℕ) 1
  let w : Fin (d + 1) → Fin d → R[T;T⁻¹] := fun k i => c (f k) * b (e k) i +
    T 1 * LaurentPolynomial.C ((A ^ (-(k : ℕ) : ℤ) : Rˣ) : R) * (c (e k) * b (f k) i)
  have hdep : ¬ LinearIndependent R[T;T⁻¹] w := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨r, hr, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  let coef : Fin (d + 1) → R[T;T⁻¹] := fun k => r k * (c (e k) * c (f k)) *
    (LaurentPolynomial.C (((-1 : Rˣ) ^ ((k : ℕ) : ℤ) : Rˣ) : R) * (1 - T 2))
  let P₀ : Canon.QuantumTorus R (A ^ 2) :=
    ∑ k : Fin (d + 1), term (A ^ 2) (coef k) (k : ℕ)
  have hfin : ∀ᶠ n in cofinite, act (A ^ 2) P₀ (Φ 1) n = 0 := by
    filter_upwards [eventually_all.2 fun k => hev (e k), eventually_all.2 fun k => hev (f k)]
      with n he hf
    set M := eval₂ (RingHom.id R) ((A ^ 2) ^ n) with hM
    have hT : ∀ j : ℤ, M (T j) = ((A ^ (2 * n * j) : Rˣ) : R) := fun j => by
      rw [hM, eval₂_T, ← zpow_natCast A 2, ← zpow_mul, ← zpow_mul, mul_assoc 2 n j]
      norm_num
    have hC : ∀ x : R, M (LaurentPolynomial.C x) = x := fun x => by simp [hM]
    have h0 : ∀ i, ∑ k, M (r k) * M (w k i) = 0 := fun i => by
      have h := congrArg (fun x => M (x i)) hr
      simpa [Finset.sum_apply] using h
    simp only [P₀, map_sum, LinearMap.sum_apply, Finset.sum_apply, act_term, smul_eq_mul]
    calc ∑ k : Fin (d + 1), M (coef k) * Φ 1 (n + (k : ℕ))
        = ∑ k : Fin (d + 1), ∑ i, M (r k) * M (w k i) * v i n := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h := parallels_isolate_shift hΦ (fun _ _ h => mul_left_cancel₀ hA h) (k : ℕ) n
          simp only [coef, w, map_mul, map_sub, map_add, map_one, hT, hC, mul_one]
          calc _ = M (r k) * (M (c (f k)) * (M (c (e k)) * Φ (e k) n) +
                ((A ^ (2 * n) : Rˣ) : R) * ((A ^ (-(k : ℕ) : ℤ) : Rˣ) : R) *
                  (M (c (e k)) * (M (c (f k)) * Φ (f k) n))) := by
                rw [show 2 * n * 2 = 4 * n by ring]
                linear_combination -(M (r k) * M (c (e k)) * M (c (f k))) * h
            _ = _ := by
                rw [he k, hf k]
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (∑ k : Fin (d + 1), M (r k) * M (w k i)) * v i n := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = 0 := by simp [h0]
  rw [eventually_cofinite] at hfin
  let g : R[T;T⁻¹] := ∏ n ∈ hfin.toFinset, (T 1 - LaurentPolynomial.C (((A ^ 2) ^ n : Rˣ) : R))
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => sub_ne_zero.2 fun h => by
    have := congrArg (fun p : R[T;T⁻¹] => p.coeff 1) h
    simp only [T, LaurentPolynomial.C_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at this
    norm_num at this
  let P : Canon.QuantumTorus R (A ^ 2) :=
    ∑ k : Fin (d + 1), term (A ^ 2) (g * coef k) (k : ℕ)
  have hcoeff : ∀ x : QShift (A ^ 2) ℤ, P.coeff x =
      ∑ k : Fin (d + 1), if QShift.of (A ^ 2) ((k : ℕ) : ℤ) = x then g * coef k else 0 := fun x =>
          by
    simp only [P, term, ← SkewMonoidAlgebra.coeffAddEquiv_apply, map_sum,
      Finsupp.finsetSum_apply]
    simp [SkewMonoidAlgebra.coeffAddEquiv_apply, Finsupp.single_apply]
  refine ⟨P, fun hP => ?_, fun x hx => ?_, funext fun n => ?_⟩
  · have h := hcoeff (QShift.of (A ^ 2) ((k₀ : ℕ) : ℤ))
    rw [hP, Finset.sum_eq_single k₀ (fun j _ hj => if_neg fun e => hj (Fin.ext (by
      simpa using congrArg QShift.exp e))) (by simp), if_pos rfl] at h
    have hsign : LaurentPolynomial.C (((-1 : Rˣ) ^ ((k₀ : ℕ) : ℤ) : Rˣ) : R) *
        (1 - T 2) ≠ (0 : R[T;T⁻¹]) := fun h0 => by
      rw [IsUnit.mul_right_eq_zero ((Units.isUnit _).map _), sub_eq_zero] at h0
      have := congrArg (fun p : R[T;T⁻¹] => p.coeff 0) (T_zero.trans h0)
      simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at this
      norm_num at this
    exact mul_ne_zero hg (mul_ne_zero (mul_ne_zero hk₀ (mul_ne_zero (hc _) (hc _))) hsign)
      (by simpa [coef] using h.symm)
  · rw [hcoeff] at hx
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [ite_ne_right_iff] at hk
    rw [← hk.1, QShift.exp_of]
    have := k.2
    omega
  · simp only [P, map_sum, LinearMap.sum_apply, Finset.sum_apply, act_term, smul_eq_mul,
      Pi.zero_apply, map_mul, mul_assoc, ← Finset.mul_sum]
    by_cases hn : n ∈ hfin.toFinset
    · rw [show eval₂ (RingHom.id R) ((A ^ 2) ^ n) g = 0 from ?_, zero_mul]
      rw [map_prod]
      refine Finset.prod_eq_zero hn ?_
      simp [eval₂_T]
    · have h : act (A ^ 2) P₀ (Φ 1) n = 0 := by simpa using hn
      simp only [P₀, map_sum, LinearMap.sum_apply, Finset.sum_apply, act_term, smul_eq_mul] at h
      rw [h, mul_zero]

end Canon.KnotPolynomial

end

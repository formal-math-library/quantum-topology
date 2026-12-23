import Canon.Lemmas.MainEquivalence.Nilpotency.CommutingNilpotent

/-!
# Spectral polynomials of a matrix

Let `M` be the sum of a diagonal matrix with entries `a i` in a small field and of a nilpotent
matrix that commutes with it.  If the integers `m i` only depend on `a i`, the vectors whose
coordinates with `m i < b` vanish are the kernel of a polynomial in `M` over the small field.

## Main results

* `Matrix.exists_aeval_mulVec_eq_zero_iff`: the polynomial.
* `Matrix.isRoot_charpoly_add`: the `a i` are eigenvalues of `M`.
-/

open Polynomial

namespace Matrix

variable {k K n : Type*} [Field k] [Field K] [Algebra k K] [Fintype n] [DecidableEq n] {a : n → k}
  {N : Matrix n n K}

/-- A nilpotent matrix and a commuting diagonal one: generalised eigenvectors. -/
theorem aeval_pow_mulVec_single {r : ℕ} (hr : N ^ r = 0)
    (ha : Commute (diagonal fun i => algebraMap k K (a i)) N) (i : n) :
    aeval (diagonal (fun i => algebraMap k K (a i)) + N) ((X - C (a i)) ^ r) *ᵥ
      Pi.single i (1 : K) = 0 := by
  let A := diagonal (fun i => algebraMap k K (a i)) - algebraMap k (Matrix n n K) (a i)
  have hA : aeval (diagonal (fun i => algebraMap k K (a i)) + N) (X - C (a i)) = A + N := by
    simp only [map_sub, aeval_X, aeval_C, A]
    abel
  have hAN : Commute A N := ha.sub_left (Algebra.commutes _ _)
  have hAi : A *ᵥ Pi.single i (1 : K) = 0 := by
    ext j
    by_cases h : j = i
    · subst h; simp [A, algebraMap_matrix_apply]
    · simp [A, algebraMap_matrix_apply, h]
  have h (s : ℕ) : (A + N) ^ s *ᵥ Pi.single i (1 : K) = N ^ s *ᵥ Pi.single i (1 : K) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, add_mulVec, mulVec_mulVec, (hAN.pow_right s).eq,
        ← mulVec_mulVec, hAi, mulVec_zero, zero_add, mulVec_mulVec, ← pow_succ']
  rw [map_pow, hA, h, hr, zero_mulVec]

/-- Polynomials in a block diagonal matrix are block diagonal. -/
theorem aeval_apply_eq_zero {α : Type*} {m : n → α} {M : Matrix n n K}
    (hM : ∀ i j, m i ≠ m j → M i j = 0) (p : k[X]) {i j : n} (h : m i ≠ m j) :
    aeval M p i j = 0 := by
  induction p using Polynomial.induction_on generalizing i j with
  | C c =>
    rw [aeval_C, algebraMap_matrix_apply, if_neg (fun h' => h (congrArg m h'))]
  | add p q hp hq => rw [map_add, add_apply, hp h, hq h, add_zero]
  | monomial s c hs =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : m i = m l
    · rw [hM l j fun h' => h (hl.trans h'), mul_zero]
    · rw [hs hl, zero_mul]

/-- **Sums of generalised eigenspaces are kernels of polynomials.** -/
theorem exists_aeval_mulVec_eq_zero_iff (hN : IsNilpotent N)
    (ha : Commute (diagonal fun i => algebraMap k K (a i)) N) {m : n → ℤ}
    (hm : ∀ i j, a i = a j → m i = m j) (b : ℤ) :
    ∃ q : k[X], ∀ w : n → K,
      aeval (diagonal (fun i => algebraMap k K (a i)) + N) q *ᵥ w = 0 ↔ ∀ i, m i < b → w i = 0 := by
  obtain ⟨r, hr⟩ := hN
  set M := diagonal (fun i => algebraMap k K (a i)) + N
  let q (s : Finset n) : k[X] := ∏ i ∈ s, (X - C (a i)) ^ r
  have hq {s : Finset n} {i : n} (hi : i ∈ s) : aeval M (q s) *ᵥ Pi.single i (1 : K) = 0 := by
    obtain ⟨p, hp⟩ := Finset.dvd_prod_of_mem (fun i => (X - C (a i)) ^ r) hi
    rw [show q s = p * (X - C (a i)) ^ r from hp.trans (mul_comm _ _), map_mul, ← mulVec_mulVec,
      aeval_pow_mulVec_single hr ha, mulVec_zero]
  obtain ⟨u, v, huv⟩ : IsCoprime (q {i | b ≤ m i}) (q {i | m i < b}) :=
    IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj => IsCoprime.pow <|
      isCoprime_X_sub_C_of_isUnit_sub <| IsUnit.mk0 _ <| sub_ne_zero.2 fun h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have := hm i j h
        omega
  have hM : ∀ i j, m i ≠ m j → M i j = 0 := fun i j hij => by
    have h1 : i ≠ j := fun h => hij (congrArg m h)
    have h2 := commute_diagonal_iff.1 ha i j fun h =>
      hij (hm i j ((algebraMap k K).injective h))
    simp [M, h1, h2]
  refine ⟨q {i | b ≤ m i}, fun w => ⟨fun hw j hj => ?_, fun hw => ?_⟩⟩
  · have h1 := congrFun (congrArg (fun p => aeval M p *ᵥ w) huv) j
    have h2 : (aeval M (v * q {i | m i < b}) *ᵥ w) j = 0 := by
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _
      rcases lt_or_ge (m i) b with hi | hi
      · have h := congrFun (congrArg (aeval M v *ᵥ ·)
          (hq (s := {i | m i < b}) (i := i) (by simpa))) j
        rwa [mulVec_mulVec, ← map_mul, mulVec_single_one, mulVec_zero] at h
      · exact aeval_apply_eq_zero hM _ (hj.trans_le hi).ne
    simp only [map_add, map_one, one_mulVec, add_mulVec, Pi.add_apply] at h1
    rw [h2, add_zero, map_mul, ← mulVec_mulVec, hw, mulVec_zero] at h1
    exact h1.symm
  · rw [← Finset.univ_sum_single w, mulVec_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge (m i) b with hi | hi
    · rw [hw i hi, Pi.single_zero, mulVec_zero]
    · rw [show Pi.single i (w i) = w i • Pi.single i (1 : K) by simp [← Pi.single_smul],
        mulVec_smul, hq (by simpa), smul_zero]

/-- The entries of a diagonal matrix are eigenvalues of its sum with a commuting nilpotent one. -/
theorem isRoot_charpoly_add {d : n → K} (hN : IsNilpotent N) (hd : Commute (diagonal d) N)
    (i : n) : (diagonal d + N).charpoly.IsRoot (d i) := by
  rw [IsRoot, eval_charpoly]
  by_contra h
  have h1 := hN.isUnit_add_left_of_commute ((isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ h))
    (((scalar_commute _ (fun _ => Commute.all _ _) N).sub_left
      (hd.add_left (Commute.refl N))).symm)
  have h2 : scalar n (d i) - (diagonal d + N) + N = diagonal fun j => d i - d j := by
    rw [scalar_apply, sub_add_eq_sub_sub, sub_add_cancel, diagonal_sub]
  rw [h2, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at h1
  exact h1 i (Finset.mem_univ i) (sub_self _)

end Matrix

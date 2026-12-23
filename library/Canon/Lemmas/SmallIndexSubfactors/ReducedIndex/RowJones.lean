import Canon.Lemmas.LambdaLattice.MultiStep
import Canon.Lemmas.Subfactor.Gap.ChainTwo
import Canon.Lemmas.Subfactor.Gap.Dual

/-!
# Multi-step Jones projections in every row of a λ-lattice

The `k`-step Jones projection of the row `m` of a λ-lattice lies in `A m (m + 2 k)`; it is the
word of `LambdaLattice.multiJones` with all indices raised by `m`. It implements the expectation
of `A 0 (m + k)` onto `A 0 m` and has the Markov property, and in a standard lattice it gives
every projection of `A m (m + k)` a conjugate projection in `A (m + k) (m + 2 k)`.

## Main results

* `SmallIndexSubfactors.rowJones_mul_mul_rowJones`: the implementation of the expectation.
* `SmallIndexSubfactors.tr_mul_rowJones`: the Markov property.
* `SmallIndexSubfactors.exists_conj_rowJones`: the conjugate of a projection.
-/

namespace SmallIndexSubfactors

open LambdaLattice

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : LambdaLattice 𝔄)

/-- The `k`-step Jones projection of the row `m`: the word of the `k`-step Jones projection of
the row `0` with all indices raised by `m`. -/
noncomputable def rowJones (m : ℕ) : ℕ → 𝔄
  | 0 => 1
  | k + 1 => ((L.modulus : ℂ) ^ 2) ^ k •
      (L.asc (m + k) (k + 1) * rowJones m k * star (L.asc (m + k) (k + 1)))

/-- The recursion for the multi-step Jones projections of a row. -/
theorem rowJones_succ (m k : ℕ) : rowJones L m (k + 1) = ((L.modulus : ℂ) ^ 2) ^ k •
    (L.asc (m + k) (k + 1) * rowJones L m k * star (L.asc (m + k) (k + 1))) :=
  rfl

/-- In the row `0` the multi-step Jones projections are those of the lattice. -/
theorem rowJones_zero_eq (k : ℕ) : rowJones L 0 k = L.multiJones k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rowJones_succ, ih, Nat.zero_add, multiJones_succ]

/-- The `k`-step Jones projection of the row `m` lies in `A m (m + 2 k)`. -/
theorem rowJones_mem (m k : ℕ) : rowJones L m k ∈ L.alg m (m + 2 * k) := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    have hu : L.asc (m + k) (k + 1) ∈ L.alg m (m + 2 * (k + 1)) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) (L.asc_mem (m + k) (k + 1))
    rw [rowJones_succ]
    exact (L.alg m _).smul_mem (mul_mem (mul_mem hu
      (L.alg_mono _ _ _ _ le_rfl (by omega) ih)) (star_mem hu)) _

/-- The multi-step Jones projections of a row are self-adjoint. -/
theorem star_rowJones (m k : ℕ) : star (rowJones L m k) = rowJones L m k := by
  induction k with
  | zero => exact star_one _
  | succ k ih =>
    rw [rowJones_succ, star_smul, star_mul, star_mul, star_star, ih, mul_assoc]
    congr 1
    simp

/-- An element of `A i j` commutes with the ascending words that start after `j`. -/
theorem asc_commute_of_mem {i j n : ℕ} (hjn : j ≤ n) (r : ℕ) {x : 𝔄} (hx : x ∈ L.alg i j) :
    Commute (L.asc n r) x := by
  induction r with
  | zero => rw [asc_zero]; exact Commute.one_left x
  | succ r ih =>
    rw [asc_succ]
    exact ih.mul_left (L.e_mul_comm_of_mem (by omega) hx)

/-- The word `u = e (n + 1) ⋯ e (n + k + 1)` carries `x` in `A 0 (n + 1)` to
`λ ^ k • cond 0 n x * e (n + k + 1)`. -/
theorem star_asc_mul_mul_asc_of_mem (n k : ℕ) {x : 𝔄} (hx : x ∈ L.alg 0 (n + 1)) :
    star (L.asc n (k + 1)) * x * L.asc n (k + 1) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • (L.cond 0 n x * L.e (n + k + 1)) := by
  have he := L.e_isStarProjection (n + 1) (by omega)
  have h2 : L.e (n + 1) * x * L.e (n + 1) = L.cond 0 n x * L.e (n + 1) :=
    L.e_mul_mul_e 0 (n + 1) (by omega) x hx
  have hc : Commute (L.asc (n + 1) k) (star (L.cond 0 n x)) :=
    asc_commute_of_mem L (Nat.le_succ n) k (star_mem (L.cond_mem 0 n x))
  have h3 : star (L.asc (n + 1) k) * L.cond 0 n x = L.cond 0 n x * star (L.asc (n + 1) k) := by
    simpa using congrArg star hc.eq.symm
  have h4 : L.asc n (k + 1) = L.e (n + 1) * L.asc (n + 1) k := L.asc_succ' n k
  calc star (L.asc n (k + 1)) * x * L.asc n (k + 1)
      = star (L.asc (n + 1) k) * (L.e (n + 1) * x * L.e (n + 1)) * L.asc (n + 1) k := by
        rw [h4, star_mul, he.isSelfAdjoint.star_eq]
        simp only [mul_assoc]
    _ = L.cond 0 n x * (star (L.asc n (k + 1)) * L.asc n (k + 1)) := by
        rw [h2, h4, star_mul, he.isSelfAdjoint.star_eq, ← mul_assoc (star _), h3]
        simp only [mul_assoc]
        rw [← mul_assoc (L.e (n + 1)) (L.e (n + 1)), he.isIdempotentElem.eq]
    _ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • (L.cond 0 n x * L.e (n + k + 1)) := by
        rw [L.star_asc_mul_asc n k, mul_smul_comm]

/-- `d² ^ k * λ ^ k = 1`. -/
theorem modulus_sq_pow_mul_inv (k : ℕ) :
    ((L.modulus : ℂ) ^ 2) ^ k * ((L.modulus : ℂ)⁻¹ ^ 2) ^ k = 1 := by
  rw [← mul_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
    L.modulus_pos.ne')), one_pow]

/-- The `k`-step Jones projection of the row `m` implements the expectation of `A 0 (m + k)`
onto `A 0 m`. -/
theorem rowJones_mul_mul_rowJones (m k : ℕ) {x : 𝔄} (hx : x ∈ L.alg 0 (m + k)) :
    rowJones L m k * x * rowJones L m k = L.cond 0 m x * rowJones L m k := by
  induction k generalizing x with
  | zero =>
    rw [Nat.add_zero] at hx
    rw [L.cond_of_mem hx]
    change 1 * x * 1 = x * 1
    rw [one_mul]
  | succ k ih =>
    set c := L.cond 0 (m + k) x
    have hkey := star_asc_mul_mul_asc_of_mem L (m + k) k hx
    have he : L.e (m + k + k + 1) * rowJones L m k = rowJones L m k * L.e (m + k + k + 1) :=
      L.e_mul_comm_of_mem (by omega) (rowJones_mem L m k)
    have hes : L.e (m + k + k + 1) * star (L.asc (m + k) (k + 1)) =
        star (L.asc (m + k) (k + 1)) := by
      have h := congrArg star (L.asc_mul_e (m + k) k)
      rwa [star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq] at h
    have hc : L.cond 0 m c = L.cond 0 m x := L.cond_cond_of_le le_rfl (by omega) x
    have hu : Commute (L.asc (m + k) (k + 1)) (L.cond 0 m x) :=
      asc_commute_of_mem L (by omega) _ (L.cond_mem 0 m x)
    calc rowJones L m (k + 1) * x * rowJones L m (k + 1)
        = (((L.modulus : ℂ) ^ 2) ^ k * ((L.modulus : ℂ) ^ 2) ^ k) •
            (L.asc (m + k) (k + 1) * (rowJones L m k *
              (star (L.asc (m + k) (k + 1)) * x * L.asc (m + k) (k + 1)) * rowJones L m k) *
              star (L.asc (m + k) (k + 1))) := by
          rw [rowJones_succ, smul_mul_assoc, smul_mul_smul_comm]
          simp only [mul_assoc]
      _ = ((L.modulus : ℂ) ^ 2) ^ k •
            (L.asc (m + k) (k + 1) * (rowJones L m k * c * rowJones L m k) *
              (L.e (m + k + k + 1) * star (L.asc (m + k) (k + 1)))) := by
          rw [hkey, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
            mul_assoc (((L.modulus : ℂ) ^ 2) ^ k), modulus_sq_pow_mul_inv, mul_one]
          congr 1
          simp only [mul_assoc]
          rw [← mul_assoc (L.e (m + k + k + 1)) (rowJones L m k), he, mul_assoc]
      _ = L.cond 0 m x * rowJones L m (k + 1) := by
          rw [hes, ih (L.cond_mem 0 (m + k) x), hc, rowJones_succ, mul_smul_comm, ← mul_assoc,
            hu.eq]
          simp only [mul_assoc]

/-- The Markov property of the `k`-step Jones projection of the row `m`:
`tr (x * F) = λ ^ k * tr x` for `x` in `A 0 (m + k)`. -/
theorem tr_mul_rowJones (m k : ℕ) {x : 𝔄} (hx : x ∈ L.alg 0 (m + k)) :
    L.tr (x * rowJones L m k) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr x := by
  induction k generalizing x with
  | zero =>
    change L.tr (x * 1) = _
    rw [mul_one, pow_zero, one_mul]
  | succ k ih =>
    set c := L.cond 0 (m + k) x
    have hkey := star_asc_mul_mul_asc_of_mem L (m + k) k hx
    have he : L.e (m + k + k + 1) * rowJones L m k = rowJones L m k * L.e (m + k + k + 1) :=
      L.e_mul_comm_of_mem (by omega) (rowJones_mem L m k)
    have hc : c ∈ L.alg 0 (m + k) := L.cond_mem _ _ _
    have hmem : c * rowJones L m k ∈ L.alg 0 (m + k + k + 1) :=
      mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) hc)
        (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (rowJones_mem L m k))
    calc L.tr (x * rowJones L m (k + 1))
        = ((L.modulus : ℂ) ^ 2) ^ k * L.tr (star (L.asc (m + k) (k + 1)) * x *
            L.asc (m + k) (k + 1) * rowJones L m k) := by
          rw [rowJones_succ, mul_smul_comm, map_smul, smul_eq_mul]
          congr 1
          rw [← mul_assoc, ← mul_assoc, L.tr_mul_comm]
          simp only [mul_assoc]
      _ = L.tr (c * rowJones L m k * L.e (m + k + k + 1)) := by
          rw [hkey, smul_mul_assoc, map_smul, smul_eq_mul, ← mul_assoc, modulus_sq_pow_mul_inv,
            one_mul, mul_assoc c (L.e _), he, ← mul_assoc]
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ (k + 1) * L.tr x := by
          rw [L.tr_mul_e (by omega) hmem, ih hc, L.tr_cond, pow_succ']
          ring

/-- The ascending words of the dual lattice are those of the lattice one index up. -/
theorem coe_dual_asc (i r : ℕ) :
    ((L.dual.asc i r : L.dualCarrier) : 𝔄) = L.asc (i + 1) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [asc_succ, asc_succ, MulMemClass.coe_mul, ih, L.dual_e (by omega)]
    congr 2
    omega

/-- The multi-step Jones projections of the rows of the dual lattice are those of the lattice
one row down. -/
theorem coe_dual_rowJones (m k : ℕ) :
    ((rowJones L.dual m k : L.dualCarrier) : 𝔄) = rowJones L (m + 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rowJones_succ, rowJones_succ, SetLike.val_smul, MulMemClass.coe_mul, MulMemClass.coe_mul,
      StarMemClass.coe_star, ih, coe_dual_asc, dual_modulus,
      show m + k + 1 = m + 1 + k by omega]

variable {L} in
/-- In a standard λ-lattice, a projection `p` of `A 0 k` has a conjugate in `A k (2 k)`: a
projection `q` of the same trace with `q * f k = p * f k`. -/
theorem exists_conj_multiJones (hst : L.IsStandard) {k : ℕ} {p : 𝔄} (hp : p ∈ L.alg 0 k)
    (hpp : IsStarProjection p) :
    ∃ q ∈ L.alg k (2 * k), IsStarProjection q ∧ q * L.multiJones k = p * L.multiJones k ∧
      L.tr q = L.tr p := by
  obtain ⟨q, hq, hqf⟩ := L.exists_mem_mul_multiJones_eq' (k := k)
    (L.alg_mono _ _ _ _ le_rfl (by omega) hp)
  have hc : ∀ z ∈ L.alg k (2 * k), p * z = z * p := fun z hz =>
    hst 0 k k (2 * k) le_rfl (Nat.zero_le _) (by omega) p hp z hz
  have hidem : q * q = q := by
    have h0 : (q * q - q) * L.multiJones k = 0 := by
      rw [sub_mul, mul_assoc, hqf, ← mul_assoc, ← hc q hq, mul_assoc, hqf, ← mul_assoc,
        hpp.isIdempotentElem.eq, sub_self]
    exact sub_eq_zero.1 (L.eq_zero_of_mul_multiJones_eq_zero' (sub_mem (mul_mem hq hq) hq) h0)
  have htr : L.tr q = L.tr p := by
    have h1 := L.multiJones_mul_mul_multiJones' hq
    rw [mul_assoc, hqf, ← mul_assoc, L.multiJones_mul_mul_multiJones hp] at h1
    exact (smul_left_injective ℂ (L.multiJones_ne_zero k) h1).symm
  have hstar : star q = q := by
    have hfq : L.multiJones k * star q = L.multiJones k * p := by
      have h := congrArg star hqf
      rwa [star_mul, star_mul, L.star_multiJones, hpp.isSelfAdjoint.star_eq] at h
    refine L.eq_of_tr_mul_eq (star_mem hq) hq fun z hz => ?_
    have h1 : L.tr (L.multiJones k * (z * q)) = L.tr (L.multiJones k * (star q * z)) :=
      calc L.tr (L.multiJones k * (z * q)) = L.tr (z * (q * L.multiJones k)) := by
            rw [L.tr_mul_comm, mul_assoc]
        _ = L.tr (p * (z * L.multiJones k)) := by rw [hqf, ← mul_assoc, ← hc z hz, mul_assoc]
        _ = L.tr (z * (L.multiJones k * star q)) := by rw [L.tr_mul_comm, mul_assoc, ← hfq]
        _ = L.tr (L.multiJones k * (star q * z)) := by rw [L.tr_mul_comm, mul_assoc]
    rw [L.tr_multiJones_mul (mul_mem hz hq),
      L.tr_multiJones_mul (mul_mem (star_mem hq) hz)] at h1
    rw [← mul_left_cancel₀ (pow_ne_zero k L.inv_modulus_sq_ne_zero) h1, L.tr_mul_comm]
  exact ⟨q, hq, ⟨hidem, hstar⟩, hqf, htr⟩

/-- In a standard λ-lattice, a projection `p` of `A m (m + k)` has a conjugate in
`A (m + k) (m + 2 k)`: a projection `q` of the same trace that agrees with `p` on the `k`-step
Jones projection of the row `m`. -/
theorem exists_conj_rowJones (k m : ℕ) :
    ∀ {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄),
      L.IsStandard → ∀ p ∈ L.alg m (m + k), IsStarProjection p →
        ∃ q ∈ L.alg (m + k) (m + 2 * k), IsStarProjection q ∧
          q * rowJones L m k = p * rowJones L m k ∧ L.tr q = L.tr p := by
  induction m with
  | zero =>
    intro 𝔄 _ _ _ _ L hst p hp hpp
    simp only [Nat.zero_add, rowJones_zero_eq] at hp ⊢
    exact exists_conj_multiJones hst hp hpp
  | succ m ih =>
    intro 𝔄 _ _ _ _ L hst p hp hpp
    have hpc : p ∈ L.dualCarrier :=
      ⟨m + 1 + k, L.alg_mono _ _ _ _ (by omega) le_rfl hp⟩
    have hp' : (⟨p, hpc⟩ : L.dualCarrier) ∈ L.dual.alg m (m + k) := by
      change p ∈ L.alg (m + 1) (m + k + 1)
      exact L.alg_mono _ _ _ _ le_rfl (by omega) hp
    have hpp' : IsStarProjection (⟨p, hpc⟩ : L.dualCarrier) :=
      ⟨Subtype.ext hpp.isIdempotentElem.eq, Subtype.ext hpp.isSelfAdjoint.star_eq⟩
    obtain ⟨q, hq, hqq, hqf, htr⟩ := ih L.dual (L.dual_isStandard hst) _ hp' hpp'
    refine ⟨(q : 𝔄), ?_, ⟨congrArg Subtype.val hqq.isIdempotentElem.eq,
      congrArg Subtype.val hqq.isSelfAdjoint.star_eq⟩, ?_, htr⟩
    · have hq' : (q : 𝔄) ∈ L.alg (m + k + 1) (m + 2 * k + 1) := hq
      exact L.alg_mono _ _ _ _ (by omega) (by omega) hq'
    · have h := congrArg Subtype.val hqf
      simpa [coe_dual_rowJones] using h

end SmallIndexSubfactors

import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.MeanSquare
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.CoeffLists
import Mathlib.Data.Nat.Totient

/-!
# Roots of unity satisfying the equation of a translate

If a primitive `N`th root of unity `z` satisfies `z ^ m * g z = g' z`, where `g'` has the
coefficients of `g` in the reverse order, then so does its conjugate `-z`, `z ^ 2` or `-z ^ 2`,
according to `N` modulo `4`. Eliminating `z ^ m` leaves one of three equations that depend on `m`
only through its parity, so the possible `N` form a finite list, independent of `m`. The list is
checked modulo primes.

## Main definitions

* `SmallIndexSubfactors.Translates.ordersCheck g s S C`: every order other than those in `S`
  is too large for the degree of its equation or excluded by a certificate in `C`.

## Main results

* `SmallIndexSubfactors.Translates.order_mem_of_eq`: soundness of the check.
-/

open Polynomial

namespace SmallIndexSubfactors.Translates

/-- The equation left for the primitive `N`th roots of unity. -/
noncomputable def unityPoly (g : List ℤ) (s : ℤ) (N : ℕ) : ℤ[X] :=
  let a := coeffPoly g
  let b := coeffPoly g.reverse
  if N % 4 = 0 then C s * b * a.comp (-X) - b.comp (-X) * a
  else if N % 2 = 1 then b * b * a.comp (X * X) - a * a * b.comp (X * X)
  else C s * (b * b) * a.comp (-(X * X)) - a * a * b.comp (-(X * X))

/-- The value of that equation modulo `p`. -/
def unityValue (g : List ℤ) (s : ℤ) (N p : ℕ) (u : ℤ) : ℤ :=
  let a := evalMod p u g
  let b := evalMod p u g.reverse
  if N % 4 = 0 then s * b * evalMod p (-u) g - evalMod p (-u) g.reverse * a
  else if N % 2 = 1 then b * b * evalMod p (u * u) g - a * a * evalMod p (u * u) g.reverse
  else s * (b * b) * evalMod p (-(u * u)) g - a * a * evalMod p (-(u * u)) g.reverse

/-- The test that `u` is a primitive `N`th root of unity modulo the prime `p`. -/
def primitiveCheck (N p : ℕ) (u : ℤ) : Bool :=
  primeCheck p && decide (0 < N) && u ^ N % p == 1 &&
    (List.range N).all fun d => Nat.beq d 0 || !Nat.beq (N % d) 0 || u ^ d % p != 1

/-- The number of `k < n` prime to `N`, the recursor written out for the kernel. -/
noncomputable def countCoprime (N n : ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => Bool.rec ih (ih + 1) (Nat.beq (Nat.gcd N k) 1)) n

/-- `countCoprime N N` is the totient. -/
theorem countCoprime_self (N : ℕ) : countCoprime N N = N.totient := by
  have h : ∀ n, countCoprime N n = ((Finset.range n).filter fun k => N.Coprime k).card := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show Bool.rec (motive := fun _ => ℕ) (countCoprime N n) (countCoprime N n + 1)
          (Nat.beq (Nat.gcd N n) 1) = _
      rw [Finset.range_add_one, Finset.filter_insert, ih]
      by_cases hn : N.Coprime n
      · rw [if_pos hn, Finset.card_insert_of_notMem (by simp),
          show Nat.beq (Nat.gcd N n) 1 = true by simpa [Nat.beq_eq] using hn]
      · rw [if_neg hn, show Nat.beq (Nat.gcd N n) 1 = false from
          Bool.eq_false_iff.2 fun h => hn (Nat.eq_of_beq_eq_true h)]
  rw [h, Nat.totient_eq_card_coprime]

/-- The check of the possible orders. A certificate `(N, p, u)` excludes `N`. -/
noncomputable def ordersCheck (g : List ℤ) (s : ℤ) (S : List ℕ) (C : List (ℕ × ℕ × ℤ)) : Bool :=
  decide (g.length ≤ 8) &&
    [4, 3, 6].all (fun N => unityValue g s N 0 2 != 0) &&
    (List.range' 3 88).all fun N => S.contains N ||
      (C.any fun c => c.1 == N && primitiveCheck N c.2.1 c.2.2 &&
          unityValue g s N c.2.1 c.2.2 % c.2.1 != 0) ||
        Nat.blt (4 * (g.length - 1)) (countCoprime N N)

/-- `unityValue` is the value of `unityPoly`. -/
theorem intCast_unityValue (g : List ℤ) (s : ℤ) (N p : ℕ) (u : ℤ) :
    ((unityValue g s N p u : ℤ) : ZMod p) = aeval (u : ZMod p) (unityPoly g s N) := by
  simp only [unityValue, unityPoly]
  split_ifs <;> simp [aeval_comp, intCast_evalMod]

/-- A successful test of a primitive root of unity. -/
theorem isPrimitiveRoot_of_primitiveCheck {N p : ℕ} {u : ℤ}
    (h : primitiveCheck N p u = true) : p.Prime ∧ IsPrimitiveRoot (u : ZMod p) N := by
  simp only [primitiveCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
  obtain ⟨⟨⟨hp, hN⟩, hpow⟩, hlt⟩ := h
  have hp' := prime_of_primeCheck hp
  have h1 : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp'.one_lt)
  have hiff : ∀ d : ℕ, u ^ d % (p : ℤ) = 1 ↔ (u : ZMod p) ^ d = 1 := fun d => by
    rw [← Int.cast_pow, ← Int.cast_one (R := ZMod p), ZMod.intCast_eq_intCast_iff', h1]
  refine ⟨hp', IsPrimitiveRoot.mk_of_lt _ hN ((hiff N).1 hpow) fun d hd hdN h0 => ?_⟩
  -- the smallest exponent divides `N`
  set k := orderOf (u : ZMod p)
  have hk : k ∣ N := orderOf_dvd_of_pow_eq_one ((hiff N).1 hpow)
  have hkd : k ≤ d := orderOf_le_of_pow_eq_one hd h0
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk hN
  rcases hlt k (lt_of_le_of_lt hkd hdN) with (h' | h') | h'
  · have := Nat.eq_of_beq_eq_true h'
    omega
  · simp [Nat.mod_eq_zero_of_dvd hk] at h'
  · exact h' ((hiff k).2 (pow_orderOf_eq_one _))

/-- The degree of the equation is at most four times that of `g`. -/
theorem natDegree_unityPoly_le (g : List ℤ) (s : ℤ) (N : ℕ) :
    (unityPoly g s N).natDegree ≤ 4 * (g.length - 1) := by
  set e := g.length - 1 with he
  have ha : (coeffPoly g).natDegree ≤ e := natDegree_coeffPoly_le g
  have hb : (coeffPoly g.reverse).natDegree ≤ e := by
    simpa [he] using natDegree_coeffPoly_le g.reverse
  have hc : ∀ (P Q : ℤ[X]) (a b : ℕ), P.natDegree ≤ a → Q.natDegree ≤ b →
      (P.comp Q).natDegree ≤ a * b := fun P Q a b h1 h2 =>
    natDegree_comp_le.trans (Nat.mul_le_mul h1 h2)
  have hX : (-X : ℤ[X]).natDegree ≤ 1 := by simp
  have hX2 : (X * X : ℤ[X]).natDegree ≤ 2 := natDegree_mul_le.trans (by simp)
  have hX3 : (-(X * X) : ℤ[X]).natDegree ≤ 2 := by rw [natDegree_neg]; exact hX2
  have h1 := hc _ _ _ _ ha hX
  have h2 := hc _ _ _ _ hb hX
  have h3 := hc _ _ _ _ ha hX2
  have h4 := hc _ _ _ _ hb hX2
  have h5 := hc _ _ _ _ ha hX3
  have h6 := hc _ _ _ _ hb hX3
  simp only [unityPoly]
  split_ifs
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_mul_le.trans (add_le_add
        ((natDegree_C_mul_le _ _).trans hb) h1)).trans (by omega)
    · exact (natDegree_mul_le.trans (add_le_add h2 ha)).trans (by omega)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add hb hb))
        h3)).trans (by omega)
    · exact (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add ha ha))
        h4)).trans (by omega)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans (add_le_add hb hb))) h5)).trans (by omega)
    · exact (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add ha ha))
        h6)).trans (by omega)

/-- A number from `91` to `419` is prime to more than `28` smaller numbers. -/
theorem lt_totient_of_mem {N : ℕ} (hN : N ∈ List.range' 91 329) : 28 < Nat.totient N := by
  have hcount : ∀ N ∈ List.range' 91 329,
      29 ≤ ((List.range (min N 130)).filter fun k => Nat.gcd N k == 1).length := by
    decide +kernel
  refine lt_of_lt_of_le (hcount N hN) ?_
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Nat.totient_eq_card_coprime]
  refine Finset.card_le_card fun k hk => ?_
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hk
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk.2⟩

/-- The square of a number is at most eight times the cube of its totient. -/
theorem sq_le_totient_pow (N : ℕ) :
    N ^ 2 ≤ N.totient ^ 3 * ((if 2 ∣ N then 4 else 1) * (if 3 ∣ N then 2 else 1)) := by
  induction N using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hdvd : ∀ q : ℕ, q.Prime → (q ∣ p ^ (k + 1) ↔ q = p) := fun q hq =>
      ⟨fun h => (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h),
        fun h => h ▸ dvd_pow_self p k.succ_ne_zero⟩
    simp only [hdvd 2 Nat.prime_two, hdvd 3 Nat.prime_three]
    rw [Nat.totient_prime_pow_succ hp, pow_succ p k, mul_pow, mul_pow, mul_assoc]
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    refine Nat.mul_le_mul (Nat.pow_le_pow_right hpk (by norm_num)) ?_
    have h2 := hp.two_le
    by_cases h5 : 5 ≤ p
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 5 := ⟨p - 5, by omega⟩
      rw [if_neg (by omega), if_neg (by omega), show q + 5 - 1 = q + 4 by omega]
      nlinarith
    · interval_cases p <;> simp_all (config := { decide := true })
  | coprime a b _ _ hab iha ihb =>
    have hmul : ∀ q : ℕ, q.Prime → ∀ c : ℕ, (if q ∣ a * b then c else 1) =
        (if q ∣ a then c else 1) * (if q ∣ b then c else 1) := fun q hq c => by
      have : ¬(q ∣ a ∧ q ∣ b) := fun h => hq.not_dvd_one (hab ▸ Nat.dvd_gcd h.1 h.2)
      by_cases ha : q ∣ a <;> by_cases hb : q ∣ b <;> simp_all [hq.dvd_mul]
    rw [Nat.totient_mul hab, mul_pow, mul_pow, hmul 2 Nat.prime_two, hmul 3 Nat.prime_three]
    exact (Nat.mul_le_mul iha ihb).trans (le_of_eq (by ring))

/-- A number with totient at most `28` is at most `90`. -/
theorem le_of_totient_le {N : ℕ} (h : N.totient ≤ 28) : N ≤ 90 := by
  by_contra! hlt
  have hk : N ^ 2 ≤ 175616 := (sq_le_totient_pow N).trans ((Nat.mul_le_mul
    (Nat.pow_le_pow_left h 3)
    (by split_ifs <;> norm_num : (if 2 ∣ N then 4 else 1) * (if 3 ∣ N then 2 else 1) ≤ 8)).trans
    le_rfl)
  have hN : N ≤ 419 := by nlinarith
  exact absurd (lt_totient_of_mem (List.mem_range'_1.2 ⟨hlt, by omega⟩)) (not_lt.2 h)

/-- **The orders of the roots of unity on a translate** are `1`, `2` or in the checked list. -/
theorem order_mem_of_eq {g : List ℤ} {s : ℤ} {S : List ℕ} {C : List (ℕ × ℕ × ℤ)}
    (hcheck : ordersCheck g s S C = true) {m : ℕ} (hs : s = (-1) ^ m) {N : ℕ}
    (hN : 3 ≤ N) {z : ℂ} (hz : IsPrimitiveRoot z N)
    (heq : z ^ m * aeval z (coeffPoly g) = aeval z (coeffPoly g.reverse)) : N ∈ S := by
  simp only [ordersCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, List.contains_iff_mem,
    countCoprime_self, Nat.blt_eq]
    at hcheck
  obtain ⟨⟨hlen, hne⟩, hall⟩ := hcheck
  have hN0 : 0 < N := by omega
  have hsgn : ((-1 : ℂ) ^ m) = (s : ℂ) := by rw [hs]; push_cast; rfl
  -- the conjugate satisfies the same equation
  have hconj : ∀ w : ℂ, IsPrimitiveRoot w N →
      w ^ m * aeval w (coeffPoly g) = aeval w (coeffPoly g.reverse) := fun w hw => by
    have := aeval_eq_zero_of_isPrimitiveRoot (f := X ^ m * coeffPoly g - coeffPoly g.reverse)
      hN0 hz hw (by simp [heq])
    simpa [sub_eq_zero] using this
  set P := unityPoly g s N with hPdef
  have hPz : aeval z P = 0 := by
    simp only [hPdef, unityPoly]
    split_ifs with h4 h2
    · obtain ⟨M, hM⟩ : 2 ∣ N := by omega
      have hneg : IsPrimitiveRoot (-z) N := by
        have h1 : z ^ M = -1 :=
          (IsPrimitiveRoot.pow hN0 hz (by rw [hM, mul_comm] : N = M * 2)).eq_neg_one_of_two_right
        rw [← neg_one_mul, ← h1, ← pow_succ]
        refine hz.pow_of_coprime _ ((Nat.coprime_comm).1 ?_)
        have hMe : 2 ∣ M := by omega
        refine Nat.Coprime.coprime_dvd_left (hM ▸ mul_dvd_mul_right hMe M : N ∣ M * M) ?_
        exact Nat.Coprime.mul_left (Nat.coprime_self_add_right.2 (Nat.coprime_one_right M))
          (Nat.coprime_self_add_right.2 (Nat.coprime_one_right M))
      have h1 := hconj _ hneg
      rw [neg_pow, hsgn] at h1
      simp only [map_sub, map_mul, aeval_comp, map_neg, aeval_X,
        eq_intCast, map_intCast]
      rw [← heq, ← h1]
      ring
    · have hsq : IsPrimitiveRoot (z * z) N := by
        rw [← pow_two]
        exact hz.pow_of_coprime 2 ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))
      have h1 := hconj _ hsq
      simp only [map_sub, map_mul, aeval_comp, aeval_X]
      rw [← heq, ← h1, mul_pow]
      ring
    · obtain ⟨M, hM⟩ : 2 ∣ N := by omega
      have hMo : ¬ 2 ∣ M := by omega
      have hsq : IsPrimitiveRoot (z * z) M := by
        rw [← pow_two]
        exact IsPrimitiveRoot.pow hN0 hz hM
      have hneg : IsPrimitiveRoot (-(z * z)) N := by
        rw [← neg_one_mul, hM]
        exact isPrimitiveRoot_mul ((Nat.prime_two.coprime_iff_not_dvd).2 hMo)
          (IsPrimitiveRoot.neg_one 0 (by norm_num)) hsq
      have h1 := hconj _ hneg
      rw [neg_pow, hsgn, mul_pow] at h1
      simp only [map_sub, map_mul, aeval_comp, map_neg, aeval_X,
        eq_intCast, map_intCast]
      rw [← heq, ← h1]
      ring
  have hP0 : P ≠ 0 := by
    intro h0
    obtain ⟨N', hN', hsame⟩ : ∃ N' ∈ [4, 3, 6], unityPoly g s N' = P := by
      rcases (show N % 4 = 0 ∨ N % 2 = 1 ∨ N % 4 = 2 by omega) with h | h | h
      · exact ⟨4, by simp, by simp [hPdef, unityPoly, h]⟩
      · refine ⟨3, by simp, ?_⟩
        simp only [hPdef, unityPoly]
        rw [if_neg (by omega : ¬ N % 4 = 0), if_pos h]
        rfl
      · refine ⟨6, by simp, ?_⟩
        simp only [hPdef, unityPoly]
        rw [if_neg (by omega : ¬ N % 4 = 0), if_neg (by omega : ¬ N % 2 = 1)]
        rfl
    refine hne N' hN' ?_
    have := intCast_unityValue g s N' 0 2
    rwa [hsame, h0, map_zero, Int.cast_eq_zero] at this
  obtain ⟨R, hR⟩ : cyclotomic N ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hz hN0]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hN0) hPz
  have hdeg : N.totient ≤ 4 * (g.length - 1) := by
    rw [← natDegree_cyclotomic N ℤ]
    exact (natDegree_le_of_dvd ⟨R, hR⟩ hP0).trans (natDegree_unityPoly_le g s N)
  have hNle := le_of_totient_le (N := N) (by omega)
  rcases hall N (List.mem_range'_1.2 ⟨hN, by omega⟩) with (h | h) | h
  · exact h
  · obtain ⟨⟨N', p, u⟩, -, ⟨hNN, hu⟩, hval⟩ := h
    obtain ⟨hp, hprim⟩ := isPrimitiveRoot_of_primitiveCheck hu
    have : Fact p.Prime := ⟨hp⟩
    refine absurd (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_)) hval
    rw [intCast_unityValue, ← hPdef, hR, map_mul, aeval_def, ← eval_map, map_cyclotomic,
      (hprim.isRoot_cyclotomic hN0).eq_zero, zero_mul]
  · omega

end SmallIndexSubfactors.Translates

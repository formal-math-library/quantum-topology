import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Selecting square roots of one by conjugates

For odd `b` some combination of the conjugates annihilates, with every function whose quadratic
exponential sums vanish at all units, all residues `x` but those with `x² ≡ 1` modulo a divisor
`D` of `b` with `b ∣ D²`, and is `1` at `x = ± 1`.

## Main results

* `Canon.AlternatingGaussSum.exists_selection`
-/

noncomputable section

open Finset ZMod

namespace Canon.AlternatingGaussSum

variable {b : ℕ} [NeZero b]

/-- The primes whose square divides `b`. -/
def squarePrimes (b : ℕ) : Finset ℕ := b.primeFactors.filter fun p => p ^ 2 ∣ b

/-- `b` without one factor of each prime whose square divides it. -/
def reduced (b : ℕ) : ℕ := b / ∏ p ∈ squarePrimes b, p

theorem prod_squarePrimes_sq_dvd (b : ℕ) : (∏ p ∈ squarePrimes b, p) ^ 2 ∣ b := by
  rw [← prod_pow]
  refine prod_dvd_of_isRelPrime (fun p hp q hq hpq => ?_) fun p hp => (mem_filter.1 hp).2
  refine Nat.coprime_iff_isRelPrime.1 (Nat.Coprime.pow 2 2 ?_)
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1)
    (Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1)).2 hpq

theorem reduced_dvd (b : ℕ) : reduced b ∣ b :=
  Nat.div_dvd_of_dvd ((dvd_pow_self _ two_ne_zero).trans (prod_squarePrimes_sq_dvd b))

theorem dvd_reduced_sq (b : ℕ) : b ∣ reduced b ^ 2 := by
  have h := prod_squarePrimes_sq_dvd b
  have hb := Nat.mul_div_cancel' ((dvd_pow_self _ two_ne_zero).trans h)
  rw [← reduced] at hb
  set r := ∏ p ∈ squarePrimes b, p
  have hr : 0 < r := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos
  obtain ⟨j, hj⟩ : r ∣ reduced b :=
    Nat.dvd_of_mul_dvd_mul_left hr (by rwa [hb, ← sq])
  conv_lhs => rw [← hb]
  exact ⟨j, by rw [sq, hj]; ring⟩

omit [NeZero b] in
theorem exists_shift (hb : Odd b) {p : ℕ} (hp : p ∈ b.primeFactors) :
    ∃ j : ℕ, ¬p ∣ j ∧ (¬p ^ 2 ∣ b → ¬IsSquare (1 + (j : ZMod p) * ((b / p : ℕ) : ZMod p))) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpb := Nat.dvd_of_mem_primeFactors hp
  have := Fact.mk hpp
  by_cases hsq : p ^ 2 ∣ b
  · exact ⟨1, hpp.not_dvd_one, fun h => absurd hsq h⟩
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ringChar_zmod_n]
    rintro rfl
    obtain ⟨i, hi⟩ := hb.of_dvd_nat hpb
    omega)
  have hunit : ((b / p : ℕ) : ZMod p) ≠ 0 := fun h => hsq <| by
    rw [natCast_eq_zero_iff _ p] at h
    have := Nat.mul_dvd_mul_left p h
    rwa [Nat.mul_div_cancel' hpb, ← sq] at this
  refine ⟨((n - 1) / ((b / p : ℕ) : ZMod p)).val, fun h => hn ?_, fun _ => ?_⟩
  · rw [← natCast_eq_zero_iff _ p, natCast_zmod_val, div_eq_zero_iff,
      or_iff_left hunit, sub_eq_zero] at h
    rw [h]
    exact IsSquare.one
  · rwa [natCast_zmod_val, div_mul_cancel₀ _ hunit, add_sub_cancel]

/-- A combination of conjugates that selects square roots of one modulo `reduced b`. -/
theorem exists_selection (hb : Odd b) : ∃ σ : ZMod b → ℂ, σ 1 = 1 ∧ (∀ x, ‖σ x‖ ≤ 1) ∧
    (∀ κ : ℕ, 1 ≤ κ → σ ((κ : ZMod b) ^ 2) ≠ 0 → reduced b ∣ κ ^ 2 - 1) ∧
    ∀ φ : ZMod b → ℂ, (∀ v : (ZMod b)ˣ, ∑ x, φ x * stdAddChar ((v : ZMod b) * x ^ 2) = 0) →
      ∑ x, φ x * σ (x ^ 2) = 0 := by
  classical
  choose! j hj hjsq using fun p hp => exists_shift hb (p := p) hp
  set P := b.primeFactors with hP
  set d : ℕ → ℕ := fun p => j p * (b / p) with hd
  set τ : Finset ℕ → ZMod b := fun J => 1 + ∑ p ∈ J, (d p : ZMod b) with hτ
  set σ : ZMod b → ℂ := fun x => ∑ J ∈ P.powerset with τ J = x, (-1 : ℂ) ^ J.card with hσ
  have hprime : ∀ {p}, p ∈ P → p.Prime ∧ p ∣ b := fun hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  -- the targets are distinct
  have hinj : ∀ J ∈ P.powerset, ∀ J' ∈ P.powerset, τ J = τ J' → J ⊆ J' := by
    intro J hJ J' hJ' he p hp
    rw [mem_powerset] at hJ hJ'
    by_contra hp'
    obtain ⟨hpp, hpb⟩ := hprime (hJ hp)
    set e := b.factorization p
    have hpe : p ^ e ∣ b := Nat.ordProj_dvd b p
    set M : ℕ := b / p ^ e
    have hz : ∀ q ∈ P, q ≠ p → ((d q : ZMod b)) * (M : ZMod b) = 0 := fun q hq hne => by
      obtain ⟨hqp, hqb⟩ := hprime hq
      rw [← Nat.cast_mul, natCast_eq_zero_iff _ b]
      have hqM : q ∣ M := by
        have hcop := (Nat.coprime_primes hqp hpp).2 hne
        refine (hcop.pow_right e).dvd_of_dvd_mul_right ?_
        rwa [Nat.div_mul_cancel hpe]
      obtain ⟨k, hk⟩ := hqM
      exact ⟨j q * k, by rw [hd, hk, mul_assoc, ← mul_assoc (b / q), Nat.div_mul_cancel hqb]; ring⟩
    have hsum : ∀ I ⊆ P, (∑ q ∈ I, (d q : ZMod b)) * (M : ZMod b) =
        if p ∈ I then (d p : ZMod b) * (M : ZMod b) else 0 := fun I hI => by
      rw [sum_mul]
      split_ifs with hpI
      · exact sum_eq_single_of_mem p hpI fun q hq hne => hz q (hI hq) hne
      · exact sum_eq_zero fun q hq => hz q (hI hq) fun e => hpI (e ▸ hq)
    have h := congrArg (fun x => (x - 1) * (M : ZMod b)) he
    simp only [hτ, add_sub_cancel_left, hsum J hJ, hsum J' hJ', if_pos hp, if_neg hp'] at h
    rw [← Nat.cast_mul, natCast_eq_zero_iff _ b] at h
    have hb0 : b ≠ 0 := NeZero.ne b
    have e1 : b = M * p ^ e := (Nat.div_mul_cancel hpe).symm
    have e2 : b / p * p = b := Nat.div_mul_cancel hpb
    have hd1 : p ^ e * p ∣ j p * b := by
      have h' : M * (p ^ e * p) ∣ M * (j p * b) := by
        have := Nat.mul_dvd_mul_right h p
        rw [show b * p = M * (p ^ e * p) by rw [← mul_assoc, ← e1]] at this
        convert this using 1
        rw [hd]
        calc M * (j p * b) = M * (j p * (b / p * p)) := by rw [e2]
          _ = _ := by ring
      exact Nat.dvd_of_mul_dvd_mul_left
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos b) hpe) (pow_pos hpp.pos _)) h'
    refine Nat.pow_succ_factorization_not_dvd hb0 hpp ?_
    rw [pow_succ]
    refine (Nat.Coprime.dvd_of_dvd_mul_left ?_ hd1)
    exact ((hpp.coprime_iff_not_dvd.2 (hj p (hJ hp))).pow_left e).mul_left
      (hpp.coprime_iff_not_dvd.2 (hj p (hJ hp)))
  have hone : ∀ x, ((P.powerset.filter fun J => τ J = x).card ≤ 1) := fun x =>
    card_le_one.2 fun J hJ J' hJ' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hJ
      obtain ⟨h1', h2'⟩ := mem_filter.1 hJ'
      exact subset_antisymm (hinj J h1 J' h1' (h2.trans h2'.symm))
        (hinj J' h1' J h1 (h2'.trans h2.symm))
  refine ⟨σ, ?_, fun x => ?_, fun κ hκ hne => ?_, fun φ hφ => ?_⟩
  · have hmem : ∅ ∈ P.powerset.filter fun J => τ J = (1 : ZMod b) := by simp [hτ]
    have : P.powerset.filter (fun J => τ J = (1 : ZMod b)) = {∅} :=
      (Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun J hJ =>
        card_le_one.1 (hone 1) J hJ ∅ hmem⟩)
    simp [hσ, this]
  · refine (norm_sum_le _ _).trans ?_
    simpa using (Nat.cast_le (α := ℝ)).2 (hone x)
  · obtain ⟨J, hJ, -⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hJP, hJx⟩ := mem_filter.1 hJ
    rw [mem_powerset] at hJP
    have hsq : ∀ p ∈ J, p ^ 2 ∣ b := fun p hp => by
      by_contra hns
      obtain ⟨hpp, hpb⟩ := hprime (hJP hp)
      have := Fact.mk hpp
      refine hjsq p (hJP hp) hns ⟨(κ : ZMod p), ?_⟩
      have h := congrArg (castHom hpb (ZMod p)) hJx
      simp only [hτ, map_add, map_one, map_sum, map_natCast, map_pow] at h
      rw [sum_eq_single_of_mem p hp fun q hq hne => ?_] at h
      · rw [← sq, ← h, hd]; push_cast; rfl
      · obtain ⟨hqp, hqb⟩ := hprime (hJP hq)
        rw [natCast_eq_zero_iff _ p]
        refine dvd_mul_of_dvd_right (((Nat.coprime_primes hpp hqp).2 hne.symm).dvd_of_dvd_mul_left
          ?_) _
        rwa [Nat.mul_div_cancel' hqb]
    have hD : ∀ p ∈ J, reduced b ∣ b / p := fun p hp => by
      have hmem : p ∈ squarePrimes b := mem_filter.2 ⟨hJP hp, hsq p hp⟩
      have hpb := (hprime (hJP hp)).2
      rw [reduced, Nat.dvd_div_iff_mul_dvd hpb]
      obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun p => p) hmem
      have hr := Nat.mul_div_cancel'
        ((dvd_pow_self _ two_ne_zero).trans (prod_squarePrimes_sq_dvd b))
      rw [hk, mul_assoc] at hr
      refine ⟨k, ?_⟩
      calc b = p * (k * (b / (p * k))) := hr.symm
        _ = _ := by rw [hk]; ring
    have h := congrArg (castHom (reduced_dvd b) (ZMod (reduced b))) hJx
    simp only [hτ, map_add, map_one, map_sum, map_natCast, map_pow] at h
    rw [sum_eq_zero fun p hp => (natCast_eq_zero_iff _ _).2
      (dvd_mul_of_dvd_right (hD p hp) _), add_zero] at h
    rw [← natCast_eq_zero_iff _ (reduced b), Nat.cast_sub (Nat.one_le_pow _ _ hκ),
      Nat.cast_pow, Nat.cast_one, ← h, sub_self]
  · have hzero : ∑ v : ZMod b, ∑ x, φ x * ∑ J ∈ P.powerset,
        (-1 : ℂ) ^ J.card * stdAddChar (v * (x ^ 2 - τ J)) = 0 := by
      refine sum_eq_zero fun v _ => ?_
      have hfac : ∀ x, ∑ J ∈ P.powerset, (-1 : ℂ) ^ J.card * stdAddChar (v * (x ^ 2 - τ J)) =
          stdAddChar (v * x ^ 2) * (stdAddChar (-v) *
            ∏ p ∈ P, (1 - stdAddChar (-(v * (d p : ZMod b))))) := fun x => by
        simp only [sub_eq_add_neg (1 : ℂ), prod_one_add, mul_sum]
        refine sum_congr rfl fun J _ => ?_
        have hprod : ∀ I : Finset ℕ, ∏ p ∈ I, stdAddChar (-(v * (d p : ZMod b))) =
            stdAddChar (∑ p ∈ I, -(v * (d p : ZMod b))) := fun I => by
          induction I using Finset.cons_induction with
          | empty => simp
          | cons q I' hq ih => rw [prod_cons, sum_cons, AddChar.map_add_eq_mul, ih]
        rw [prod_neg, hprod, mul_left_comm (stdAddChar (-v)),
          ← AddChar.map_add_eq_mul, mul_left_comm, ← AddChar.map_add_eq_mul]
        congr 2
        simp only [hτ, sum_neg_distrib, ← mul_sum]
        ring
      simp only [hfac, ← mul_assoc, ← sum_mul]
      by_cases hv : IsUnit v
      · obtain ⟨w, rfl⟩ := hv
        rw [hφ w, zero_mul, zero_mul]
      · rw [← natCast_zmod_val v, isUnit_iff_coprime] at hv
        obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hv
        have hpb : p ∣ b := hpd.trans (Nat.gcd_dvd_right _ _)
        refine mul_eq_zero_of_right _ (prod_eq_zero
          (Nat.mem_primeFactors.2 ⟨hpp, hpb, NeZero.ne b⟩) ?_)
        rw [sub_eq_zero, eq_comm, ← (stdAddChar (N := b)).map_zero_eq_one]
        congr 1
        rw [neg_eq_zero, ← natCast_zmod_val v, ← Nat.cast_mul, natCast_eq_zero_iff _ b]
        obtain ⟨k, hk⟩ := hpd.trans (Nat.gcd_dvd_left _ _)
        exact ⟨j p * k, by
          rw [hd, hk]
          calc p * k * (j p * (b / p)) = j p * k * (p * (b / p)) := by ring
            _ = _ := by rw [Nat.mul_div_cancel' hpb]; ring⟩
    rw [sum_comm] at hzero
    simp only [← mul_sum] at hzero
    have horth : ∀ x, ∑ v : ZMod b, ∑ J ∈ P.powerset,
        (-1 : ℂ) ^ J.card * stdAddChar (v * (x ^ 2 - τ J)) = (b : ℂ) * σ (x ^ 2) := fun x => by
      simp only [hσ]
      rw [sum_comm, sum_filter, mul_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [← mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar b), ZMod.card]
      by_cases h : τ J = x ^ 2
      · simp [h, mul_comm]
      · simp [h, sub_eq_zero, Ne.symm h]
    simp only [horth, mul_left_comm _ (b : ℂ), ← mul_sum] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne b))

end Canon.AlternatingGaussSum

end

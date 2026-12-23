/-
The quantum Frobenius homomorphism on the binomial elements of the simple coroots.
-/
import Canon.Lemmas.QuantumGroup.FullForm.RootOfUnity
import Canon.Lemmas.QuantumGroup.QuantumFrobenius

/-!
# The quantum Frobenius homomorphism on the torus of the restricted quantum group

At a root of unity `q` of odd order `ℓ`, prime to the symmetrizers, the binomial elements
`[K_i; c choose t]` of the simple coroots go to polynomials in `h = h_(α_i^∨)`: the one with the
values `[ℓ m + c choose t]` at the integers `m`.
-/

noncomputable section

open Polynomial Finset

/-- Two polynomials over a field of characteristic zero that agree at the integers are equal. -/
theorem Polynomial.eq_of_eval_intCast {k : Type*} [Field k] [CharZero k] {p p' : k[X]}
    (h : ∀ m : ℤ, p.eval (m : k) = p'.eval (m : k)) : p = p' :=
  Polynomial.eq_of_infinite_eval_eq p p' <|
    (Set.infinite_range_of_injective (Int.cast_injective (α := k))).mono <| by
      rintro _ ⟨m, rfl⟩
      exact h m

/-- If `x e = e (x + c)`, then `p(x) e = e p(x + c)` for every polynomial `p`. -/
theorem Polynomial.aeval_mul_of_mul_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {x e : A}
    {c : k} (h : x * e = e * (x + algebraMap k A c)) (p : k[X]) :
    aeval x p * e = e * aeval x (p.comp (X + C c)) := by
  rw [aeval_comp, map_add, aeval_X, aeval_C]
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, map_add, add_mul, mul_add, hp, hp']
  | monomial n a =>
    have hn : ∀ n : ℕ, x ^ n * e = e * (x + algebraMap k A c) ^ n := fun n => by
      induction n with
      | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
      | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc, ← pow_succ']
    rw [aeval_monomial, aeval_monomial, mul_assoc, hn, ← mul_assoc, Algebra.commutes, mul_assoc]

namespace QuantumGroup.ReductiveDatum.IsQuantumFrobenius

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {Fr : G.HopfHom q}

/-- `Fr [K_i; 0 choose t] = 0` for `0 < t < ℓ`, and `Fr [K_i; 0 choose ℓ] = h_(α_i^∨)`. -/
theorem map_kBinomial_zero_of_le (hFr : G.IsQuantumFrobenius q Fr) (i : I) {t : ℕ} (h0 : t ≠ 0)
    (ht : t ≤ orderOf q) : Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i 0 t) =
      if t = orderOf q then envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (G.coroot i)) else 0 := by
  have hE : ∀ a, a ≠ 0 → a < orderOf q → Fr (RestrictedUq.E G.latticeDatum ℂ q i a) = 0 :=
    fun a ha ha' => hFr.map_E_of_not_dvd i (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha) ha')
  have h := congrArg Fr (RestrictedUq.E_mul_F G.latticeDatum ℂ q i t t)
  rw [map_mul, map_sum, min_self, Finset.sum_eq_add 0 t h0.symm] at h
  · rw [RestrictedUq.kBinomial_zero, mul_one, Nat.sub_zero, map_mul, Nat.sub_self,
      RestrictedUq.F_zero, RestrictedUq.E_zero, one_mul, mul_one,
      show (2 * (t : ℤ) - t - t) = 0 by ring] at h
    split_ifs with hl
    · subst hl
      have he := hFr.map_E_mul_orderOf h0 i 1
      have hf := hFr.map_F_mul_orderOf h0 i 1
      rw [one_mul, envelopingAlgebra.E_one] at he
      rw [one_mul, envelopingAlgebra.F_one] at hf
      have h1 : envelopingAlgebra.ι G ℂ ⁅lieAlgebra.e G ℂ i, lieAlgebra.f G ℂ i⁆ = _ :=
        (UniversalEnvelopingAlgebra.ι ℂ).map_lie (lieAlgebra.e G ℂ i) (lieAlgebra.f G ℂ i)
      rw [← lieAlgebra.lie_e_f G ℂ i, h1, ← sub_eq_iff_eq_add'.2 h, he, hf]
      exact LieRing.of_associative_ring_bracket _ _
    · rw [hE t h0 (lt_of_le_of_ne ht hl), zero_mul, mul_zero, zero_add] at h
      exact h.symm
  · intro a ha hne
    rw [Finset.mem_range] at ha
    rw [map_mul, hE (t - a) (by omega) (by omega), mul_zero]
  · intro h'
    exact absurd (Finset.mem_range.2 (Nat.succ_pos t)) h'
  · intro h'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) h'

/-- The image of `[K_i; c choose t]` is the polynomial in `h_(α_i^∨)` with the values
`[ℓ m + c choose t]`. -/
theorem map_kBinomial_eq_aeval (hFr : G.IsQuantumFrobenius q Fr) (hodd : Odd (orderOf q)) (i : I)
    (hd : Nat.Coprime (orderOf q) (G.cartan.d i)) (c : ℤ) (t : ℕ) {p : ℂ[X]}
    (hp : ∀ m : ℤ, p.eval (m : ℂ) = qBinomialInt (q ^ G.cartan.d i) (orderOf q * m + c) t) :
    Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) =
      aeval (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (G.coroot i))) p := by
  have hv : IsPrimitiveRoot (q ^ G.cartan.d i) (orderOf q) :=
    (IsPrimitiveRoot.orderOf q).pow_of_coprime _ hd.symm
  set v := q ^ G.cartan.d i
  set H := envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (G.coroot i))
  have hvm : ∀ m : ℤ, v ^ ((orderOf q : ℤ) * m) = 1 := fun m => by
    rw [zpow_mul, zpow_natCast, hv.pow_eq_one, one_zpow]
  have hshift : ∀ t, (∀ s ≤ t, ∀ p : ℂ[X],
      (∀ m : ℤ, p.eval (m : ℂ) = qBinomialInt v (orderOf q * m) s) →
        Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i 0 s) = aeval H p) → ∀ (c : ℤ) (p : ℂ[X]),
      (∀ m : ℤ, p.eval (m : ℂ) = qBinomialInt v (orderOf q * m + c) t) →
        Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) = aeval H p := fun t ih c p hp => by
    choose P hP using fun s => exists_polynomial_qBinomialInt (k := ℂ) hv hodd 0 s
    have hpe : p = ∑ j ∈ range (t + 1),
        C ((((v ^ c)⁻¹ : ℂˣ) : ℂ) ^ (t - j) * qBinomialInt v c j) * P (t - j) := by
      refine eq_of_eval_intCast fun m => ?_
      rw [hp, qBinomialInt_add, eval_finsetSum]
      refine sum_congr rfl fun j _ => ?_
      rw [hvm, Units.val_one, one_pow, one_mul, eval_mul, eval_C, hP, add_zero, mul_comm]
    rw [RestrictedUq.kBinomial_eq_sum, map_sum, hpe, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_mul, map_pow, map_K_eq_one, one_pow, one_mul,
      ih (t - j) (Nat.sub_le _ _) (P (t - j)) fun m => by rw [hP, add_zero], map_mul, aeval_C,
      Algebra.smul_def]
  suffices h0 : ∀ s, ∀ p : ℂ[X],
      (∀ m : ℤ, p.eval (m : ℂ) = qBinomialInt v (orderOf q * m) s) →
        Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i 0 s) = aeval H p from
    hshift t (fun s _ => h0 s) c p hp
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p hp
    by_cases hs0 : s = 0
    · subst hs0
      have hp1 : p = 1 := eq_of_eval_intCast fun m => by rw [hp, qBinomialInt_zero_right, eval_one]
      rw [hp1, RestrictedUq.kBinomial_zero, map_one, map_one]
    by_cases hsl : s ≤ orderOf q
    · rw [hFr.map_kBinomial_zero_of_le i hs0 hsl]
      split_ifs with h
      · have hpX : p = X := eq_of_eval_intCast fun m => by
          rw [hp, qBinomialInt_order_mul hv hodd, h, if_pos dvd_rfl, Nat.div_self hodd.pos,
            Ring.choose_one_right, eval_X]
        rw [hpX, aeval_X]
      · have hp0 : p = 0 := eq_of_eval_intCast fun m => by
          rw [hp, qBinomialInt_order_mul hv hodd, if_neg (Nat.not_dvd_of_pos_of_lt
            (Nat.pos_of_ne_zero hs0) (lt_of_le_of_ne hsl h)), eval_zero]
        rw [hp0, map_zero]
    · obtain ⟨b, rfl⟩ : ∃ b, s = orderOf q + b := ⟨s - orderOf q, by omega⟩
      have hc : qBinomial v (orderOf q + b) (orderOf q) ≠ 0 := by
        obtain hl | hl := (Nat.one_le_iff_ne_zero.2 hodd.pos.ne').eq_or_lt
        · have h := qBinomialInt_order_mul (k := ℂ) hv hodd ((1 + b : ℕ) : ℤ) 1
          rw [← hl] at h ⊢
          rw [Nat.cast_one, one_mul, if_pos dvd_rfl, Nat.div_one, Ring.choose_one_right,
            qBinomialInt, if_pos (Int.natCast_nonneg _), Int.toNat_natCast] at h
          rw [h, Int.cast_natCast]
          exact Nat.cast_ne_zero.2 (by omega)
        · rw [← Nat.div_add_mod (orderOf q + b) (orderOf q),
            qBinomial_mul_order_add hv hl hodd _ (Nat.mod_lt _ (by omega)), Nat.cast_ne_zero]
          exact Nat.ne_of_gt (Nat.div_pos (by omega) (by omega))
      obtain ⟨P, hP⟩ := exists_polynomial_qBinomialInt (k := ℂ) hv hodd (0 - orderOf q) b
      have h := congrArg Fr
        (RestrictedUq.kBinomial_mul_kBinomial G.latticeDatum ℂ q i 0 (orderOf q) b)
      rw [map_mul, map_smul, hFr.map_kBinomial_zero_of_le i hodd.pos.ne' le_rfl, if_pos rfl,
        hshift b (fun s hs => ih s (by have := hodd.pos; omega)) _ P hP] at h
      have hX : X * P = C (qBinomial v (orderOf q + b) (orderOf q)) * p :=
        eq_of_eval_intCast fun m => by
          rw [eval_mul, eval_X, hP, eval_mul, eval_C, hp, qBinomial_mul_qBinomialInt,
            qBinomialInt_order_mul hv hodd, if_pos dvd_rfl, Nat.div_self hodd.pos,
            Ring.choose_one_right, zero_sub, sub_eq_add_neg]
      have h1 := congrArg (aeval H) hX
      rw [map_mul, map_mul, aeval_X, aeval_C, ← Algebra.smul_def] at h1
      exact smul_right_injective _ hc (h.symm.trans h1)

end QuantumGroup.ReductiveDatum.IsQuantumFrobenius

end

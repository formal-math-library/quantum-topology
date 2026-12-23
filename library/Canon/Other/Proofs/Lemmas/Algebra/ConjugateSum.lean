import Canon.Other.Proofs.Lemmas.Algebra.ComplexAutomorphism
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sums of the conjugates of a root of unity

The conjugates `x ^ s`, for `s` a unit modulo `M`, of a root of unity `x` of order `d ∣ M` cover
the primitive roots of order `d` evenly, whose sum is the Möbius function at `d`. So their sum is
small unless the order is small, that is divides a fixed factorial.

## Main definitions

* `Canon.conjugateSum`: the sum of the conjugates.

## Main results

* `Canon.norm_conjugateSum_le`
* `Canon.exists_ringEquiv_pow`
-/

noncomputable section

open Finset ArithmeticFunction

namespace Canon

/-- The sum of the conjugates of a root of unity of order dividing `M` under the units mod `M`. -/
def conjugateSum (M : ℕ) [NeZero M] (x : ℂ) : ℂ :=
  ∑ s : (ZMod M)ˣ, x ^ (s : ZMod M).val

/-- The primitive roots of a given order have a sum of norm at most one. -/
theorem norm_sum_primitiveRoots_le {d : ℕ} (hd : 0 < d) :
    ‖∑ x ∈ primitiveRoots d ℂ, x‖ ≤ 1 := by
  classical
  have h : ∀ n > 0, ∑ i ∈ n.divisors, (∑ x ∈ primitiveRoots i ℂ, x) =
      (if n = 1 then (1 : ℂ) else 0) := fun n hn => by
    rw [← sum_biUnion fun i _ j _ hij => IsPrimitiveRoot.disjoint hij,
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
    generalize Complex.exp (2 * Real.pi * Complex.I / n) = ζ at hζ
    have hset : Polynomial.nthRootsFinset n (1 : ℂ) = (range n).image (ζ ^ ·) := by
      ext x
      have : NeZero n := ⟨hn.ne'⟩
      simp only [Polynomial.mem_nthRootsFinset hn, mem_image, mem_range]
      refine ⟨fun hx => hζ.eq_pow_of_pow_eq_one hx, ?_⟩
      rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hset, sum_image fun i hi j hj hij =>
      hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij]
    split_ifs with h1
    · subst h1; simp
    · exact hζ.geom_sum_eq_zero (by omega)
  have h' := (sum_eq_iff_sum_mul_moebius_eq.1 h) d hd
  rw [← h', sum_eq_single (d, 1)]
  · rw [if_pos rfl, mul_one, Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  · intro x hx hne
    have h1 := (Nat.mem_divisorsAntidiagonal.1 hx).1
    rw [if_neg, mul_zero]
    intro h2
    exact hne (Prod.ext (by rw [h2, mul_one] at h1; exact h1) h2)
  · intro hx
    exact absurd (Nat.mem_divisorsAntidiagonal.2 ⟨mul_one d, hd.ne'⟩) hx

/-- The conjugates of a root of unity of order `d` cover the primitive roots of that order
evenly, so that their sum is at most the number of conjugates divided by `φ d`. -/
theorem norm_conjugateSum_mul_totient_le {M : ℕ} [NeZero M] {x : ℂ} (hx : x ^ M = 1) :
    ‖conjugateSum M x‖ * (orderOf x).totient ≤ M.totient := by
  classical
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨M, NeZero.pos M, hx⟩
  have hd := hfin.orderOf_pos
  have hdM : orderOf x ∣ M := orderOf_dvd_of_pow_eq_one hx
  have hx' := IsPrimitiveRoot.orderOf x
  set d := orderOf x
  have : NeZero d := ⟨hd.ne'⟩
  set f := ZMod.unitsMap hdM with hf
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hdM
  have hpow : ∀ s : (ZMod M)ˣ, x ^ (s : ZMod M).val = x ^ ((f s : (ZMod d)ˣ) : ZMod d).val := by
    intro s
    rw [hf, ZMod.unitsMap_val, ← ZMod.natCast_val, ZMod.val_natCast, pow_mod_orderOf]
  have hfib : ∀ u : (ZMod d)ˣ, (univ.filter fun s => f s = u).card =
      (univ.filter fun s => f s = 1).card := by
    intro u
    obtain ⟨s₀, rfl⟩ := hsurj u
    exact card_bij' (fun s _ => s * s₀⁻¹) (fun s _ => s * s₀)
      (fun s hs => by simp only [mem_filter, mem_univ, true_and] at hs ⊢; simp [hs])
      (fun s hs => by simp only [mem_filter, mem_univ, true_and] at hs ⊢; simp [hs])
      (fun s _ => by simp) (fun s _ => by simp)
  set k := (univ.filter fun s => f s = (1 : (ZMod d)ˣ)).card
  have hsum : conjugateSum M x = (k : ℂ) * ∑ y ∈ primitiveRoots d ℂ, y := by
    rw [conjugateSum, sum_congr rfl fun s _ => hpow s,
      ← sum_fiberwise univ f, mul_sum]
    refine (sum_congr rfl fun u _ => ?_).trans (sum_bij
      (fun (u : (ZMod d)ˣ) _ => x ^ (u : ZMod d).val) (fun u _ => ?_) (fun u _ v _ h => ?_)
      (fun y hy => ?_) (fun u _ => rfl))
    · rw [sum_congr rfl (g := fun _ => x ^ (u : ZMod d).val) fun s hs => by
          rw [(mem_filter.1 hs).2], sum_const, hfib u, nsmul_eq_mul]
    · rw [mem_primitiveRoots hd]
      exact hx'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
    · exact Units.ext (ZMod.val_injective d (hx'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
    · obtain ⟨i, hi, hc, rfl⟩ := hx'.isPrimitiveRoot_iff.1 ((mem_primitiveRoots hd).1 hy)
      refine ⟨ZMod.unitOfCoprime i hc, mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  have hcard : k * d.totient = M.totient := by
    rw [← ZMod.card_units_eq_totient M, ← ZMod.card_units_eq_totient d, ← card_univ,
      ← card_univ, card_eq_sum_card_fiberwise (fun s _ => mem_univ (f s)),
      sum_congr rfl fun u _ => hfib u, sum_const, smul_eq_mul, mul_comm]
  rw [hsum, norm_mul, Complex.norm_natCast, ← hcard, Nat.cast_mul]
  gcongr
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_sum_primitiveRoots_le hd)

/-- The sum of the conjugates of a root of unity is at most the number of conjugates, and at most
a `B`-th of it unless the order of the root divides `(2 * B)!`. -/
theorem norm_conjugateSum_le {M : ℕ} [NeZero M] {x : ℂ} (hx : x ^ M = 1) (B : ℕ) :
    ‖conjugateSum M x‖ ≤ M.totient ∧
      (x ^ (2 * B).factorial ≠ 1 → ‖conjugateSum M x‖ * B ≤ M.totient) := by
  have h := norm_conjugateSum_mul_totient_le hx
  have hd : 0 < orderOf x :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨M, NeZero.pos M, hx⟩).orderOf_pos
  have h1 : (1 : ℝ) ≤ (orderOf x).totient :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.totient_pos.2 hd).ne'
  refine ⟨le_trans (le_mul_of_one_le_right (norm_nonneg _) h1) h, fun hne => le_trans ?_ h⟩
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (not_lt.1 fun hlt => hne ?_)) (norm_nonneg _)
  refine orderOf_dvd_iff_pow_eq_one.1 ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun q j hq hj => ?_)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have h2 : (q ^ j).totient ≤ (orderOf x).totient :=
    Nat.le_of_dvd (Nat.totient_pos.2 hd) (Nat.totient_dvd_of_dvd hj)
  rw [Nat.totient_prime_pow hq hj0] at h2
  refine Nat.dvd_factorial (pow_pos hq.pos j) ?_
  have h3 : q ^ j = q ^ (j - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hj0]
  rw [h3]
  calc q ^ (j - 1) * q ≤ q ^ (j - 1) * (2 * (q - 1)) :=
        Nat.mul_le_mul_left _ (by have := hq.two_le; omega)
    _ ≤ 2 * B := by rw [Nat.mul_left_comm]; omega

/-- An automorphism of `ℂ` raising every `M`-th root of unity to a given unit power. -/
theorem exists_ringEquiv_pow {M : ℕ} [NeZero M] (s : (ZMod M)ˣ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : ℂ, x ^ M = 1 → σ x = x ^ (s : ZMod M).val := by
  have hζ := Complex.isPrimitiveRoot_exp M (NeZero.ne M)
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_apply_eq_of_isPrimitiveRoot (NeZero.pos M) hζ
    (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime s))
  refine ⟨σ, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, hσ, ← pow_mul, ← pow_mul, Nat.mul_comm]

end Canon

end

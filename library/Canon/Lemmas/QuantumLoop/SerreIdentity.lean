/-
The symmetrisation identity behind the Drinfeld–Serre relations.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.LinearCombination

/-!
# The Serre identity

For `v` invertible, `a = v ^ n` and `m = n + 1`, the antisymmetrisation over the permutations of
`y : Fin m → R` of the product of `∏_{p < p'} (v⁻² y p - y p')` with
`∑_s [m, s] ∏_{p < s} (a y p - w) ∏_{p ≥ s} (a w - y p)` vanishes.  After antisymmetrisation
`y (p + 1)` acts as `v² y p`, which reduces the identity to the geometric progression
`y p = v ^ (2 p) t`; there the partial sums over `s` have closed forms.

## Main statements

* `QuantumLoop.sum_qBinomial_geometric_eq_zero`: the identity on a geometric progression.
* `QuantumLoop.sum_sign_serre_eq_zero`: the antisymmetrised identity.
-/

namespace QuantumLoop

open Finset Polynomial QuantumGroup

variable {R : Type*} [CommRing R]

/-- The Serre sum on a geometric progression. -/
theorem sum_qBinomial_geometric_eq_zero (v : Rˣ) (n : ℕ) (t w : R) :
    ∑ s ∈ range (n + 2), qBinomial v (n + 1) s *
      ((∏ p ∈ range s, ((v : R) ^ n * ((v : R) ^ (2 * p) * t) - w)) *
        ∏ p ∈ Ico s (n + 1), ((v : R) ^ n * w - (v : R) ^ (2 * p) * t)) = 0 := by
  set a : ℕ → R := fun p => (v : R) ^ n * ((v : R) ^ (2 * p) * t) - w with ha
  set b : ℕ → R := fun p => (v : R) ^ n * w - (v : R) ^ (2 * p) * t with hb
  suffices h : ∀ k, k ≤ n + 1 → ∑ s ∈ range (k + 1), qBinomial v (n + 1) s *
      ((∏ p ∈ range s, a p) * ∏ p ∈ Ico s (n + 1), b p) =
        ((v ^ (-(k : ℤ)) : Rˣ) : R) * qBinomial v n k *
          ((∏ p ∈ Ico 1 (k + 1), a p) * ∏ p ∈ Ico k (n + 1), b p) by
    rw [h (n + 1) le_rfl, qBinomial_eq_zero_of_lt v n.lt_succ_self]
    simp
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), prod_eq_prod_Ico_succ_bot (a := k) (by omega),
      range_eq_Ico, prod_eq_prod_Ico_succ_bot (a := 0) (b := k + 1) (by omega),
      prod_Ico_succ_top (a := 1) (b := k + 1) (by omega)]
    have key : ((v ^ (-(k : ℤ)) : Rˣ) : R) * qBinomial v n k * b k +
        qBinomial v (n + 1) (k + 1) * a 0 =
          ((v ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) * qBinomial v n (k + 1) * a (k + 1) := by
      have h1 := qBinomial_succ_succ' v n k
      have h2 := qBinomial_succ_succ v n k
      have e1 : (v : R) ^ n * ((v ^ (-(k : ℤ)) : Rˣ) : R) = ((v ^ ((n : ℤ) - k) : Rˣ) : R) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast v n, ← zpow_add,
          sub_eq_add_neg]
      have e2 : (v : R) ^ n * ((v ^ (-((n : ℤ) - k)) : Rˣ) : R) = (v : R) ^ k := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast v n, ← zpow_natCast v k, ← zpow_add,
          show (n : ℤ) + -((n : ℤ) - k) = k by ring]
      have e3 : ((v ^ (-(k : ℤ)) : Rˣ) : R) * (v : R) ^ (2 * k) = (v : R) ^ k := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast v (2 * k), ← zpow_natCast v k, ← zpow_add]
        congr 2
        push_cast
        ring
      have e4 : ((v ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) * (v : R) ^ (2 * (k + 1)) =
          ((v ^ ((k : ℤ) + 1) : Rˣ) : R) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast v (2 * (k + 1)),
          ← zpow_add]
        congr 2
        push_cast
        ring
      have e5 : ((v ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) = ((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) := by
        push_cast
        rfl
      simp only [ha, hb, mul_zero, pow_zero, one_mul] at *
      linear_combination (qBinomial v n k * w) * e1 - (qBinomial v n k * t) * e3 +
        ((v : R) ^ n * t) * h1 - w * h2 + (qBinomial v n k * t) * e2 -
        ((v : R) ^ n * t * qBinomial v n (k + 1)) * e4 + (w * qBinomial v n (k + 1)) * e5
    linear_combination ((∏ p ∈ Ico 1 (k + 1), a p) * ∏ p ∈ Ico (k + 1) (n + 1), b p) * key

section Antisymmetrisation

variable {m : ℕ}

/-- The product of `b y p - y p'` over the pairs `p < p'`. -/
def pairsProduct (b : R) (y : Fin m → R) : R :=
  ∏ x ∈ univ.filter (fun x : Fin m × Fin m => x.1 < x.2), (b * y x.1 - y x.2)

/-- Exchanging two neighbours changes one factor of the product over the pairs. -/
theorem pairsProduct_swap (b : R) (y : Fin m → R) {p p' : Fin m} (hp : (p' : ℕ) = p + 1) :
    pairsProduct b (y ∘ Equiv.swap p p') * (b * y p - y p') =
      pairsProduct b y * (b * y p' - y p) := by
  set P := univ.filter (fun x : Fin m × Fin m => x.1 < x.2)
  have hlt : p < p' := by rw [Fin.lt_def]; omega
  have hmem : (p, p') ∈ P := by simp [P, hlt]
  rw [pairsProduct, pairsProduct, ← mul_prod_erase P _ hmem, ← mul_prod_erase P _ hmem]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [mul_right_comm]
  have hswap : ∀ x ∈ P.erase (p, p'),
      (Equiv.swap p p' x.1, Equiv.swap p p' x.2) ∈ P.erase (p, p') := by
    rintro ⟨x, x'⟩ hx
    simp only [P, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Prod.mk.injEq, Fin.ext_iff,
      Fin.lt_def, Equiv.swap_apply_def] at hx ⊢
    split_ifs <;> omega
  rw [prod_nbij' (fun x => (Equiv.swap p p' x.1, Equiv.swap p p' x.2))
    (fun x => (Equiv.swap p p' x.1, Equiv.swap p p' x.2)) hswap hswap (by simp) (by simp)
    (g := fun x => b * y x.1 - y x.2) (fun x _ => rfl)]
  ring

/-- The antisymmetrisation of a function against the product over the pairs. -/
def altSum (b : R) (f : (Fin m → R) → R) (y : Fin m → R) : R :=
  ∑ π : Equiv.Perm (Fin m), ((Equiv.Perm.sign π : ℤ) : R) * (pairsProduct b (y ∘ π) * f (y ∘ π))

/-- After antisymmetrisation `y p` acts as `b y p'` for neighbours `p`, `p'`, on functions
invariant under their exchange. -/
theorem altSum_neighbour (b : R) (y : Fin m → R) {p p' : Fin m} (hp : (p' : ℕ) = p + 1)
    (h : (Fin m → R) → R) (hh : ∀ z, h (z ∘ Equiv.swap p p') = h z) :
    altSum b (fun z => z p * h z) y = b * altSum b (fun z => z p' * h z) y := by
  have hne : p ≠ p' := fun e => by rw [e] at hp; omega
  rw [← sub_eq_zero, altSum, altSum, mul_sum, ← sum_sub_distrib]
  refine sum_involution (fun π _ => π * Equiv.swap p p') ?_ (fun π _ _ e => ?_) (by simp)
    fun π _ => ?_
  · intro π _
    simp only [Equiv.Perm.coe_mul, ← Function.comp_assoc, hh, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hne, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one]
    have := pairsProduct_swap b (y ∘ π) hp
    simp only [Function.comp_apply] at this
    linear_combination ((Equiv.Perm.sign π : ℤ) : R) * h (y ∘ π) * this
  · exact hne (Equiv.swap_eq_refl_iff.1 (mul_eq_left.1 e))
  · simp [mul_assoc]

/-- Up to a power of `c = b⁻¹`, the antisymmetrised monomial of a set of places is `c` to the sum
of the places times the one of an initial segment. -/
theorem altSum_prod {b c : R} (hbc : b * c = 1) (y : Fin m → R) (S : Finset (Fin m)) :
    c ^ (∑ p ∈ range S.card, p) * altSum b (fun z => ∏ p ∈ S, z p) y =
      c ^ (∑ p ∈ S, (p : ℕ)) *
        altSum b (fun z => ∏ p ∈ univ.filter (fun p : Fin m => (p : ℕ) < S.card), z p) y := by
  induction hN : ∑ p ∈ S, (p : ℕ) using Nat.strong_induction_on generalizing S with
  | _ N ih =>
  subst hN
  by_cases hdown : ∀ p p' : Fin m, (p' : ℕ) = p + 1 → p' ∈ S → p ∈ S
  · have hle : ∀ p ∈ S, ∀ q : Fin m, q ≤ p → q ∈ S := by
      intro p hp
      induction h : (p : ℕ) using Nat.strong_induction_on generalizing p with
      | _ k ihk =>
      intro q hq
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact hp
      · subst h
        rw [Fin.lt_def] at hlt
        exact ihk (p - 1) (by omega) ⟨p - 1, by omega⟩
          (hdown _ _ (by simp only; omega) hp) rfl q (by rw [Fin.le_def]; simp only; omega)
    have hS : S = univ.filter (fun p : Fin m => (p : ℕ) < S.card) := by
      have hc : ∀ k ≤ m, (univ.filter (fun p : Fin m => (p : ℕ) < k)).card = k := fun k hk => by
        have h := card_bij (s := univ.filter (fun p : Fin m => (p : ℕ) < k)) (t := range k)
          (fun p _ => (p : ℕ)) (fun p hp => by simpa using hp)
          (fun p _ q _ e => by simpa [Fin.ext_iff] using e)
          (fun j hj => ⟨⟨j, (mem_range.1 hj).trans_le hk⟩, by simpa using hj, rfl⟩)
        rw [h, card_range]
      refine eq_of_subset_of_card_le (fun p hp => ?_)
        (by rw [hc _ (by simpa using card_le_univ S)])
      simp only [mem_filter, mem_univ, true_and]
      calc (p : ℕ) < (univ.filter (fun q : Fin m => (q : ℕ) < p + 1)).card := by
            rw [hc _ (by omega)]; omega
        _ ≤ S.card := card_le_card fun q hq => hle p hp q (by
            simp at hq; rw [Fin.le_def]; omega)
    have hsum : ∑ p ∈ range S.card, p = ∑ p ∈ S, (p : ℕ) := by
      conv_rhs => rw [hS]
      have hkm : S.card ≤ m := by simpa using card_le_univ S
      refine (sum_bij (s := univ.filter (fun p : Fin m => (p : ℕ) < S.card)) (t := range S.card)
        (fun p _ => (p : ℕ)) (fun p hp => by simpa using hp)
        (fun p _ q _ e => by simpa [Fin.ext_iff] using e) (fun k hk => ?_) (fun _ _ => rfl)).symm
      exact ⟨⟨k, (mem_range.1 hk).trans_le hkm⟩, by simpa using hk, rfl⟩
    rw [hsum]
    congr 2
    funext z
    rw [← hS]
  · push Not at hdown
    obtain ⟨p, p', hp, hp', hnot⟩ := hdown
    set S₀ := S.erase p' with hS₀
    have hp₀ : p ∉ S₀ := fun h => hnot (mem_of_mem_erase h)
    have hS : S = insert p' S₀ := (insert_erase hp').symm
    have hcard : (insert p S₀).card = S.card := by
      rw [card_insert_of_notMem hp₀, hS₀, card_erase_add_one hp']
    have hsum : ∑ x ∈ S, (x : ℕ) = (∑ x ∈ insert p S₀, (x : ℕ)) + 1 := by
      conv_lhs => rw [hS]
      rw [sum_insert (notMem_erase p' S), sum_insert hp₀, hp]
      ring
    have h := ih _ (by omega) (insert p S₀) rfl
    rw [hcard] at h
    have hrel := altSum_neighbour b y hp (fun z => ∏ x ∈ S₀, z x) fun z => by
      refine prod_congr rfl fun x hx => ?_
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun e : x = p => hp₀ (e ▸ hx))
        (ne_of_mem_erase hx)]
    simp only [prod_insert hp₀] at h
    have hp'' : p' ∉ S₀ := notMem_erase p' S
    rw [hrel] at h
    rw [funext fun z : Fin m → R => show ∏ x ∈ S, z x = z p' * ∏ x ∈ S₀, z x by
      rw [← prod_insert hp'', ← hS]]
    rw [hsum, pow_succ]
    linear_combination c * h -
      (c ^ (∑ p ∈ range S.card, p) * altSum b (fun z => z p' * ∏ x ∈ S₀, z x) y) * hbc

/-- A sum of products of affine functions of the places that vanishes on the progression
`c ^ p t` has vanishing antisymmetrisation. -/
theorem altSum_affine_eq_zero {b c : R} (hbc : b * c = 1) {ι : Type*} (s : Finset ι)
    (γ : ι → R) (α β : ι → Fin m → R)
    (h : ∑ i ∈ s, Polynomial.C (γ i) *
      ∏ p, (Polynomial.C (α i p * c ^ (p : ℕ)) * X + Polynomial.C (β i p)) = 0) (y : Fin m → R) :
    altSum b (fun z => ∑ i ∈ s, γ i * ∏ p, (α i p * z p + β i p)) y = 0 := by
  set g : Finset (Fin m) → R := fun S =>
    ∑ i ∈ s, γ i * ((∏ p ∈ S, α i p) * ∏ p ∈ univ \ S, β i p) with hg
  have hexp : altSum b (fun z => ∑ i ∈ s, γ i * ∏ p, (α i p * z p + β i p)) y =
      ∑ S ∈ (univ : Finset (Fin m)).powerset, g S * altSum b (fun z => ∏ p ∈ S, z p) y := by
    simp only [altSum, hg, mul_sum, sum_mul, prod_add, prod_mul_distrib]
    rw [sum_comm]
    refine (sum_congr rfl fun i _ => sum_comm).trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun π _ => sum_congr rfl fun i _ => by ring
  have hk : ∀ k, ∑ S ∈ (univ : Finset (Fin m)).powerset.filter (fun S => S.card = k),
      g S * c ^ (∑ p ∈ S, (p : ℕ)) = 0 := by
    intro k
    have hP : ∑ i ∈ s, Polynomial.C (γ i) *
        ∏ p, (Polynomial.C (α i p * c ^ (p : ℕ)) * X + Polynomial.C (β i p)) =
          ∑ S ∈ (univ : Finset (Fin m)).powerset,
            Polynomial.C (g S * c ^ (∑ p ∈ S, (p : ℕ))) * X ^ S.card := by
      simp only [hg, prod_add, mul_sum, sum_mul, map_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => sum_congr rfl fun i _ => ?_
      simp only [prod_mul_distrib, prod_const, map_mul, map_prod, ← prod_pow_eq_pow_sum, map_pow]
      ring
    have hc := congrArg (fun P => P.coeff k) (hP.symm.trans h)
    simp only [finsetSum_coeff, coeff_zero, coeff_C_mul_X_pow, eq_comm (a := k)] at hc
    rw [sum_filter, hc]
  have key : ∀ S : Finset (Fin m), altSum b (fun z => ∏ p ∈ S, z p) y =
      b ^ (∑ p ∈ range S.card, p) * c ^ (∑ p ∈ S, (p : ℕ)) *
        altSum b (fun z => ∏ p ∈ univ.filter (fun p : Fin m => (p : ℕ) < S.card), z p) y := by
    intro S
    rw [mul_assoc, ← altSum_prod hbc y S, ← mul_assoc, ← mul_pow, hbc, one_pow, one_mul]
  rw [hexp, ← sum_fiberwise_of_maps_to (g := card) (t := range (m + 1))
    (fun S _ => mem_range_succ_iff.2 (by simpa using card_le_univ S))]
  refine sum_eq_zero fun k _ => ?_
  calc ∑ S ∈ (univ : Finset (Fin m)).powerset.filter (fun S => S.card = k),
        g S * altSum b (fun z => ∏ p ∈ S, z p) y
      = ∑ S ∈ (univ : Finset (Fin m)).powerset.filter (fun S => S.card = k),
          g S * c ^ (∑ p ∈ S, (p : ℕ)) * (b ^ (∑ p ∈ range k, p) *
            altSum b (fun z => ∏ p ∈ univ.filter (fun p : Fin m => (p : ℕ) < k), z p) y) :=
        sum_congr rfl fun S hS => by
          rw [key, (mem_filter.1 hS).2]
          ring
    _ = 0 := by rw [← sum_mul, hk, zero_mul]

/-- **The Serre identity.** -/
theorem sum_sign_serre_eq_zero (v : Rˣ) (n : ℕ) (w : R) (y : Fin (n + 1) → R) :
    ∑ π : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign π : ℤ) : R) *
      (pairsProduct (((v⁻¹ : Rˣ) : R) ^ 2) (y ∘ π) * ∑ s ∈ range (n + 2), qBinomial v (n + 1) s *
        ∏ p : Fin (n + 1), if (p : ℕ) < s then (v : R) ^ n * y (π p) - w
          else (v : R) ^ n * w - y (π p)) = 0 := by
  have hbc : ((v⁻¹ : Rˣ) : R) ^ 2 * (v : R) ^ 2 = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  have h := altSum_affine_eq_zero hbc (range (n + 2)) (fun s => qBinomial v (n + 1) s)
    (fun s p => if (p : ℕ) < s then (v : R) ^ n else -1)
    (fun s p => if (p : ℕ) < s then -w else (v : R) ^ n * w) ?_ y
  · refine Eq.trans (sum_congr rfl fun π _ => ?_) h
    congr 2
    refine sum_congr rfl fun s _ => congrArg _ (prod_congr rfl fun p _ => ?_)
    simp only [Function.comp_apply]
    split_ifs <;> ring
  have h0 := sum_qBinomial_geometric_eq_zero (Units.map (Polynomial.C : R →+* R[X]).toMonoidHom v) n
    Polynomial.X (Polynomial.C w)
  refine Eq.trans (sum_congr rfl fun s hs => ?_) h0
  rw [mem_range] at hs
  rw [show qBinomial (Units.map (Polynomial.C : R →+* R[X]).toMonoidHom v) (n + 1) s =
      Polynomial.C (qBinomial v (n + 1) s) from (map_qBinomial v Polynomial.C _ _).symm]
  congr 1
  rw [Fin.prod_univ_eq_prod_range (fun p =>
    Polynomial.C ((if p < s then (v : R) ^ n else -1) * ((v : R) ^ 2) ^ p) * X +
      Polynomial.C (if p < s then -w else (v : R) ^ n * w)) (n + 1),
    ← prod_range_mul_prod_Ico _ (show s ≤ n + 1 by omega)]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    simp [hp, ← pow_mul]
    ring
  · refine prod_congr rfl fun p hp => ?_
    rw [mem_Ico] at hp
    simp [show ¬ p < s by omega, ← pow_mul]
    ring

end Antisymmetrisation

end QuantumLoop

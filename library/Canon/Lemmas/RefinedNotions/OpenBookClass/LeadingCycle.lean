/-
A complex whose arrows have two lengths, beside an exact one.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Complexes with arrows of two lengths

Let the basis of a complex carry degrees, and let its differential `A` lower them by one or by
`1 + s`.  Let `B` be an exact differential on the same basis that has the short arrows of `A`,
except at two generators: it sends the *first* one, `p`, to a multiple of the *last* one, `q`, by a
unit, and the last one to zero.  Then some cycle of `A` is `p` and generators in degrees lower by
multiples of `s`.  Up to boundaries every cycle whose degrees are those of `p` modulo `s` is a
multiple of it, and every cycle in other degrees is a boundary, except in those of `q`.

## Main definitions

* `RefinedNotions.IsStepped A B deg s p q`: such a pair of differentials.
* `RefinedNotions.IsLed deg s p x`: the chain `x` is `p` and generators in such lower degrees.

## Main results

* `RefinedNotions.IsStepped.exists_isLed`: the cycle exists.
* `RefinedNotions.IsStepped.exists_eq_smul_add`: the cycles in the degrees of `p`.
-/

open Finsupp

namespace RefinedNotions

variable {R X Z : Type*} [CommRing R]

/-- The values of a linear map on linear combinations. -/
theorem apply_eq_finsum [Finite X] (T : (X →₀ R) →ₗ[R] (Z →₀ R)) (v : X →₀ R) (z : Z) :
    T v z = ∑ᶠ x, v x * T (single x 1) z := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, Finsupp.add_apply, add_mul, hv, hw]
    exact (finsum_add_distrib (Set.toFinite _) (Set.toFinite _)).symm
  | single x t =>
    rw [finsum_eq_single _ x fun y hy => by rw [single_eq_of_ne hy, zero_mul], single_eq_same,
      ← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Two values agree when their terms do. -/
theorem apply_congr [Finite X] {T T' : (X →₀ R) →ₗ[R] (Z →₀ R)} {v v' : X →₀ R} {z : Z}
    (h : ∀ x, v x * T (single x 1) z = v' x * T' (single x 1) z) : T v z = T' v' z := by
  rw [apply_eq_finsum, apply_eq_finsum, finsum_congr h]

/-- A value is zero when its terms are. -/
theorem apply_eq_zero [Finite X] {T : (X →₀ R) →ₗ[R] (Z →₀ R)} {v : X →₀ R} {z : Z}
    (h : ∀ x, v x ≠ 0 → T (single x 1) z = 0) : T v z = 0 := by
  rw [apply_eq_finsum]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_cases hx : v x = 0
  · rw [hx, zero_mul]
  · rw [h x hx, mul_zero]

/-- The differential `A` lowers the degrees by one or by `1 + s`, and the exact differential `B` has
the short arrows of `A`, except that it sends `p` to a multiple of `q` by a unit and `q` to zero. -/
structure IsStepped (A B : (X →₀ R) →ₗ[R] (X →₀ R)) (deg : X → ℤ) (s : ℤ) (p q : X) : Prop where
  /-- `A` is a differential. -/
  sq : ∀ v, A (A v) = 0
  /-- `B` is exact. -/
  exact' : ∀ v, B v = 0 → ∃ b, B b = v
  /-- The arrows of `A`. -/
  degree : ∀ x x', A (single x 1) x' ≠ 0 → deg x' = deg x - 1 ∨ deg x' = deg x - 1 - s
  /-- The short arrows are those of `B`. -/
  eq_of_degree : ∀ x ≠ q, ∀ x' ≠ q, deg x' = deg x - 1 → B (single x 1) x' = A (single x 1) x'
  /-- It has no other ones. -/
  eq_zero : ∀ x ≠ q, ∀ x' ≠ q, deg x' ≠ deg x - 1 → B (single x 1) x' = 0
  /-- The last generator. -/
  map_last : B (single q 1) = 0
  /-- The first generator. -/
  map_first : ∃ u : Rˣ, B (single p 1) = single q (u : R)
  /-- Their degrees. -/
  degree_last : deg q = deg p + 1

/-- The chain `x` is the generator `p` and others in degrees that are lower by multiples of `s`. -/
def IsLed (deg : X → ℤ) (s : ℤ) (p : X) (x : X →₀ R) : Prop :=
  x p = 1 ∧ ∀ y, y ≠ p → x y ≠ 0 → deg y ≡ deg p [ZMOD s] ∧ deg y < deg p

namespace IsStepped

variable {A B : (X →₀ R) →ₗ[R] (X →₀ R)} {deg : X → ℤ} {s : ℤ} {p q : X}
  (h : IsStepped A B deg s p q)
include h

theorem ne : p ≠ q := fun e => by
  have := h.degree_last
  rw [e] at this
  omega

/-- The first generator has no short arrows. -/
theorem degree_first {x : X} (hx : A (single p 1) x ≠ 0) : deg x = deg p - 1 - s := by
  refine (h.degree p x hx).resolve_left fun hd => hx ?_
  obtain ⟨u, hu⟩ := h.map_first
  have hxq : x ≠ q := fun e => by
    have := h.degree_last
    rw [← e] at this
    omega
  rw [← h.eq_of_degree p h.ne x hxq hd, hu, single_eq_of_ne hxq]

variable [Finite X]

/-- **The leading part of a cycle** in one degree is a multiple of `p` and the part of a
boundary. -/
theorem exists_forall_eq {z : X →₀ R} {e : ℤ} (hz : ∀ x, z x ≠ 0 → deg x = e) (he : e ≠ deg q)
    (hA : ∀ x, deg x = e - 1 → A z x = 0) :
    ∃ (u : R) (b : X →₀ R), (e ≠ deg p → u = 0) ∧ (∀ x, b x ≠ 0 → deg x = e + 1) ∧
      ∀ x, deg x = e → z x = u * single p 1 x + A b x := by
  classical
  obtain ⟨ε, hε⟩ := h.map_first
  -- the exact differential leads to the last generator alone
  have hq : ∀ x, z x ≠ 0 → x ≠ q := fun x hx hxq => he (by rw [← hz x hx, hxq])
  have hB : B z = single q (B z q) := Finsupp.ext fun x => by
    rcases eq_or_ne x q with rfl | hx
    · rw [single_eq_same]
    · rw [single_eq_of_ne hx]
      by_cases hd : deg x = e - 1
      · rw [← hA x hd]
        refine apply_congr fun y => ?_
        by_cases hy : z y = 0
        · rw [hy, zero_mul, zero_mul]
        · rw [h.eq_of_degree y (hq y hy) x hx (by rw [hz y hy, hd])]
      · exact apply_eq_zero fun y hy => h.eq_zero y (hq y hy) x hx (by rwa [hz y hy])
  let t : R := B z q * ↑ε⁻¹
  obtain ⟨b, hb⟩ := h.exact' (z - t • single p 1) (by
    rw [map_sub, map_smul, hε, smul_single, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one, ← hB,
      sub_self])
  let c := b.filter fun x => x ≠ q ∧ deg x = e + 1
  refine ⟨if e = deg p then t else 0, c, fun h0 => if_neg h0, fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hd
    exact hx (filter_apply_neg (fun x => x ≠ q ∧ deg x = e + 1) _ fun h' => hd h'.2)
  · have hxq : x ≠ q := fun e' => he (by rw [← hx, e'])
    have h1 := DFunLike.congr_fun hb x
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    have h2 : B b x = A c x := apply_congr fun y => by
      by_cases hy : y ≠ q ∧ deg y = e + 1
      · rw [show c y = b y from filter_apply_pos (fun x => x ≠ q ∧ deg x = e + 1) _ hy,
          h.eq_of_degree y hy.1 x hxq (by omega)]
      · rw [show c y = 0 from filter_apply_neg (fun x => x ≠ q ∧ deg x = e + 1) _ hy, zero_mul]
        rcases eq_or_ne y q with rfl | hyq
        · rw [h.map_last, Finsupp.zero_apply, mul_zero]
        · rw [h.eq_zero y hyq x hxq fun hd => hy ⟨hyq, by omega⟩, mul_zero]
    rw [← h2, h1]
    split_ifs with h0
    · ring
    · rw [single_eq_of_ne fun e' => h0 (by rw [← hx, e'])]
      ring

/-- **The leading cycle exists.** -/
theorem exists_isLed (hs : 0 < s) : ∃ x, A x = 0 ∧ IsLed deg s p x := by
  classical
  -- more and more steps
  have key : ∀ k : ℕ, ∃ x, IsLed deg s p x ∧
      ∀ y, A x y ≠ 0 → deg y = deg p - 1 - ((k : ℤ) + 1) * s := by
    intro k
    induction k with
    | zero =>
      refine ⟨single p 1, ⟨single_eq_same, fun y hy h0 => absurd (single_eq_of_ne hy) h0⟩,
        fun y hy => ?_⟩
      rw [h.degree_first hy]
      push_cast
      ring
    | succ k ih =>
      obtain ⟨x, hx, hxk⟩ := ih
      have hks : 0 < ((k : ℤ) + 1) * s := mul_pos (by omega) hs
      obtain ⟨u, b, hu, hb, hz⟩ := h.exists_forall_eq hxk
        (by have := h.degree_last; omega) (fun y _ => by rw [h.sq, Finsupp.zero_apply])
      rw [hu (by omega)] at hz
      refine ⟨x - b, ⟨?_, fun y hy hne => ?_⟩, fun y hy => ?_⟩
      · have hbp : b p = 0 := by
          by_contra h0
          have := hb p h0
          omega
        rw [Finsupp.sub_apply, hx.1, hbp, sub_zero]
      · by_cases h0 : b y = 0
        · rw [Finsupp.sub_apply, h0, sub_zero] at hne
          exact hx.2 y hy hne
        · have hd := hb y h0
          refine ⟨Int.modEq_iff_dvd.2 ⟨k + 1, ?_⟩, by omega⟩
          rw [hd]
          ring
      · rw [map_sub, Finsupp.sub_apply] at hy
        by_cases hd : deg y = deg p - 1 - ((k : ℤ) + 1) * s
        · refine absurd ?_ hy
          rw [hz y hd, zero_mul, zero_add, sub_self]
        · have h1 : A x y = 0 := by_contra fun h0 => hd (hxk y h0)
          rw [h1, zero_sub, neg_ne_zero] at hy
          by_contra hd'
          refine hy (apply_eq_zero fun w hw => ?_)
          by_contra h0
          have h2 := h.degree w y h0
          rw [hb w hw] at h2
          push_cast at hd'
          rcases h2 with h2 | h2
          · exact hd (by rw [h2]; ring)
          · exact hd' (by rw [h2]; ring)
  obtain ⟨m, hm⟩ := (Set.finite_range deg).bddBelow
  obtain ⟨k, hk⟩ : ∃ k : ℕ, deg p - 1 - ((k : ℤ) + 1) * s < m := by
    refine ⟨(deg p - m).toNat, ?_⟩
    have h1 : deg p - m ≤ ((deg p - m).toNat : ℤ) := Int.self_le_toNat _
    nlinarith [Int.natCast_nonneg (deg p - m).toNat]
  obtain ⟨x, hx, hxk⟩ := key k
  refine ⟨x, Finsupp.ext fun y => ?_, hx⟩
  by_contra h0
  have h1 := hxk y h0
  have h2 : m ≤ deg y := hm ⟨y, rfl⟩
  omega

/-- **The cycles** in the degrees of `p` modulo `s`, and in all others but those of `q`. -/
theorem exists_eq_smul_add (hs : 0 < s) {x : X →₀ R} (hx : A x = 0) (hxp : IsLed deg s p x) {e : ℤ}
    (he : ¬e ≡ deg q [ZMOD s]) {z : X →₀ R} (hz : A z = 0)
    (hze : ∀ y, z y ≠ 0 → deg y ≡ e [ZMOD s]) :
    ∃ (u : R) (b : X →₀ R), (¬e ≡ deg p [ZMOD s] → u = 0) ∧ z = u • x + A b := by
  classical
  obtain ⟨m, hm⟩ := (Set.finite_range deg).bddBelow
  -- by the highest degree
  have key : ∀ (k : ℕ) (z : X →₀ R), A z = 0 → (∀ y, z y ≠ 0 → deg y ≡ e [ZMOD s]) →
      (∀ y, z y ≠ 0 → deg y < m + k) →
        ∃ (u : R) (b : X →₀ R), (¬e ≡ deg p [ZMOD s] → u = 0) ∧ z = u • x + A b := by
    intro k
    induction k with
    | zero =>
      intro z _ _ hk
      refine ⟨0, 0, fun _ => rfl, Finsupp.ext fun y => ?_⟩
      rw [zero_smul, map_zero, add_zero]
      by_contra h0
      have h1 := hk y h0
      have h2 : m ≤ deg y := hm ⟨y, rfl⟩
      push_cast at h1
      omega
    | succ k ih =>
      intro z hz hze hk
      by_cases hN : (m + k : ℤ) ≡ e [ZMOD s]
      · -- the part of the highest degree
        let z' := z.filter fun y => deg y = m + k
        have hz' : ∀ y, z' y ≠ 0 → deg y = m + k := fun y hy => by
          by_contra hd
          exact hy (filter_apply_neg (fun y => deg y = m + k) _ hd)
        have hzz : ∀ y, deg y = m + k → z' y = z y := fun y hy =>
          filter_apply_pos (fun y => deg y = m + k) _ hy
        have hlow : ∀ y, z y ≠ 0 → deg y ≠ m + k → deg y ≤ m + k - s := fun y hy hd => by
          obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 ((hze y hy).trans hN.symm)
          have h1 := hk y hy
          push_cast at h1
          have h2 : 0 < s * t := by omega
          have h3 : 0 < t := by
            by_contra h4
            nlinarith
          nlinarith
        obtain ⟨u, b, hu, hb, hzb⟩ := h.exists_forall_eq hz' (fun h0 => he (h0 ▸ hN.symm))
          fun y hy => by
            rw [← Finsupp.zero_apply (M := R) (a := y), ← hz]
            refine apply_congr fun w => ?_
            by_cases hw : deg w = m + k
            · rw [hzz w hw]
            · rw [by_contra fun h0 => hw (hz' w h0), zero_mul]
              by_cases h0 : z w = 0
              · rw [h0, zero_mul]
              · have h1 := hlow w h0 hw
                have h2 : A (single w 1) y = 0 := by
                  by_contra h3
                  have := h.degree w y h3
                  omega
                rw [h2, mul_zero]
        have hu' : ¬e ≡ deg p [ZMOD s] → u = 0 := fun h0 => hu fun h1 => h0 (h1 ▸ hN.symm)
        -- what is left
        have hleft : ∀ y, (z - u • x - A b) y ≠ 0 → deg y ≡ e [ZMOD s] ∧ deg y < m + k := by
          intro y hy
          have hux : u * x y ≠ 0 → deg y ≠ m + k → deg y ≡ e [ZMOD s] ∧ deg y < m + k := by
            intro h0 hd
            have h1 : m + k = deg p := by_contra fun h1 => h0 (by rw [hu h1, zero_mul])
            have h2 := hxp.2 y (fun h2 => hd (by rw [h2, h1])) (right_ne_zero_of_mul h0)
            exact ⟨h2.1.trans (h1 ▸ hN), by omega⟩
          have hd : deg y ≠ m + k := fun hd => by
            refine hy ?_
            rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, ← hzz y hd,
              hzb y hd]
            by_cases h0 : u = 0
            · rw [h0]
              ring
            · have h1 : m + k = deg p := by_contra fun h1 => h0 (hu h1)
              rcases eq_or_ne y p with rfl | hyp
              · rw [single_eq_same, hxp.1]
                ring
              · rw [single_eq_of_ne hyp, by_contra fun h2 => absurd (hxp.2 y hyp h2).2 (by omega)]
                ring
          by_cases h1 : z y = 0
          · by_cases h2 : u * x y = 0
            · rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, h1, h2,
                sub_zero, zero_sub, neg_ne_zero] at hy
              by_contra h3
              refine hy (apply_eq_zero fun w hw => ?_)
              by_contra h4
              have h5 := h.degree w y h4
              rw [hb w hw] at h5
              have h6 : deg y = m + k - s := by omega
              refine h3 ⟨?_, by omega⟩
              rw [h6]
              exact (Int.modEq_iff_dvd.2 ⟨1, by ring⟩ : m + k - s ≡ m + k [ZMOD s]).trans hN
            · exact hux h2 hd
          · exact ⟨hze y h1, by have := hlow y h1 hd; omega⟩
        obtain ⟨v, b', hv, hb'⟩ := ih (z - u • x - A b) (by
          rw [map_sub, map_sub, map_smul, hz, hx, h.sq, smul_zero, sub_zero, sub_zero])
          (fun y hy => (hleft y hy).1) fun y hy => (hleft y hy).2
        refine ⟨v + u, b' + b, fun h0 => by rw [hv h0, hu' h0, add_zero], ?_⟩
        rw [add_smul, map_add, ← sub_eq_zero, ← sub_eq_zero.2 hb']
        abel
      · refine ih z hz hze fun y hy => lt_of_le_of_ne ?_ fun h0 => hN (h0 ▸ hze y hy)
        have := hk y hy
        push_cast at this
        omega
  obtain ⟨M, hM⟩ := (Set.finite_range deg).bddAbove
  refine key (M + 1 - m).toNat z hz hze fun y _ => ?_
  have h1 : M + 1 - m ≤ ((M + 1 - m).toNat : ℤ) := Int.self_le_toNat _
  have h2 : deg y ≤ M := hM ⟨y, rfl⟩
  omega

end IsStepped

end RefinedNotions

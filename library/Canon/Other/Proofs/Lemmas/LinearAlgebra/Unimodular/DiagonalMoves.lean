import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Moves between diagonal rational quadratic forms

A diagonal form is recorded by the multiset of its integral entries. The moves are the relations
`⟨a, b⟩ = ⟨a + b, ab(a + b)⟩` and `⟨a⟩ = ⟨ak²⟩`, and the exchange or creation of hyperbolic planes.
They suffice to replace a multiple `p a` of a prime `p`, whose cofactor has prime divisors below
`p`, by `p b` for a small residue `b`, up to entries with prime divisors below `p`.

## Main definitions

* `Canon.DiagonalMove`: one move.
* `Canon.SmoothReplace`: replacement of `p a` by `p b` up to smooth entries.

## Main results

* `Canon.smoothReplace_residue`: `p a` is replaced by `p b` when `b ≡ a k²` modulo `p`.
-/

namespace Canon

open Multiset

/-- One move between diagonal rational forms with integral entries. -/
inductive DiagonalMove : Multiset ℤ → Multiset ℤ → Prop
  | pair {a b : ℤ} (h : a + b ≠ 0) (s : Multiset ℤ) :
      DiagonalMove (a ::ₘ b ::ₘ s) ((a + b) ::ₘ (a * b * (a + b)) ::ₘ s)
  | mulSq {a k : ℤ} (hk : k ≠ 0) (s : Multiset ℤ) : DiagonalMove (a ::ₘ s) (a * k ^ 2 ::ₘ s)
  | divSq {a k : ℤ} (hk : k ≠ 0) (s : Multiset ℤ) : DiagonalMove (a * k ^ 2 ::ₘ s) (a ::ₘ s)
  | unit (s : Multiset ℤ) : DiagonalMove s (1 ::ₘ -1 ::ₘ s)
  | hyperbolic {a : ℤ} (ha : a ≠ 0) (s : Multiset ℤ) :
      DiagonalMove (a ::ₘ -a ::ₘ s) (1 ::ₘ -1 ::ₘ s)
  | expand {a : ℤ} (ha : a ≠ 0) (s : Multiset ℤ) :
      DiagonalMove (1 ::ₘ -1 ::ₘ s) (a ::ₘ -a ::ₘ s)

/-- A sequence of moves. -/
abbrev DiagonalMoves : Multiset ℤ → Multiset ℤ → Prop := Relation.ReflTransGen DiagonalMove

/-- Further entries do not disturb a move. -/
theorem DiagonalMove.add_right {s t : Multiset ℤ} (h : DiagonalMove s t) (r : Multiset ℤ) :
    DiagonalMove (s + r) (t + r) := by
  cases h <;> simp only [cons_add]
  · exact .pair ‹_› _
  · exact .mulSq ‹_› _
  · exact .divSq ‹_› _
  · exact .unit _
  · exact .hyperbolic ‹_› _
  · exact .expand ‹_› _

/-- Further entries do not disturb a sequence of moves. -/
theorem DiagonalMoves.add_right {s t : Multiset ℤ} (h : DiagonalMoves s t) (r : Multiset ℤ) :
    DiagonalMoves (s + r) (t + r) :=
  h.lift (· + r) fun _ _ h => h.add_right r

/-- All entries may be multiplied by one non-zero integer. -/
theorem DiagonalMoves.map_mul {s t : Multiset ℤ} (h : DiagonalMoves s t) {c : ℤ} (hc : c ≠ 0) :
    DiagonalMoves (s.map (c * ·)) (t.map (c * ·)) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    refine ih.trans ?_
    cases h with
    | @pair a b hab r =>
      simp only [map_cons]
      refine (Relation.ReflTransGen.single (DiagonalMove.pair (a := c * a) (b := c * b)
        (by rw [← mul_add]; exact mul_ne_zero hc hab) _)).tail ?_
      have := DiagonalMove.divSq (a := c * (a * b * (a + b))) hc (c * (a + b) ::ₘ r.map (c * ·))
      rw [cons_swap, cons_swap (c * (a * b * (a + b)))] at this
      convert this using 3 <;> ring
    | @mulSq a k hk r =>
      simp only [map_cons, ← mul_assoc]
      exact .single (.mulSq hk _)
    | @divSq a k hk r =>
      simp only [map_cons, ← mul_assoc]
      exact .single (.divSq hk _)
    | unit r =>
      simp only [map_cons, mul_one, mul_neg]
      exact (Relation.ReflTransGen.single (.unit _)).tail (.expand hc _)
    | @hyperbolic a ha r =>
      simp only [map_cons, mul_one, mul_neg]
      exact (Relation.ReflTransGen.single (.hyperbolic (mul_ne_zero hc ha) _)).tail (.expand hc _)
    | @expand a ha r =>
      simp only [map_cons, mul_one, mul_neg]
      exact (Relation.ReflTransGen.single (.hyperbolic hc _)).tail (.expand (mul_ne_zero hc ha) _)

/-- The integer is non-zero and all its prime divisors are less than `p`. -/
def IsSmoothBelow (p : ℕ) (k : ℤ) : Prop := k.natAbs ∈ Nat.smoothNumbers p

/-- A smooth integer is non-zero. -/
theorem IsSmoothBelow.ne_zero {p : ℕ} {k : ℤ} (h : IsSmoothBelow p k) : k ≠ 0 :=
  Int.natAbs_ne_zero.1 (Nat.ne_zero_of_mem_smoothNumbers h)

/-- Products of smooth integers are smooth. -/
theorem IsSmoothBelow.mul {p : ℕ} {a b : ℤ} (ha : IsSmoothBelow p a) (hb : IsSmoothBelow p b) :
    IsSmoothBelow p (a * b) := by
  rw [IsSmoothBelow, Int.natAbs_mul]
  exact Nat.mul_mem_smoothNumbers ha hb

/-- Minus a smooth integer is smooth. -/
theorem IsSmoothBelow.neg {p : ℕ} {a : ℤ} (ha : IsSmoothBelow p a) : IsSmoothBelow p (-a) := by
  rwa [IsSmoothBelow, Int.natAbs_neg]

/-- Non-zero integers less than `p` in absolute value are smooth. -/
theorem isSmoothBelow_of_lt {p : ℕ} {k : ℤ} (h0 : k ≠ 0) (h : |k| < p) : IsSmoothBelow p k :=
  Nat.mem_smoothNumbers_of_lt (Int.natAbs_pos.2 h0)
    (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)

/-- `p a` may be replaced by `p b` at the cost of entries whose prime divisors are below `p`. -/
def SmoothReplace (p : ℕ) (a b : ℤ) : Prop :=
  ∃ S : Multiset ℤ, (∀ x ∈ S, IsSmoothBelow p x) ∧
    DiagonalMoves {(p : ℤ) * a} ((p : ℤ) * b ::ₘ S)

/-- Nothing need be done to keep an entry. -/
theorem SmoothReplace.refl (p : ℕ) (a : ℤ) : SmoothReplace p a a :=
  ⟨0, by simp, .refl⟩

/-- Replacements compose. -/
theorem SmoothReplace.trans {p : ℕ} {a b c : ℤ} (h : SmoothReplace p a b)
    (h' : SmoothReplace p b c) : SmoothReplace p a c := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨T, hT, h'⟩ := h'
  refine ⟨T + S, fun x hx => (Multiset.mem_add.1 hx).elim (hT x) (hS x), h.trans ?_⟩
  simpa [cons_add] using h'.add_right S

/-- A replacement may be multiplied by a smooth integer. -/
theorem SmoothReplace.mul_left {p : ℕ} {a b c : ℤ} (h : SmoothReplace p a b)
    (hc : IsSmoothBelow p c) : SmoothReplace p (c * a) (c * b) := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S.map (c * ·), fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hc.mul (hS y hy)
  · simpa [mul_left_comm c (p : ℤ)] using h.map_mul hc.ne_zero

/-- Congruent smooth cofactors whose difference is `p` times a smooth integer. -/
theorem smoothReplace_of_sub {p : ℕ} (hp : p ≠ 0) {a b l : ℤ} (h : a - b = p * l)
    (ha : IsSmoothBelow p a) (hb : IsSmoothBelow p b) (hl : IsSmoothBelow p l) :
    SmoothReplace p a b := by
  have hp' : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp
  refine ⟨{l, -(a * b * l)}, ?_, ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro x (rfl | rfl)
    exacts [hl, ((ha.mul hb).mul hl).neg]
  have hs : (p : ℤ) * a + -(p * b) = l * p ^ 2 := by linear_combination (p : ℤ) * h
  have hne : (p : ℤ) * a + -(p * b) ≠ 0 := hs ▸ mul_ne_zero hl.ne_zero (pow_ne_zero 2 hp')
  have h2 := DiagonalMove.pair hne ({(p : ℤ) * b} : Multiset ℤ)
  have h3 : (p : ℤ) * a * -(p * b) * (p * a + -(p * b)) = -(a * b * l) * ((p : ℤ) ^ 2) ^ 2 := by
    rw [hs]; ring
  rw [h3, hs] at h2
  refine ((Relation.ReflTransGen.single (DiagonalMove.unit _)).tail
    (DiagonalMove.expand (mul_ne_zero hp' hb.ne_zero) _)).trans ?_
  rw [show ((p : ℤ) * b ::ₘ -((p : ℤ) * b) ::ₘ {(p : ℤ) * a}) =
      (p : ℤ) * a ::ₘ -((p : ℤ) * b) ::ₘ {(p : ℤ) * b} by
    simp only [← Multiset.cons_zero]
    rw [cons_swap ((p : ℤ) * b), cons_swap ((p : ℤ) * b) ((p : ℤ) * a),
      cons_swap (-((p : ℤ) * b))]]
  refine (Relation.ReflTransGen.single h2).trans ?_
  refine ((Relation.ReflTransGen.single (DiagonalMove.divSq hp' _))).trans ?_
  rw [cons_swap]
  refine ((Relation.ReflTransGen.single (DiagonalMove.divSq (pow_ne_zero 2 hp') _))).trans ?_
  rw [show (-(a * b * l) ::ₘ l ::ₘ {(p : ℤ) * b}) = (p : ℤ) * b ::ₘ ({l, -(a * b * l)} :
      Multiset ℤ) by
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
    rw [cons_swap (-(a * b * l)), cons_swap (-(a * b * l)), cons_swap l]]

/-- Every smooth cofactor may be replaced by one less than `p` in absolute value. -/
theorem exists_smoothReplace_lt {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : IsSmoothBelow p a) :
    ∃ b : ℤ, IsSmoothBelow p b ∧ |b| < p ∧ (p : ℤ) ∣ a - b ∧ SmoothReplace p a b := by
  induction hn : a.natAbs using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hlt : |a| < p
    · exact ⟨a, ha, hlt, by simp, .refl p a⟩
    rw [Int.abs_eq_natAbs, not_lt, Nat.cast_le] at hlt
    obtain ⟨q, hq, r, hr⟩ : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a := by
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show a.natAbs ≠ 1 by
        have := hp.two_le; omega)
      exact ⟨q, hq, Int.natCast_dvd.2 hqd⟩
    subst hr
    have hqs : IsSmoothBelow p q :=
      Nat.mem_smoothNumbers_of_dvd ha (by simp [Int.natAbs_mul])
    have hqp : q < p := by
      have := Nat.mem_smoothNumbers'.1 hqs q hq (by simp)
      exact this
    have hrs : IsSmoothBelow p r :=
      Nat.mem_smoothNumbers_of_dvd ha (by simp [Int.natAbs_mul])
    obtain ⟨k, hk, hklt, hkd, hkr⟩ := ih r.natAbs (by
      rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 hrs.ne_zero) hq.one_lt) hrs rfl
    obtain ⟨c, hc, hdiv⟩ : ∃ c, |c| < (p : ℤ) ∧ (p : ℤ) ∣ (q : ℤ) * k - c := by
      refine ⟨(q * k) % p, ?_, Int.dvd_self_sub_emod⟩
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      rw [abs_of_nonneg (Int.emod_nonneg _ hp0.ne')]
      exact Int.emod_lt_of_pos _ hp0
    have hndvd : ∀ x : ℤ, IsSmoothBelow p x → ¬(p : ℤ) ∣ x := fun x hx hd =>
      absurd (Nat.mem_smoothNumbers'.1 hx p hp (Int.natCast_dvd.1 hd)) (lt_irrefl p)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hndvd _ (hqs.mul hk) (by simpa using hdiv)
    have hcs := isSmoothBelow_of_lt hc0 hc
    have hcd : (p : ℤ) ∣ q * r - c := by
      have := dvd_add (hkd.mul_left (q : ℤ)) hdiv
      rwa [mul_sub, sub_add_sub_cancel] at this
    refine ⟨c, hcs, hc, hcd, (hkr.mul_left hqs).trans ?_⟩
    obtain ⟨l, hl⟩ := hdiv
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [mul_zero, sub_eq_zero] at hl
      rw [hl]
      exact .refl p c
    refine smoothReplace_of_sub hp.ne_zero hl (hqs.mul hk) hcs (isSmoothBelow_of_lt hl0 ?_)
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 : (q : ℤ) * |k| ≤ ((p : ℤ) - 1) * (p - 1) :=
      mul_le_mul (by omega) (by omega) (abs_nonneg k) (by omega)
    have h2 : (p : ℤ) * |l| < p * p :=
      calc (p : ℤ) * |l| = |(q : ℤ) * k - c| := by rw [hl, abs_mul, abs_of_pos hp0]
        _ ≤ |(q : ℤ) * k| + |c| := abs_sub _ _
        _ < p * p := by rw [abs_mul, Nat.abs_cast]; nlinarith
    exact lt_of_mul_lt_mul_left h2 hp0.le

/-- `p a` is replaced by `p b` when `b` is a residue of a square multiple of `a`. -/
theorem smoothReplace_residue {p : ℕ} (hp : p.Prime) {a b k : ℤ} (ha : IsSmoothBelow p a)
    (hb0 : b ≠ 0) (hb : |b| < p) (hk0 : k ≠ 0) (hk : |k| < p) (h : (p : ℤ) ∣ a * k ^ 2 - b) :
    SmoothReplace p a b := by
  have hks := isSmoothBelow_of_lt hk0 hk
  have hbs := isSmoothBelow_of_lt hb0 hb
  have hak : IsSmoothBelow p (a * k ^ 2) := ha.mul (by rw [sq]; exact hks.mul hks)
  have hsq : SmoothReplace p a (a * k ^ 2) := ⟨0, by simp, by
    simpa [mul_assoc] using
      Relation.ReflTransGen.single (DiagonalMove.mulSq (a := (p : ℤ) * a) hk0 0)⟩
  obtain ⟨c, hcs, hclt, hcd, hc⟩ := exists_smoothReplace_lt hp hak
  refine (hsq.trans hc).trans ?_
  obtain ⟨l, hl⟩ : (p : ℤ) ∣ c - b := by simpa using dvd_sub h hcd
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [mul_zero, sub_eq_zero] at hl
    rw [hl]
    exact .refl p b
  refine smoothReplace_of_sub hp.ne_zero hl hcs hbs (isSmoothBelow_of_lt hl0 ?_)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (p : ℤ) * |l| < p * 2 :=
    calc (p : ℤ) * |l| = |c - b| := by rw [hl, abs_mul, abs_of_pos hp0]
      _ ≤ |c| + |b| := abs_sub _ _
      _ < p * 2 := by linarith
  exact (lt_of_mul_lt_mul_left h2 hp0.le).trans_le hp2

end Canon

/-
Insertions of Chern characters of the Hodge bundle commute.
-/
import Canon.Lemmas.Combinatorics.SplitProduct
import Canon.Lemmas.TopologicalRecursion.Local.ModeOperators
import Mathlib.Data.Multiset.Fold

/-!
# The order of insertions of Chern characters

A family of series `G c`, indexed by multisets `c` of insertions `p` of `ch (2 p + 1)`, obeys
Mumford's formula at `p` when `G (p ::ₘ c)` is `insertSeries b G p c`, the derivative of the
series in the parameter of the generator `b p • gen (2 p + 1)`, a product of series being split
over `c`.  If the formula holds at one element of every nonzero multiset, then it holds at every
element.  The reason is that the generators commute: the nested generators applied to `1` are the
derivatives of `exp (G / ħ)`, and `G` is recovered from them.

## Main definitions

* `TopologicalRecursion.Local.insertSeries`: Mumford's formula for one insertion.
* `TopologicalRecursion.Local.IsInsertionFamily`: it holds at some element of every multiset.

## Main results

* `TopologicalRecursion.Local.gen_comm`: the generators commute.
* `TopologicalRecursion.Local.IsInsertionFamily.cons_eq`: it holds at every element.
-/

noncomputable section

namespace TopologicalRecursion.Local

open MvPowerSeries SplitProduct
open Multiset (card)

variable {S : Series}

/-- The generator as a quadratic operator. -/
theorem gen_eq_quad (l : ℕ) (F : Series) :
    gen S l F = quad S ((l : ℤ) - 1) (fun i => (-1 : ℂ) ^ i / 2) F := by
  have h2 : ((l : ℤ) - 1) ≠ -2 := by omega
  rw [quad, if_neg h2, add_zero, show ((l : ℤ) - 1 + 1).toNat = l by omega, gen, add_comm]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zpow_natCast, smul_smul]
    congr 1
    ring
  · rw [← neg_one_smul ℂ (qSum _), ← qSum_smul]
    congr 1
    funext d
    rw [if_pos (by omega), show ((l : ℤ) - 1 + 1 + d).toNat = d + l by omega]
    congr 1
    rw [show (-1 : ℤ) - d = -((d : ℤ) + 1) by ring, zpow_neg, zpow_add₀ (by norm_num),
      zpow_natCast, zpow_one, mul_inv, inv_neg_one, ← inv_pow, inv_neg_one]
    have : ((-1 : ℂ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
    linear_combination this

/-- The generators commute. -/
theorem gen_comm {l l' : ℕ} (hl : Odd l) (hl' : Odd l') (F : Series) :
    gen S l (gen S l' F) = gen S l' (gen S l F) := by
  obtain ⟨p, rfl⟩ := hl'
  have hs : ((2 * p + 1 : ℕ) : ℤ) - 1 = 2 * (p : ℤ) := by push_cast; ring
  rw [gen_eq_quad (2 * p + 1) F, gen_eq_quad (2 * p + 1) (gen S l F),
    hs, gen_quad hl (by omega) _ (fun i => ?_), if_neg (fun h => by omega), add_zero,
    show (fun i : ℤ => (-1 : ℂ) ^ (i - (l : ℤ)) / 2 + (-1 : ℂ) ^ i / 2) = fun _ => 0 * 1 from
      funext fun i => ?_, quad_const_mul_coeff, zero_smul, mul_zero, add_zero]
  · rw [zpow_sub₀ (by norm_num), zpow_natCast, hl.neg_one_pow]
    ring
  · congr 1
    rw [zpow_sub₀ (by norm_num), zpow_mul]
    simp [← inv_zpow]

variable (b : ℕ → ℂ)

/-- Mumford's formula for the insertion of `ch (2 p + 1)` into the family `G` at `c`. -/
def insertSeries (G : Multiset ℕ → Series) (p : ℕ) (c : Multiset ℕ) : Series :=
  b p • (-(qSum fun i => dT (i + (2 * p + 1)) (G c)) +
    (1 / 2 : ℂ) • ∑ i ∈ Finset.range (2 * p + 1), (-1 : ℂ) ^ i •
      (hbar * dT i (dT (2 * p - i) (G c)) +
        splitMul (fun e => dT i (G e)) (fun e => dT (2 * p - i) (G e)) c))

/-- Every nonzero multiset has an element at which `G` obeys Mumford's formula. -/
def IsInsertionFamily (G : Multiset ℕ → Series) : Prop :=
  ∀ c : Multiset ℕ, c ≠ 0 → ∃ p ∈ c, G c = insertSeries b G p (c.erase p)

/-- One nested generator. -/
def insertStep (S : Series) (p : ℕ) (F : Series) : Series :=
  b p • gen S (2 * p + 1) F

instance (S : Series) : LeftCommutative (insertStep b S) :=
  ⟨fun p q F => by
    simp only [insertStep, gen_smul, gen_comm (S := S) (l := 2 * p + 1) (l' := 2 * q + 1)
      (by simp) (by simp), smul_comm (b p) (b q)]⟩

/-- The nested generators applied to `1`. -/
def nestedSeries (S : Series) (c : Multiset ℕ) : Series :=
  c.foldr (insertStep b S) 1

/-- A family weighted by the powers of `ħ`. -/
def scaled (f : Multiset ℕ → Series) (c : Multiset ℕ) : Series :=
  hbar ^ card c * f c

theorem dT_hbar_pow_mul (k m : ℕ) (F : Series) : dT k (hbar ^ m * F) = hbar ^ m * dT k F := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, dT_hbar_mul, ih, mul_assoc]

theorem dT_multiset_sum (k : ℕ) (s : Multiset Series) : dT k s.sum = (s.map (dT k)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem qSum_multiset_sum {ι : Type*} (s : Multiset ι) (Y : ι → ℕ → Series) :
    qSum (fun d => (s.map fun x => Y x d).sum) = (s.map fun x => qSum (Y x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [qSum_zero]
  | cons a s ih => simp [qSum_add, ih]

/-- The twisted derivative of a split product. -/
theorem twist_splitMul (k : ℕ) (A W : Multiset ℕ → Series) (c : Multiset ℕ) :
    twist S k (splitMul A W c) =
      splitMul (fun e => hbar * dT k (A e)) W c + splitMul A (fun e => twist S k (W e)) c := by
  simp only [splitMul, twist, dT_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left,
    ← Multiset.sum_map_add, Function.comp_apply]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem scaled_splitMul (f g : Multiset ℕ → Series) (c : Multiset ℕ) :
    splitMul (scaled f) (scaled g) c = hbar ^ card c * splitMul f g c := by
  simp only [splitMul, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  rw [scaled, scaled, ← Multiset.mem_antidiagonal.1 hp, Multiset.card_add, pow_add]
  ring

theorem splitMul_qSum (Y : ℕ → Multiset ℕ → Series) (W : Multiset ℕ → Series) (c : Multiset ℕ) :
    splitMul (fun e => qSum fun d => Y d e) W c = qSum fun d => splitMul (Y d) W c := by
  simp only [splitMul]
  rw [qSum_multiset_sum c.antidiagonal fun p d => Y d p.1 * W p.2]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
  rw [mul_comm, ← qSum_mul_left]
  exact congrArg qSum (funext fun d => mul_comm _ _)

theorem splitMul_smul_left (a : ℂ) (f g : Multiset ℕ → Series) (c : Multiset ℕ) :
    splitMul (fun e => a • f e) g c = a • splitMul f g c := by
  simp only [smul_eq_C_mul, splitMul_const_mul_left]

variable {b} {G : Multiset ℕ → Series}

/-- The derivatives of the nested generators are those of the family, up to the cardinality at
which the insertion at each element is known. -/
theorem twist_nestedSeries {n : ℕ}
    (hn : ∀ p c, card c < n →
      nestedSeries b (G 0) (p ::ₘ c) =
        splitMul (scaled fun e => G (p ::ₘ e)) (nestedSeries b (G 0)) c)
    (k : ℕ) (c : Multiset ℕ) (hc : card c ≤ n) :
    twist (G 0) k (nestedSeries b (G 0) c) =
      splitMul (scaled fun e => dT k (G e)) (nestedSeries b (G 0)) c := by
  induction hm : card c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [nestedSeries, scaled, twist_one]
    · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hc0
      obtain ⟨e, rfl⟩ := Multiset.exists_cons_of_mem hy
      rw [Multiset.card_cons] at hc hm
      rw [hn y e (by omega), twist_splitMul, splitMul_cons]
      conv_rhs => rw [add_comm]
      congr 1
      · refine splitMul_congr (fun x _ => ?_) fun _ _ => rfl
        simp only [scaled, Multiset.card_cons, dT_hbar_pow_mul, pow_succ']
        ring
      · rw [splitMul_congr (g' := splitMul (scaled fun x => dT k (G x)) (nestedSeries b (G 0)))
          (fun _ _ => rfl) fun x hx => ?_]
        · rw [splitMul_left_comm]
          exact splitMul_congr (fun _ _ => rfl) fun x hx =>
            (hn y x (by have := Multiset.card_le_card hx; omega)).symm
        · have := Multiset.card_le_card hx
          exact ih (card x) (by omega) x (by omega) rfl

/-- The nested generators see Mumford's formula. -/
theorem nestedSeries_cons_eq {n : ℕ}
    (hn : ∀ p c, card c < n →
      nestedSeries b (G 0) (p ::ₘ c) =
        splitMul (scaled fun e => G (p ::ₘ e)) (nestedSeries b (G 0)) c)
    (p : ℕ) (c : Multiset ℕ) (hc : card c ≤ n) :
    nestedSeries b (G 0) (p ::ₘ c) =
      splitMul (scaled (insertSeries b G p)) (nestedSeries b (G 0)) c := by
  set W := nestedSeries b (G 0) with hW
  have h1 : ∀ k x, card x ≤ n → twist (G 0) k (W x) =
      splitMul (scaled fun e => dT k (G e)) W x := twist_nestedSeries hn
  have h2 : ∀ i j, twist (G 0) i (twist (G 0) j (W c)) =
      splitMul (scaled fun e => hbar * dT i (dT j (G e)) +
        splitMul (fun x => dT i (G x)) (fun x => dT j (G x)) e) W c := by
    intro i j
    rw [h1 j c hc, twist_splitMul, splitMul_congr (f := scaled fun e => dT j (G e))
      (fun _ _ => rfl) (fun x hx => h1 i x ((Multiset.card_le_card hx).trans hc)),
      ← splitMul_assoc,
      show splitMul (scaled fun e => dT j (G e)) (scaled fun e => dT i (G e)) = fun e =>
        hbar ^ card e * splitMul (fun x => dT i (G x)) (fun x => dT j (G x)) e from
        funext fun e => by rw [scaled_splitMul, splitMul_comm], ← splitMul_add_left]
    refine splitMul_congr (fun x _ => ?_) fun _ _ => rfl
    simp only [scaled, dT_hbar_pow_mul]
    ring
  have h3 : qSum (fun i => twist (G 0) (i + (2 * p + 1)) (W c)) =
      splitMul (scaled fun e => qSum fun i => dT (i + (2 * p + 1)) (G e)) W c := by
    simp only [h1 _ c hc, ← splitMul_qSum]
    exact splitMul_congr (fun x _ => qSum_mul_left _ _) fun _ _ => rfl
  rw [hW, nestedSeries, Multiset.foldr_cons, ← nestedSeries, ← hW, insertStep, gen, h3]
  simp only [show ∀ i, 2 * p + 1 - 1 - i = 2 * p - i from fun i => by omega, h2,
    ← splitMul_smul_left, ← splitMul_finsetSum_left, ← neg_one_smul ℂ (splitMul _ _ _),
    ← splitMul_add_left]
  refine splitMul_congr (fun x _ => ?_) fun _ _ => rfl
  simp only [scaled, insertSeries, mul_smul_comm, mul_add, Finset.mul_sum, mul_neg,
    neg_one_smul]

/-- **Mumford's formula holds at every element**, whatever the order of the insertions. -/
theorem IsInsertionFamily.cons_eq (hG : IsInsertionFamily b G) (p : ℕ) (c : Multiset ℕ) :
    G (p ::ₘ c) = insertSeries b G p c := by
  induction hn : card c using Nat.strong_induction_on generalizing p c with
  | _ n ih =>
    set W := nestedSeries b (G 0) with hW
    have hrec : ∀ m, m ≤ n → ∀ q d, card d < m →
        W (q ::ₘ d) = splitMul (scaled fun e => G (q ::ₘ e)) W d := by
      intro m
      induction m with
      | zero => intro _ q d hd; exact absurd hd (Nat.not_lt_zero _)
      | succ m ihm =>
        intro hm q d hd
        rw [hW, nestedSeries_cons_eq (ihm (by omega)) q d (by omega)]
        refine splitMul_congr (fun x hx => ?_) fun _ _ => rfl
        have := Multiset.card_le_card hx
        rw [scaled, scaled, ih (card x) (by omega) q x rfl]
    obtain ⟨s, hs, hGs⟩ := hG (p ::ₘ c) (Multiset.cons_ne_zero)
    rcases eq_or_ne s p with rfl | hsp
    · rwa [Multiset.erase_cons_head] at hGs
    have hsc : s ∈ c := (Multiset.mem_cons.1 hs).resolve_left hsp
    obtain ⟨e, rfl⟩ := Multiset.exists_cons_of_mem hsc
    rw [hGs, Multiset.cons_swap p s e, Multiset.erase_cons_head]
    rw [Multiset.card_cons] at hn
    have hsym : ∀ q r x, card x < n →
        W (q ::ₘ r ::ₘ x) =
          splitMul (scaled fun y => G (q ::ₘ y)) (splitMul (scaled fun y => G (r ::ₘ y)) W) x +
            splitMul (fun y => scaled (insertSeries b G q) (r ::ₘ y)) W x := by
      intro q r x hx
      rw [hW, nestedSeries_cons_eq (hrec n le_rfl) q (r ::ₘ x) (by simp; omega), splitMul_cons]
      congr 1
      refine splitMul_congr (fun y hy => ?_) fun y hy => ?_
      · have := Multiset.card_le_card hy
        rw [scaled, scaled, ih (card y) (by omega) q y rfl]
      · have := Multiset.card_le_card hy
        exact hrec n le_rfl r y (by omega)
    have hD : ∀ x, card x ≤ card e →
        (fun y => scaled (insertSeries b G s) (p ::ₘ y) -
          scaled (insertSeries b G p) (s ::ₘ y)) x = 0 := by
      refine eq_zero_of_splitMul_eq_zero (g := W) (by simp [hW, nestedSeries]) fun x hx => ?_
      rw [splitMul_sub_left, sub_eq_zero]
      have h := congrArg W (Multiset.cons_swap s p x)
      rw [hsym s p x (by omega), hsym p s x (by omega), splitMul_left_comm] at h
      exact add_left_cancel h
    have h := hD e le_rfl
    simp only [scaled, Multiset.card_cons, ← mul_sub] at h
    refine sub_eq_zero.1 ?_
    have hz : ∀ m (F : Series), hbar ^ m * F = 0 → F = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        intro F hF
        exact eq_zero_of_X_mul_eq_zero (v := genusVar) (ihm (hbar * F) (by
          rw [← mul_assoc, ← pow_succ]; exact hF))
    exact hz _ _ h

end TopologicalRecursion.Local

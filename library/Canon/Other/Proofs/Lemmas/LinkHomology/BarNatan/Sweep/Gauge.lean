import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition
import Mathlib.Data.ZMod.Basic

/-!
# The sign of a state under switching the crossings of an arc

The `1`-smoothed crossings of a state, ordered, orient its summand of the bracket. When the
crossings of `arc` are switched the state keeps its `1`-smoothed crossings off the arc and has the
complementary ones on it; this compares the two orientations, with a sign besides for each
`1`-smoothed crossing at an odd place of the arc. The result does not depend on how the crossings
are numbered on either side, up to a sign for the arc alone, and is unchanged when the `1` moves
to the next crossing along the arc.

## Main definitions

* `LinkHomology.switchGauge`.

## Main results

* `LinkHomology.inversionsOn_add_switchGauge`: renumbering;
* `LinkHomology.switchGauge_swap`: the next crossing along the arc.
-/

namespace Canon.LinkHomology

open Finset

/-- The part of an ordered pair of crossings `x < y` in the gauge: `a` and `c` say whether they
are switched, `s` and `t` whether they are `1`-smoothed, and `p` whether they are numbered the
other way round after switching. -/
def pairGauge (a s c t p : Bool) : Bool :=
  match a, s, c, t with
  | true, false, true, true => true
  | true, true, false, true => true
  | false, true, false, true => p
  | true, false, true, false => p
  | false, true, true, false => p
  | true, false, false, true => !p
  | _, _, _, _ => false

/-- An indicator modulo two. -/
def bit (b : Bool) : ZMod 2 :=
  if b then 1 else 0

variable {n n' m m' : ℕ}

/-- The term of an ordered pair, zero unless `x < y`. -/
def pairTerm (π : Fin n → Fin n') (arc B : Finset (Fin n)) (x y : Fin n) : ZMod 2 :=
  if x < y then bit (pairGauge (decide (x ∈ arc)) (decide (x ∈ B)) (decide (y ∈ arc))
    (decide (y ∈ B)) (decide (π y < π x))) else 0

/-- The parity by which the orientation of a state differs from that of the state with the
crossings of `arc` switched, numbered by `π`, the odd `1`-smoothed crossings of `arc` counted. -/
def switchGauge (π : Fin n → Fin n') (arc : Finset (Fin n)) (odd : Fin n → Bool)
    (B : Finset (Fin n)) : ZMod 2 :=
  ∑ x, ∑ y, pairTerm π arc B x y + ∑ x, bit (decide (x ∈ arc) && decide (x ∈ B) && odd x)

/-- A sum over pairs is one over the pairs in increasing order. -/
theorem sum_pairs_eq_lt {M : Type*} [AddCommMonoid M] (h : Fin n → Fin n → M)
    (h0 : ∀ x, h x x = 0) :
    ∑ x, ∑ y, h x y = ∑ x, ∑ y, if x < y then h x y + h y x else 0 := by
  have hsplit : ∀ x y, h x y = (if x < y then h x y else 0) + if y < x then h x y else 0 := by
    intro x y
    rcases lt_trichotomy x y with e | rfl | e
    · simp [e, e.not_gt]
    · simp [h0]
    · simp [e, e.not_gt]
  calc ∑ x, ∑ y, h x y
      = ∑ x, ∑ y, ((if x < y then h x y else 0) + if y < x then h x y else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hsplit x y
    _ = (∑ x, ∑ y, if x < y then h x y else 0) + ∑ x, ∑ y, if x < y then h y x else 0 := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ = ∑ x, ∑ y, if x < y then h x y + h y x else 0 := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

theorem inversionsOn_eq_sum (e : Fin n → Fin n') (B : Finset (Fin n)) :
    (inversionsOn e B : ZMod 2) = ∑ x, ∑ y,
      if x < y then bit (decide (x ∈ B) && decide (y ∈ B) && decide (e y < e x)) else 0 := by
  rw [inversionsOn, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ B) fun x _ hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ B) fun y _ hy => ?_]
    · refine Finset.sum_congr rfl fun y hy => ?_
      by_cases h : x < y <;> by_cases h' : e y < e x <;> simp [h, h', hx, hy, bit]
    · simp [hy, bit]
  · simp [hx, bit]

private theorem pairGauge_renumber (a s c t p q r : Bool) :
    bit (pairGauge a s c t p) + (if q then bit (pairGauge c t a s (!r))
        else bit (pairGauge a s c t r)) +
      bit (s && t && q) + bit ((a != s) && (c != t) && (r != p)) = bit (a && c && q) := by
  revert a s c t p q r
  decide

/-- Renumbering both sides changes the gauge by the signs of the two renumberings, up to the
sign of the arc. -/
theorem inversionsOn_add_switchGauge (π : Fin n → Fin n') (arc : Finset (Fin n))
    (odd : Fin n → Bool) (σ : Fin n ≃ Fin m) (σ' : Fin n' → Fin m') (ρ : Fin m → Fin m')
    (hπ : Function.Injective π) (hσ' : Function.Injective σ') (hρ : ∀ x, ρ (σ x) = σ' (π x))
    (B : Finset (Fin n)) :
    switchGauge π arc odd B + switchGauge ρ (arc.map σ.toEmbedding) (odd ∘ σ.symm)
        (B.map σ.toEmbedding) + inversionsOn σ B + inversionsOn σ' ((symmDiff B arc).image π) =
      inversionsOn σ arc := by
  classical
  set U := symmDiff B arc with hU
  have h₁ : ∑ u, ∑ v, pairTerm ρ (arc.map σ.toEmbedding) (B.map σ.toEmbedding) u v =
      ∑ x, ∑ y, if x < y then
        (if σ y < σ x then bit (pairGauge (decide (y ∈ arc)) (decide (y ∈ B)) (decide (x ∈ arc))
            (decide (x ∈ B)) (!decide (σ' (π y) < σ' (π x))))
        else bit (pairGauge (decide (x ∈ arc)) (decide (x ∈ B)) (decide (y ∈ arc))
            (decide (y ∈ B)) (decide (σ' (π y) < σ' (π x))))) else 0 := by
    rw [← σ.sum_comp]
    refine (Finset.sum_congr rfl fun x _ => (σ.sum_comp _).symm).trans ?_
    rw [sum_pairs_eq_lt _ fun x => by simp [pairTerm]]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    swap
    · simp [hxy]
    have hne : σ' (π x) ≠ σ' (π y) := fun e => hxy.ne (hπ (hσ' e))
    rcases lt_or_gt_of_ne (σ.injective.ne hxy.ne) with h | h
    · simp [pairTerm, hxy, h, h.not_gt, hρ]
    · have : decide (σ' (π x) < σ' (π y)) = !decide (σ' (π y) < σ' (π x)) := by
        rcases lt_or_gt_of_ne hne with e | e <;> simp [e, e.not_gt]
      simp [pairTerm, hxy, h, h.not_gt, hρ, this]
  have h₂ : (inversionsOn σ' (U.image π) : ZMod 2) = ∑ x, ∑ y, if x < y then
      bit (((decide (x ∈ arc)) != (decide (x ∈ B))) && ((decide (y ∈ arc)) != (decide (y ∈ B))) &&
        ((decide (σ' (π y) < σ' (π x))) != (decide (π y < π x)))) else 0 := by
    have e : (inversionsOn σ' (U.image π) : ZMod 2) = ∑ x ∈ U, ∑ y ∈ U,
        if π x < π y ∧ σ' (π y) < σ' (π x) then (1 : ZMod 2) else 0 := by
      simp [inversionsOn, Finset.sum_image fun _ _ _ _ h => hπ h]
    have hmem : ∀ x, decide (x ∈ U) = ((decide (x ∈ arc)) != (decide (x ∈ B))) := fun x => by
      by_cases ha : x ∈ arc <;> by_cases hb : x ∈ B <;> simp [hU, Finset.mem_symmDiff, ha, hb]
    have e' : (inversionsOn σ' (U.image π) : ZMod 2) = ∑ x, ∑ y,
        if x ∈ U ∧ y ∈ U ∧ π x < π y ∧ σ' (π y) < σ' (π x) then (1 : ZMod 2) else 0 := by
      rw [e, ← Finset.sum_subset (Finset.subset_univ U) fun x _ hx => by simp [hx]]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset (Finset.subset_univ U) fun y _ hy => by simp [hy]]
      exact Finset.sum_congr rfl fun y hy => by simp [hx, hy]
    rw [e', sum_pairs_eq_lt _ fun x => by simp]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    swap
    · simp [hxy]
    rw [← hmem, ← hmem]
    rcases lt_or_gt_of_ne (hπ.ne hxy.ne) with h | h <;>
      rcases lt_or_gt_of_ne (hσ'.ne (hπ.ne hxy.ne)) with h' | h' <;>
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
      simp [hxy, h, h.not_gt, h', h'.not_gt, hx, hy, bit]
  have h₃ : ∑ u, bit (decide (u ∈ arc.map σ.toEmbedding) && decide (u ∈ B.map σ.toEmbedding) &&
      (odd ∘ σ.symm) u) = ∑ x, bit (decide (x ∈ arc) && decide (x ∈ B) && odd x) := by
    rw [← σ.sum_comp]
    simp
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [switchGauge, switchGauge, h₁, h₂, h₃, inversionsOn_eq_sum σ B, inversionsOn_eq_sum σ arc]
  have key : ∀ a b c o d : ZMod 2, a + o + (b + o) + c + d = a + b + c + d := fun a b c o d => by
    linear_combination h2 o
  rw [key]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x < y
  swap
  · simp [pairTerm, hxy]
  simp only [pairTerm, if_pos hxy]
  have := pairGauge_renumber (decide (x ∈ arc)) (decide (x ∈ B)) (decide (y ∈ arc))
    (decide (y ∈ B)) (decide (π y < π x)) (decide (σ y < σ x)) (decide (σ' (π y) < σ' (π x)))
  simpa using this

/-- The gauge is kept when the `1` moves to another crossing of the arc at a place of the other
parity, if no crossing separates the two in either numbering. -/
theorem switchGauge_swap (π : Fin n → Fin n') (arc : Finset (Fin n)) (odd : Fin n → Bool)
    {a b : Fin n} (hab : a < b) (ha : a ∈ arc) (hb : b ∈ arc) (hodd : odd a ≠ odd b)
    (hsep : ∀ z, z ≠ a → z ≠ b → (z < a ↔ z < b) ∧ (π z < π a ↔ π z < π b) ∧
      (π a < π z ↔ π b < π z))
    {B : Finset (Fin n)} (haB : a ∈ B) (hbB : b ∉ B) :
    switchGauge π arc odd (insert b (B.erase a)) = switchGauge π arc odd B := by
  classical
  set e := Equiv.swap a b
  have hea : e a = b := Equiv.swap_apply_left a b
  have heb : e b = a := Equiv.swap_apply_right a b
  have he : ∀ {x}, x ≠ a → x ≠ b → e x = x := fun h h' => Equiv.swap_apply_of_ne_of_ne h h'
  have harc : ∀ x, e x ∈ arc ↔ x ∈ arc := fun x => by
    by_cases h : x = a
    · simp [h, hea, ha, hb]
    by_cases h' : x = b
    · simp [h', heb, ha, hb]
    rw [he h h']
  have hmem : ∀ x, e x ∈ insert b (B.erase a) ↔ x ∈ B := fun x => by
    by_cases h : x = a
    · simp [h, hea, haB]
    by_cases h' : x = b
    · simp [h', heb, hbB, hab.ne]
    simp [he h h', h, h']
  have hgt : ∀ z, z ≠ a → z ≠ b → (a < z ↔ b < z) := fun z h h' => by
    have := (hsep z h h').1
    rcases lt_or_gt_of_ne h with e₁ | e₁ <;> rcases lt_or_gt_of_ne h' with e₂ | e₂ <;>
      simp_all [lt_asymm]
  have hterm : ∀ x y, pairTerm π arc (insert b (B.erase a)) (e x) (e y) =
      pairTerm π arc B x y + if x = b ∧ y = a then 1 else 0 := by
    intro x y
    simp only [pairTerm, harc, hmem]
    by_cases hxa : x = a
    · subst hxa
      by_cases hya : y = x
      · subst hya; simp [hea, hab.ne]
      by_cases hyb : y = b
      · subst hyb; simp [hea, heb, hab, hab.not_gt, hab.ne, ha, hb, haB, hbB, pairGauge, bit]
      · simp [hea, he hya hyb, hab.ne, hgt y hya hyb, (hsep y hya hyb).2.1]
    by_cases hxb : x = b
    · subst hxb
      by_cases hya : y = a
      · subst hya; simp [hea, heb, hab, hab.not_gt, ha, hb, haB, hbB, pairGauge, bit]
      by_cases hyb : y = x
      · subst hyb; simp [heb, hab.ne']
      · simp [heb, he hya hyb, hya, hgt y hya hyb, (hsep y hya hyb).2.1]
    obtain ⟨h₁, -, h₃⟩ := hsep x hxa hxb
    by_cases hya : y = a
    · subst hya; simp [hea, he hxa hxb, hxb, h₁, h₃]
    by_cases hyb : y = b
    · subst hyb; simp [heb, he hxa hxb, hxb, h₁, h₃]
    · simp [he hxa hxb, he hya hyb, hxb]
  have hodd' : ∑ x, bit (decide (x ∈ arc) && decide (x ∈ insert b (B.erase a)) && odd x) =
      (∑ x, bit (decide (x ∈ arc) && decide (x ∈ B) && odd x)) + 1 := by
    have h : ∀ x, bit (decide (x ∈ arc) && decide (x ∈ insert b (B.erase a)) && odd x) =
        bit (decide (x ∈ arc) && decide (x ∈ B) && odd x) +
          ((if x = a then bit (odd a) else 0) + if x = b then bit (odd b) else 0) := by
      intro x
      by_cases h : x = a
      · subst h
        have h2 : ∀ z : Bool, (0 : ZMod 2) = bit z + bit z := by decide
        simpa [hab.ne, ha, haB, bit] using h2 (odd x)
      by_cases h' : x = b
      · subst h'
        simp [hab.ne', hb, hbB, bit]
      simp [h, h']
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
    have h1 : ∀ y z : Bool, y ≠ z → bit y + bit z = 1 := by decide
    rw [h1 _ _ hodd]
  have hsum : ∑ x, ∑ y, pairTerm π arc (insert b (B.erase a)) x y =
      ∑ x, ∑ y, (pairTerm π arc B x y + if x = b ∧ y = a then 1 else 0) :=
    (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun x _ =>
      (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun y _ => hterm x y))
  have hδ : ∑ x : Fin n, ∑ y : Fin n, (if x = b ∧ y = a then (1 : ZMod 2) else 0) = 1 := by
    simp [ite_and]
  rw [switchGauge, switchGauge, hodd', hsum]
  simp only [Finset.sum_add_distrib, hδ]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  linear_combination h2

end Canon.LinkHomology

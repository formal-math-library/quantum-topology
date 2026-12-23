/-
Cocycles of degree two on the small tuples of a set.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cocycles of degree two on small tuples

A property `N` of finite sets of points that passes to subsets says which tuples are small: lying
in a member of a cover, or having all distances less than a bound.  A two-cochain on tuples that
satisfies the cocycle identity on small quadruples can be changed by a coboundary to one that
vanishes on small triples with a repetition, and it is then alternating on them.  Modulo two such
a cochain lifts to an integral cocycle on any region without small quadruples of distinct points.

## Main results

* `CechDeRham.exists_sub_coboundary_normalised`: the normalisation.
* `CechDeRham.apply_swap_left`, `CechDeRham.apply_swap_right`: the alternation.
* `CechDeRham.exists_int_lift_of_no_quadruple`: the lift.
-/

namespace CechDeRham

variable {X G : Type*} [AddCommGroup G] {N : Set X → Prop}

/-- The cocycle identity on small quadruples, for a two-cochain. -/
def IsSmallCocycle (N : Set X → Prop) (x : (Fin 3 → X) → G) : Prop :=
  ∀ a b c d, N {a, b, c, d} → x ![b, c, d] - x ![a, c, d] + x ![a, b, d] - x ![a, b, c] = 0

/-- A two-cochain vanishes on the small triples with a repeated entry. -/
def IsNormalised (N : Set X → Prop) (x : (Fin 3 → X) → G) : Prop :=
  ∀ a b, N {a, b} → x ![a, a, b] = 0 ∧ x ![a, b, b] = 0 ∧ x ![a, b, a] = 0

/-- A small cocycle differs by a coboundary from one that vanishes on the small triples with a
repeated entry. -/
theorem exists_sub_coboundary_normalised [LinearOrder X] (hN : ∀ ⦃A B⦄, A ⊆ B → N B → N A)
    {x : (Fin 3 → X) → G} (hx : IsSmallCocycle N x) :
    ∃ y : (Fin 2 → X) → G,
      IsNormalised N fun v => x v - (y ![v 1, v 2] - y ![v 0, v 2] + y ![v 0, v 1]) := by
  refine ⟨fun w => if w 0 < w 1 then x ![w 0, w 1, w 0] + x ![w 0, w 0, w 0]
    else if w 0 = w 1 then x ![w 0, w 0, w 0] else 0, fun a b hab => ?_⟩
  have hsub : ∀ c d e f : X, ({c, d, e, f} : Set X) ⊆ {a, b} → N {c, d, e, f} :=
    fun c d e f h => hN h hab
  have h1 : x ![a, a, b] = x ![a, a, a] := by
    linear_combination (norm := abel) hx a a a b (hsub a a a b (by grind))
  have h2 : x ![a, b, b] = x ![b, b, b] := by
    linear_combination (norm := abel) -hx a b b b (hsub a b b b (by grind))
  have h3 : x ![a, b, a] = x ![b, a, b] - x ![a, a, a] + x ![b, b, b] := by
    linear_combination (norm := abel) -hx a b a b (hsub a b a b (by grind)) - h1 + h2
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, h.not_gt, h.ne', h1, h2]
  · simp
  · simp [h, h.not_gt, h.ne', h1, h2, h3]
    abel

/-- A normalised small cocycle changes sign when the first two entries are exchanged. -/
theorem apply_swap_left (hN : ∀ ⦃A B⦄, A ⊆ B → N B → N A) {x : (Fin 3 → X) → G}
    (hx : IsSmallCocycle N x) (hn : IsNormalised N x) {a b c : X} (h : N {a, b, c}) :
    x ![b, a, c] = -x ![a, b, c] := by
  linear_combination (norm := abel) hx a b a c (hN (by grind) h) +
    (hn a c (hN (by grind) h)).1 + (hn a b (hN (by grind) h)).2.2

/-- A normalised small cocycle changes sign when the last two entries are exchanged. -/
theorem apply_swap_right (hN : ∀ ⦃A B⦄, A ⊆ B → N B → N A) {x : (Fin 3 → X) → G}
    (hx : IsSmallCocycle N x) (hn : IsNormalised N x) {a b c : X} (h : N {a, b, c}) :
    x ![a, c, b] = -x ![a, b, c] := by
  linear_combination (norm := abel) -hx a b c b (hN (by grind) h) +
    (hn b c (hN (by grind) h)).2.2 + (hn a b (hN (by grind) h)).2.1

/-- The sign of the order of two points. -/
def orderSign [LinearOrder X] (a b : X) : ℤ := if a < b then 1 else -1

/-- The integral cochain of a cochain modulo two: the representative zero or one with the sign of
the order of the entries. -/
def signedLift [LinearOrder X] (ε : (Fin 3 → X) → ZMod 2) (v : Fin 3 → X) : ℤ :=
  orderSign (v 0) (v 1) * orderSign (v 1) (v 2) * orderSign (v 0) (v 2) * ((ε v).val : ℤ)

/-- Exchanging two distinct points changes the sign of their order. -/
theorem orderSign_swap [LinearOrder X] {a b : X} (h : a ≠ b) :
    orderSign b a = -orderSign a b := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [orderSign, h, h.not_gt]

/-- The lift has the given residues modulo two. -/
theorem signedLift_cast [LinearOrder X] (ε : (Fin 3 → X) → ZMod 2) (v : Fin 3 → X) :
    ((signedLift ε v : ℤ) : ZMod 2) = ε v := by
  have hs : ∀ a b : X, ((orderSign a b : ℤ) : ZMod 2) = 1 := fun a b => by
    unfold orderSign
    split_ifs <;> decide
  simp [signedLift, hs]

/-- **Lift of a normalised cocycle modulo two** over a region with no small quadruples of
distinct points: an integral cocycle there, alternating and normalised, of the same residues. -/
theorem exists_int_lift_of_no_quadruple [LinearOrder X] (hN : ∀ ⦃A B⦄, A ⊆ B → N B → N A)
    {ε : (Fin 3 → X) → ZMod 2} (hε : IsSmallCocycle N ε) (hn : IsNormalised N ε)
    (h4 : ∀ a b c d, N {a, b, c, d} → a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    ∃ n : (Fin 3 → X) → ℤ, (∀ v, ((n v : ℤ) : ZMod 2) = ε v) ∧ IsSmallCocycle N n ∧
      IsNormalised N n := by
  set n := signedLift ε with hndef
  have hnorm : IsNormalised N n := fun a b hab => by
    simp [hndef, signedLift, hn a b hab]
  have hleft : ∀ a b c, N {a, b, c} → n ![b, a, c] = -n ![a, b, c] := fun a b c h => by
    rcases eq_or_ne a b with rfl | hne
    · simp [hndef, signedLift, (hn a c (hN (by grind) h)).1]
    · have he : ε ![b, a, c] = ε ![a, b, c] := by
        rw [apply_swap_left hN hε hn h, ZMod.neg_eq_self_mod_two]
      simp only [hndef, signedLift, he, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, orderSign_swap hne]
      ring
  have hright : ∀ a b c, N {a, b, c} → n ![a, c, b] = -n ![a, b, c] := fun a b c h => by
    rcases eq_or_ne b c with rfl | hne
    · simp [hndef, signedLift, (hn a b (hN (by grind) h)).2.1]
    · have he : ε ![a, c, b] = ε ![a, b, c] := by
        rw [apply_swap_right hN hε hn h, ZMod.neg_eq_self_mod_two]
      simp only [hndef, signedLift, he, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, orderSign_swap hne]
      ring
  refine ⟨n, signedLift_cast ε, fun a b c d h => ?_, hnorm⟩
  rcases h4 a b c d h with rfl | rfl | rfl | rfl | rfl | rfl
  · linear_combination (hnorm a d (hN (by grind) h)).1 - (hnorm a c (hN (by grind) h)).1
  · linear_combination hleft a b d (hN (by grind) h) - (hnorm a d (hN (by grind) h)).1 -
      (hnorm a b (hN (by grind) h)).2.2
  · linear_combination hright b a c (hN (by grind) h) + hleft a b c (hN (by grind) h) * (-1) -
      (hnorm a c (hN (by grind) h)).2.2 + (hnorm a b (hN (by grind) h)).2.2
  · linear_combination (hnorm b d (hN (by grind) h)).1 - (hnorm a b (hN (by grind) h)).2.1
  · linear_combination (hnorm b c (hN (by grind) h)).2.2 - hright a b c (hN (by grind) h) +
      (hnorm a b (hN (by grind) h)).2.1
  · linear_combination (hnorm b c (hN (by grind) h)).2.1 - (hnorm a c (hN (by grind) h)).2.1

end CechDeRham

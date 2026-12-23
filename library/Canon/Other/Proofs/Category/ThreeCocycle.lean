import Canon.Other.Proofs.Category.ThreeCocycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Three-cocycles of a group

Coboundaries of two-cochains, cohomologous three-cocycles and the three-cocycles of a cyclic group
given by a root of unity.
-/

namespace Canon

namespace ThreeCocycle

variable {G : Type*} [Monoid G] {A : Type*} [CommGroup A]

theorem apply_one_middle (ω : ThreeCocycle G A) (g h : G) :
    ω g 1 h = ω g 1 1 * ω 1 1 h := by
  have e := ω.isThreeCocycle g 1 1 h
  simp only [mul_one, one_mul, mul_comm (ω g 1 1) (ω g 1 h), mul_assoc] at e
  exact mul_left_cancel e

theorem isThreeCocycle_coboundary (μ : G → G → A) :
    IsThreeCocycle fun g h l => μ g (h * l) * μ h l / (μ (g * h) l * μ g h) := by
  intro a b c d
  simp only [div_mul_div_comm]
  rw [div_eq_div_iff_mul_eq_mul]
  simp only [mul_assoc a b c, mul_assoc b c d]
  simp [mul_comm, mul_left_comm]

/-- The coboundary of a two-cochain `μ`:
`(g, h, l) ↦ μ (g, hl) μ (h, l) / (μ (gh, l) μ (g, h))`.

-/
def coboundary (μ : G → G → A) : ThreeCocycle G A where
  toFun g h l := μ g (h * l) * μ h l / (μ (g * h) l * μ g h)
  isThreeCocycle' := isThreeCocycle_coboundary μ

@[simp]
theorem coboundary_apply (μ : G → G → A) (g h l : G) :
    coboundary μ g h l = μ g (h * l) * μ h l / (μ (g * h) l * μ g h) :=
  rfl

/-- Two cocycles are cohomologous if they differ by the coboundary of a two-cochain.

-/
def Cohomologous (ω ω' : ThreeCocycle G A) : Prop :=
  ∃ μ : G → G → A, ω = ω' * coboundary μ

theorem isThreeCocycle_cyclic {M : Type*} [CommMonoid M] (n : ℕ) [NeZero n]
    (ζ : rootsOfUnity n M) :
    IsThreeCocycle fun i j l : Multiplicative (ZMod n) =>
      (ζ : Mˣ) ^ (i.toAdd.val * ((j.toAdd.val + l.toAdd.val) / n)) := by
  intro a b c d
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hζ : (ζ : Mˣ) ^ n = 1 := ζ.prop
  simp only [toAdd_mul, ← pow_add, ZMod.val_add]
  generalize a.toAdd.val = i
  generalize hb : b.toAdd.val = j
  generalize hc : c.toAdd.val = p
  generalize hd : d.toAdd.val = q
  have hj : j < n := hb ▸ ZMod.val_lt _
  have hp : p < n := hc ▸ ZMod.val_lt _
  have hq : q < n := hd ▸ ZMod.val_lt _
  have key : (p + q) / n + (j + (p + q) % n) / n = (j + p) / n + ((j + p) % n + q) / n := by
    have e1 : (j + p + q) / n = (p + q) / n + (j + (p + q) % n) / n := by
      conv_lhs => rw [add_assoc, ← Nat.mod_add_div (p + q) n, ← add_assoc,
        Nat.add_mul_div_left _ _ hn]
      ring
    have e2 : (j + p + q) / n = (j + p) / n + ((j + p) % n + q) / n := by
      conv_lhs => rw [← Nat.mod_add_div (j + p) n, add_right_comm,
        Nat.add_mul_div_left _ _ hn]
      ring
    omega
  have h1 : (i + j) % n * ((p + q) / n) + i * ((j + (p + q) % n) / n)
      + n * ((i + j) / n * ((p + q) / n))
      = i * ((j + p) / n) + i * (((j + p) % n + q) / n) + j * ((p + q) / n) := by
    have e := Nat.mod_add_div (i + j) n
    zify at e key ⊢
    linear_combination ((p + q) / n : ℤ) * e + (i : ℤ) * key
  rw [← h1]
  simp [pow_add, pow_mul, hζ]

/-- For `ζ` with `ζ ^ n = 1`, the cocycle `(i, j, l) ↦ ζ ^ (i c (j, l))` on the cyclic group of
order `n`, where `i, j, l` are residues in `[0, n)` and `c (j, l) = (j + l - (j + l)') / n`
is the carry of their addition.


-/
def cyclic {M : Type*} [CommMonoid M] (n : ℕ) [NeZero n] (ζ : rootsOfUnity n M) :
    ThreeCocycle (Multiplicative (ZMod n)) Mˣ where
  toFun i j l := (ζ : Mˣ) ^ (i.toAdd.val * ((j.toAdd.val + l.toAdd.val) / n))
  isThreeCocycle' := isThreeCocycle_cyclic n ζ

end ThreeCocycle

end Canon

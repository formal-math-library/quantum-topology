import Canon.Other.Proofs.Lemmas.GroupTheory.BoundaryWords
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The boundary words of a cyclic order

A cyclic order of the signed letters, as of the glued sides round a polygon, has a face turn: go
to the reversed letter and then to the next one. The orbits of the face turn are the boundary
circles, and the word of a circle, read from the last letter to the first with the letters
reversed, makes a boundary system.

## Main definitions

* `Canon.CyclicOrder.faceTurn`, `Canon.CyclicOrder.Circles`, `Canon.CyclicOrder.word`

## Main results

* `Canon.CyclicOrder.isBoundarySystem`
-/

noncomputable section

open Function

namespace Canon

namespace CyclicOrder

variable {α : Type*} (N : Equiv.Perm (α × Bool))

/-- Reversal of the letter followed by the step of the order. -/
def faceTurn : Equiv.Perm (α × Bool) :=
  ((Equiv.refl α).prodCongr Bool.involutive_not.toPerm).trans N

theorem faceTurn_apply (l : α × Bool) : faceTurn N l = N (l.1, !l.2) := rfl

/-- The orbits of the face turn. -/
def Circles : Type _ := Quotient (Equiv.Perm.SameCycle.setoid (faceTurn N))

instance [Finite α] : Finite (Circles N) :=
  inferInstanceAs (Finite (Quotient _))

/-- The chosen letter of a circle. -/
def start (c : Circles N) : α × Bool := Quotient.out c

/-- The number of letters of a circle. -/
def size (c : Circles N) : ℕ := minimalPeriod (faceTurn N) (start N c)

/-- The letters of a circle, in turn. -/
def letter (c : Circles N) (k : ℕ) : α × Bool := (faceTurn N)^[k] (start N c)

theorem letter_succ (c : Circles N) (k : ℕ) :
    letter N c (k + 1) = faceTurn N (letter N c k) :=
  iterate_succ_apply' _ _ _

theorem letter_size (c : Circles N) : letter N c (size N c) = start N c :=
  iterate_minimalPeriod

theorem size_pos [Finite α] (c : Circles N) : 0 < size N c := by
  obtain ⟨m, hm, -, h⟩ := (Equiv.Perm.SameCycle.refl (faceTurn N) (start N c)).exists_pow_eq''
  exact IsPeriodicPt.minimalPeriod_pos hm (by rwa [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow])

/-- Two places of circles with the same letter are the same. -/
theorem letter_injective {c c' : Circles N} {k k' : ℕ} (hk : k < size N c) (hk' : k' < size N c')
    (h : letter N c k = letter N c' k') : c = c' ∧ k = k' := by
  have hcc : (faceTurn N).SameCycle (start N c) (start N c') := by
    refine ⟨-(k' : ℤ) + k, ?_⟩
    rw [letter, letter, ← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow] at h
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, h, zpow_neg, zpow_natCast,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  obtain rfl : c = c' := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound hcc
  exact ⟨rfl, (iterate_eq_iterate_iff_of_lt_minimalPeriod hk hk').1 h⟩

/-- Every letter is on a circle. -/
theorem exists_letter_eq [Finite α] (l : α × Bool) :
    ∃ c : Circles N, ∃ k < size N c, letter N c k = l := by
  let c : Circles N := Quotient.mk _ l
  have h : (faceTurn N).SameCycle (start N c) l := Quotient.exact (Quotient.out_eq c)
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  refine ⟨c, m % size N c, Nat.mod_lt _ (size_pos N c), ?_⟩
  rw [letter, size, iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
  exact hm

/-- The word of a circle. -/
def word (c : Circles N) : List (α × Bool) :=
  FreeGroup.invRev ((List.range (size N c)).map (letter N c))

@[simp] theorem length_word (c : Circles N) : (word N c).length = size N c := by
  simp [word, FreeGroup.invRev]

theorem getElem_word (c : Circles N) (k : ℕ) (hk : k < (word N c).length) :
    (word N c)[k] =
      ((letter N c (size N c - 1 - k)).1, !(letter N c (size N c - 1 - k)).2) := by
  simp [word, FreeGroup.invRev]

/-- The words of a cyclic order are a boundary system. -/
theorem isBoundarySystem [Finite α] (hN : ∀ a b, N.SameCycle a b) :
    IsBoundarySystem (word N) where
  ne_nil c h := by
    have := congrArg List.length h
    rw [length_word, List.length_nil] at this
    exact (size_pos N c).ne' this
  bijective_letter := by
    refine ⟨?_, fun l => ?_⟩
    · rintro ⟨c, k, hk⟩ ⟨c', k', hk'⟩ h
      simp only [Fin.getElem_fin, getElem_word, Prod.ext_iff, Bool.not_inj_iff] at h
      rw [length_word] at hk hk'
      obtain ⟨rfl, h2⟩ := letter_injective N (by omega) (by omega) (Prod.ext h.1 h.2)
      obtain rfl : k = k' := by omega
      rfl
    · obtain ⟨c, k, hk, hl⟩ := exists_letter_eq N (l.1, !l.2)
      refine ⟨⟨c, size N c - 1 - k, by rw [length_word]; omega⟩, ?_⟩
      simp only [Fin.getElem_fin, getElem_word]
      rw [show size N c - 1 - (size N c - 1 - k) = k by omega, hl]
      simp
  eq_univ S hne hclosed := by
    -- reversed, the set is closed under the steps of the order
    have hstep : ∀ l, (l.1, !l.2) ∈ S → ((N l).1, !(N l).2) ∈ S := by
      intro l hl
      obtain ⟨c, k, hk, hkl⟩ := exists_letter_eq N (l.1, !l.2)
      have hpos := size_pos N c
      have h := hclosed c (size N c - 1 - k) (by rw [length_word]; omega) ?_
      · rw [getElem_word] at h
        have e : letter N c (size N c - 1 -
            (size N c - 1 - k + (word N c).length - 1) % (word N c).length) = N l := by
          rw [length_word]
          have hN' : N l = letter N c (k + 1) := by
            rw [letter_succ, hkl, faceTurn_apply]; simp
          rw [hN']
          rcases Nat.lt_or_ge (k + 1) (size N c) with hlt | hge
          · rw [show size N c - 1 - k + size N c - 1 = (size N c - 2 - k) + size N c by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
              show size N c - 1 - (size N c - 2 - k) = k + 1 by omega]
          · rw [show size N c - 1 - k + size N c - 1 = size N c - 1 by omega,
              Nat.mod_eq_of_lt (by omega), show k + 1 = size N c by omega, letter_size]
            simp [letter]
        rwa [e] at h
      · rw [getElem_word, show size N c - 1 - (size N c - 1 - k) = k by omega, hkl]
        simpa using hl
    obtain ⟨l₀, hl₀⟩ := hne
    refine Set.eq_univ_of_forall fun l => ?_
    obtain ⟨m, hm⟩ := (hN (l₀.1, !l₀.2) (l.1, !l.2)).exists_nat_pow_eq
    have key : ∀ n : ℕ, (((N ^ n) (l₀.1, !l₀.2)).1, !((N ^ n) (l₀.1, !l₀.2)).2) ∈ S := fun n => by
      induction n with
      | zero => simpa using hl₀
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstep _ ih
    simpa [hm] using key m

end CyclicOrder

end Canon

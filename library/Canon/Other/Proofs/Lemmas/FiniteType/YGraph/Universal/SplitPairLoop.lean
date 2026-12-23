import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Loops of two parallel strands

When the last strand and its neighbour run side by side around the other strands they sweep out a
pair loop. Sliding the component of the neighbour over the last strand, framed `f`, turns the loop
of that strand into the pair loop followed by `f` full twists of the pair, and shifts framing
numbers by the rule recorded here.

## Main definitions

* `Canon.BraidGroup.pairLoop`: the pair loops.
* `Canon.BraidGroup.slideFraming`: the framing numbers after the slide.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The last two strands pushed side by side along loops around the others. -/
def pairLoop (n : ℕ) : FreeGroup (Fin n) →* BraidGroup (n + 2) :=
  FreeGroup.lift fun i => inclusion (n + 1).le_succ (lastLoop n i) * lastLoop (n + 1) i.castSucc

/-- The loop of the last strand around the first `n` of `n + 1` others. -/
def outerLoop (n : ℕ) : FreeGroup (Fin n) →* BraidGroup (n + 2) :=
  FreeGroup.lift fun i => lastLoop (n + 1) i.castSucc

open Classical in
/-- The exponent sum of a loop at the strands in the cycle of the last position of `X`. -/
def loopWinding (X : BraidGroup (n + 1)) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift fun i =>
    Multiplicative.ofAdd (if (toPerm X).SameCycle (Fin.last n) i.castSucc then 1 else 0)

open Classical in
/-- The framing numbers after the component of the last position of `X` has slid over the last
strand, framed `φ (Fin.last _)`, whose loop is `u`: that component gains the framing number of the
last strand and twice their linking number. -/
def slideFraming (X : BraidGroup (n + 1)) (u : FreeGroup (Fin n)) (φ : Fin (n + 2) → ℤ) :
    Fin (n + 2) → ℤ :=
  Fin.lastCases (φ (Fin.last (n + 1))) fun p => φ p.castSucc +
    if (toPerm X).SameCycle (Fin.last n) p then
      φ (Fin.last (n + 1)) + 2 * (loopWinding X u).toAdd else 0

theorem pairLoop_of (i : Fin n) : pairLoop n (FreeGroup.of i) =
    inclusion (n + 1).le_succ (lastLoop n i) * lastLoop (n + 1) i.castSucc :=
  FreeGroup.lift_apply_of

theorem outerLoop_of (i : Fin n) :
    outerLoop n (FreeGroup.of i) = lastLoop (n + 1) i.castSucc :=
  FreeGroup.lift_apply_of

/-- The outer loops are loops of the last strand. -/
theorem outerLoop_eq_lift (u : FreeGroup (Fin n)) :
    outerLoop n u = FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.map Fin.castSucc u) :=
  DFunLike.congr_fun (g := (FreeGroup.lift (lastLoop (n + 1))).comp (FreeGroup.map Fin.castSucc))
    (FreeGroup.ext_hom _ _ fun i => by simp [outerLoop_of]) u

end Canon.BraidGroup

end

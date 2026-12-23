/-
The blackboard numbers of a tangle: the framing numbers and self-linking numbers of the
blackboard framing of a tangle whose projection is an immersion.
-/
import Canon.Lemmas.Tangle.Linking
import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.Ribbon.Word
import Canon.Lemmas.Tangle.SelfLinking
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Blackboard numbers

For a tangle `T` whose projection to the plane is an immersion, the constant field
`(0, -1, 0)` is a framing of `T`, the blackboard framing. `TangleB.boardNumber T κ` is its
framing number on the arc `κ`, or its self-linking number on the closed component `κ`. These
numbers are constant along a family of tangles as long as no cusp occurs, and they change by
the sign of the new crossing when a curl is born at a cusp. `TangleB.HasClass T k X` says that
the morphism `X` of the ribbon category is read from the diagram of `T` with marks that make up
for the difference between the framing numbers `k` and the blackboard numbers.
-/

open Set CategoryTheory

namespace TangleB

variable {a c : ℕ}

open Classical in
/-- The blackboard number of the component `κ` of a tangle whose projection is an immersion:
the framing number (for an arc) or the self-linking number (for a closed component) of the
blackboard framing. It is `0` by convention when the projection is not an immersion. -/
noncomputable def boardNumber (T : TangleB a c) (κ : Fin a ⊕ Fin c) : ℝ :=
  if h : (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0) ∧
      ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0 then
    Sum.elim (FramedTangleB.blackboard T h.1 h.2).framingNumber
      (FramedTangleB.blackboard T h.1 h.2).selfLinking κ
  else 0

/-- The morphism `X` of the ribbon category is a class of the tangle `T` with the framing
numbers `k`: it is the morphism of a word of the diagram of `T` with marks, pairwise different
and at parameters of their components, whose multiplicities add up on each component to the
difference between `k` and the blackboard number. -/
def HasClass (T : TangleB a c) (k : Fin a ⊕ Fin c → ℝ) {v w : List Bool}
    (X : RibbonCat.ofList v ⟶ RibbonCat.ofList w) : Prop :=
  ∃ (M : List (Mark a c)) (W : List (Autonomous.WordCat.Slab RibbonCat.sig))
    (hp : Autonomous.WordCat.IsPath v W w),
    M.Nodup ∧ (∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp) ∧
    T.IsWordIn 0 T.width 0 T.height M W ∧
    (∀ κ, (markSum M κ : ℝ) = k κ - boardNumber T κ) ∧ X = RibbonCat.ofWord W hp

end TangleB

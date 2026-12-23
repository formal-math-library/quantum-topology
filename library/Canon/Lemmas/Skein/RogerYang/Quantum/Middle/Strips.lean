/-
Two lengthwise pieces of a link over the place of the crossing of the middle congruence.
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Bands
import Canon.Skein.RogerYang

/-!
# The two strips of the crossing

The crossing of the congruence of three strands is made from two pieces, over
`-3 / 16 ≤ x ≤ -1 / 16`, of the join of the upper two strands and of the lowest strand.  The lower
two strands are read in the same way after the half turn `flipOver` about the first axis.

## Main definitions

* `Skein.RogerYang.Quantum.Middle.flipOver`: the half turn about the first axis.
* `Skein.RogerYang.Quantum.Middle.HasLooseStrips`: two bands run affinely along the two pieces,
  with one transverse sign.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

/-- The half turn about the first axis, which turns the ball upside down. -/
def flipOver (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, -p 1, -p 2]

@[simp]
theorem flipOver_flipOver (p : EuclideanSpace ℝ (Fin 3)) : flipOver (flipOver p) = p := by
  ext k
  fin_cases k <;> simp [flipOver]

theorem flipOver_injective : Injective flipOver :=
  LeftInverse.injective flipOver_flipOver

/-- Bands of the parameters run affinely, with the transverse sign `e`, along the two pieces of
`loose` over `-3 / 16 ≤ x ≤ -1 / 16` in the ball `φ`. -/
def HasLooseStrips {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) (e : ℝ) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) : Prop :=
  ∃ (ko ku : Fin n ⊕ Fin m) (so wo su wu : ℝ), wo ≠ 0 ∧ wu ≠ 0 ∧
    ∀ x ∈ Icc (-(3 / 16) : ℝ) (-(1 / 16)), ∀ s ∈ Icc (-1 : ℝ) 1,
      (so + wo * x ∈ KRel.coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + wo * x, e * s) = φ !₂[x, -hill x, upperHeight x + s / 4]) ∧
      su + wu * x ∈ KRel.coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + wu * x, e * s) = φ !₂[x, 0, -2 + s / 4]

end Skein.RogerYang.Quantum.Middle

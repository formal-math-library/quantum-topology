/-
The word of states on the right edge of a stated tangle of the bigon, and its replacement.
-/
import Canon.Skein.Bigon

/-!
# The states on the right edge of a stated tangle of the bigon

The ends of a stated tangle of the bigon on the right edge `x = 1` have pairwise distinct
heights, so their states form a word, read upwards.  Replacing this word by another word of the
same length gives a stated tangle with the same bands; the stated tangles obtained in this way
are the terms of the coaction of `O_{q²}(SL(2))` on the stated skein algebra of the bigon at its
right edge (formula (37) of Costantino and Lê).

## Main definitions

* `Skein.Bigon.rightEnds a`: the ends of the arcs `a` on the right edge, in increasing order of
  height.
* `Skein.Bigon.rightWord a σ`: the word of the states `σ` of these ends.
* `Skein.Bigon.relabelRight a σ s`: the states `σ` with the states on the right edge replaced
  by the word `s`.
* `Skein.Bigon.IsRightRelabel T T' μ s`: the stated tangle `T` has the word `μ` on the right
  edge, and `T'` is `T` with `μ` replaced by `s`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The ends on the right edge `x = 1` of the arcs `a`, listed in increasing order of height.
The end `t = 0` of the arc `j` is `(j, false)` and its end `t = 1` is `(j, true)`. -/
def rightEnds {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : List (Fin m × Bool) :=
  open Classical in
  ((List.finRange m ×ˢ [false, true]).filter fun e =>
      decide (((a e.1 (cond e.2 1 0, 0)).1.1 : ℝ) = 1)).mergeSort
    fun e e' => decide ((a e.1 (cond e.2 1 0, 0)).2 ≤ (a e'.1 (cond e'.2 1 0, 0)).2)

/-- The word of the states on the right edge, read upwards: the states `σ` of the ends of the
arcs `a` on the right edge, in increasing order of height. -/
def rightWord {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ) :
    List ℤˣ :=
  (rightEnds a).map fun e => σ e.1 e.2

/-- The states `σ` of the ends of the arcs `a` with the states of the ends on the right edge
replaced by the word `s`, read upwards; an end for which `s` is too short gets the state `1`. -/
def relabelRight {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ)
    (s : List ℤˣ) : Fin m → Bool → ℤˣ :=
  open Classical in
  fun j b => if ((a j (cond b 1 0, 0)).1.1 : ℝ) = 1
    then s.getD ((rightEnds a).idxOf (j, b)) 1 else σ j b

/-- The stated tangle `T` of the bigon has the word `μ` of states on the right edge, read
upwards, and `T'` is `T` with this word replaced by the word `s` of the same length: the two
have the same bands and the same states on the left edge. -/
def IsRightRelabel (T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (μ s : List ℤˣ) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ),
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a ∧
    T.1 = (bandSystemSet c a, bandEnds a σ) ∧ μ = rightWord a σ ∧ s.length = μ.length ∧
    T'.1 = (bandSystemSet c a, bandEnds a (relabelRight a σ s))

end Bigon

end Skein

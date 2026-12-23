import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.Contraction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Defs

/-!
# The skein tables of the arrow polynomial

The three Reidemeister moves are recognised by a face with one, two or three sides. The ends of
strands at its corners are labelled so that the side from the corner `i` to the corner `i + 1` runs
from the end `1` to the end `0`. Each crossing is spliced in one of three ways: along one of the two
smoothings, or straight on. This file compares, once the sides of the face are contracted, the
states of such a face with each other and with those of the face after a third move. The directions
of the strands are given by the booleans `p`, one for each side; they are arbitrary.
-/

namespace SharedLemmas.ArrowPolynomial

/-- The end to which the end `j` of a crossing is joined. For `none` it is the opposite one;
`some true` joins `0` to `1` and `2` to `3`, and `some false` joins `1` to `2` and `3` to `0`. -/
def turn (κ : Option Bool) (j : ZMod 4) : ZMod 4 :=
  κ.elim (j + 2) fun b => if decide (j = 1 ∨ j = 3) = b then j - 1 else j + 1

section Face

variable {k : ℕ} [NeZero k]

/-- Whether the strand leaves its crossing at an end near a face, `p i` being the answer at the end
`0` of the corner `i`. -/
def faceOut (p : Fin k → Bool) (z : Fin k × ZMod 4) : Bool :=
  if z.2 = 0 then p z.1 else if z.2 = 1 then !p (z.1 + 1) else if z.2 = 2 then !p z.1 else
    p (z.1 + 1)

/-- The splices `κ` at the corners of a face and their weights: a splice between two ends of one
direction is a cusp, and its sign tells on which side of the loop it lies. -/
def faceData (p : Fin k → Bool) (κ : Fin k → Option Bool) :
    (Fin k × ZMod 4 → Fin k × ZMod 4) × (Fin k × ZMod 4 → ℤ) :=
  (fun z => (z.1, turn (κ z.1) z.2), fun z =>
    if faceOut p (z.1, turn (κ z.1) z.2) = faceOut p z then
      (if turn (κ z.1) z.2 = z.2 + 1 then 1 else -1) * (if faceOut p z then -1 else 1) else 0)

/-- The sides of a face. -/
def faceSides (k : ℕ) [NeZero k] : List ((Fin k × ZMod 4) × (Fin k × ZMod 4)) :=
  (List.finRange k).map fun i => ((i, 1), (i + 1, 0))

/-- The data `D` and `D'` near a face become equal when its sides are contracted, and `D` cuts off
`m` circles more than `D'`. -/
def FaceRel (m : ℕ) (D D' : (Fin k × ZMod 4 → Fin k × ZMod 4) × (Fin k × ZMod 4 → ℤ)) : Prop :=
  (faceSides k).foldl contractArc (0, D) =
    (((faceSides k).foldl contractArc (0, D')).1 + m, ((faceSides k).foldl contractArc (0, D')).2)

instance (m : ℕ) (D D' : (Fin k × ZMod 4 → Fin k × ZMod 4) × (Fin k × ZMod 4 → ℤ)) :
    Decidable (FaceRel m D D') := by
  unfold FaceRel
  infer_instance

end Face

/-- At a curl one smoothing cuts off a circle; the other one, up to cancelling cusps, goes straight
on. -/
theorem faceRel_curl : ∀ p : Fin 1 → Bool,
    FaceRel 1 (faceData p (some ∘ ![true])) (faceData p fun _ => none) ∧
      FaceRel 0 (faceData p (some ∘ ![false])) (faceData p fun _ => none) := by
  decide +kernel

/-- At a bigon three states agree up to a circle, and the fourth one goes straight on. -/
theorem faceRel_bigon : ∀ p : Fin 2 → Bool,
    FaceRel 1 (faceData p (some ∘ ![true, true])) (faceData p (some ∘ ![true, false])) ∧
      FaceRel 0 (faceData p (some ∘ ![false, true])) (faceData p (some ∘ ![true, false])) ∧
      FaceRel 0 (faceData p (some ∘ ![false, false])) (faceData p fun _ => none) := by
  decide +kernel

/-- At a triangle with one corner cut off the other two corners behave as those of a bigon. -/
theorem faceRel_triangle : ∀ p : Fin 3 → Bool,
    FaceRel 1 (faceData p (some ∘ ![true, true, true]))
        (faceData p (some ∘ ![true, false, true])) ∧
      FaceRel 0 (faceData p (some ∘ ![false, true, true]))
        (faceData p (some ∘ ![true, false, true])) := by
  decide +kernel

/-- The end that takes the place of an end near a triangle when a strand has moved across it. -/
def triangleFlip (z : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if z.2 = 0 then (z.1 - 1, 3) else if z.2 = 1 then (z.1 + 1, 2) else
    if z.2 = 2 then (z.1 - 1, 1) else (z.1 + 1, 0)

/-- The data near a triangle after a strand has moved across it. -/
def flippedData (p : Fin 3 → Bool) (κ : Fin 3 → Option Bool) :
    (Fin 3 × ZMod 4 → Fin 3 × ZMod 4) × (Fin 3 × ZMod 4 → ℤ) :=
  (fun z => triangleFlip ((faceData p κ).1 (triangleFlip z)),
    fun z => (faceData p κ).2 (triangleFlip z))

/-- The states that are not cancelled at a triangle correspond to those on the other side of the
third move. -/
theorem faceRel_flipped : ∀ p : Fin 3 → Bool,
    FaceRel 0 (faceData p (some ∘ ![false, false, true]))
        (flippedData p (some ∘ ![false, false, true])) ∧
      ∀ b b' : Bool, FaceRel 0 (faceData p (some ∘ ![b, b', false]))
        (flippedData p (some ∘ ![!b', !b, false])) := by
  decide +kernel

/-- A strand that passes straight through two corners of a triangle moves across the third one. -/
theorem faceRel_straight : ∀ (p : Fin 3 → Bool) (κ : Option Bool),
    FaceRel 0 (faceData p ![κ, none, none]) (flippedData p ![κ, none, none]) := by
  decide +kernel

end SharedLemmas.ArrowPolynomial

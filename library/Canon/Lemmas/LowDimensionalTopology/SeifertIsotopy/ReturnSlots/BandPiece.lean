/-
The pieces of a part as chords of a band with glued slits.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandChords

/-!
# Pieces of a band

A piece of a part that crosses at most one strip is, in the band over a strip, either a chord
across with a chord back at each end that is on a slit, or a piece round a slit. Run it from the
left, or from below the slit: it has a number of strips crossed, one or none, a step between the
holes of its ends and the places of the two ends, the start first.

## Main definitions

* `Manifold3.SeifertIsotopy.IsBandPiece`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.SeifertIsotopy

/-- A piece that crosses `x` strips and steps by `y` holes, from the place `a` to the place `b`:
a piece across, run from the left, or one round a slit, run from below. -/
def IsBandPiece (A : Set (ℝ × ℝ)) (C : Bool → Set (ℝ × ℝ)) (x y : ℤ) (a b : ℝ) : Prop :=
  (x = 1 ∧ ∃ p ∈ A, ∃ (G G' : ℤ) (σ' : ℝ), IsBandStart C true p.1 G a ∧
      IsBandStart C false p.2 G' σ' ∧ y = G' - G ∧ b = 1 - σ') ∨
    (x = 0 ∧ y = 1 ∧ IsBandLoop C a b)

end Manifold3.SeifertIsotopy

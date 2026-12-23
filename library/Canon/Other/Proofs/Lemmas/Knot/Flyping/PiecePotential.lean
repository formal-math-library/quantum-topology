import Canon.Other.Proofs.Lemmas.Knot.Flyping.State
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Cast.Basic

/-!
# Integer potentials of the pieces of a state

A piece of a state consists of curves of the two spheres tied together by the chords in the black
faces. It has an integer potential on each sphere, whose step at each of its curves is one up or
one down, and on a black face the difference of the two does not depend on the gap. What the
counting argument of the flyping theorem uses of these potentials is recorded here, on the white
faces only.
-/

namespace Canon.Flyping

open Finset

variable {C : Type*} {F : Frame C}

namespace Frame

/-- The black faces. -/
abbrev BlackFace (F : Frame C) : Type _ :=
  Quotient (Relation.EqvGen.setoid fun k l => F.under k = l)

/-- The black face of a corner or of an edge. -/
abbrev blackFace (F : Frame C) (k : C × Bool) : F.BlackFace :=
  Quotient.mk _ k

noncomputable instance [Finite C] : Fintype F.BlackFace :=
  Fintype.ofFinite _

/-- An edge and the corner at its under end lie on one black face. -/
theorem blackFace_under (F : Frame C) (k : C × Bool) : F.blackFace (F.under k) = F.blackFace k :=
  (Quotient.sound (Relation.EqvGen.rel k (F.under k) rfl)).symm

end Frame

namespace ArcSystem

variable [Finite C]

/-- Potentials of pieces `P` on the gaps of the white faces in the upper and in the lower sphere,
with their difference on the black faces, seen from the neighbouring white gaps, and the condition
that this difference separates the vectors of sum zero on the black faces. -/
structure PiecePotential (S : ArcSystem F) (P : Type*) [Fintype P] where
  /-- The potential in the upper sphere. -/
  upper : P → S.Gap → ℤ
  /-- The potential in the lower sphere. -/
  lower : P → S.Gap → ℤ
  /-- The upper less the lower potential on each black face. -/
  hole : P → F.BlackFace → ℤ
  upper_eq_of_faceStep : ∀ i g g', S.FaceStep g g' → upper i g = upper i g'
  lower_eq_of_faceStep : ∀ i g g', S.FaceStep g g' → lower i g = lower i g'
  /-- At an open crossing the black corner `k` is next to the white corner `k` from above and to
  the other white corner from below. -/
  hole_corner : ∀ i (k : C × Bool), S.band k.1 = false → ∀ j : Fin (S.numEvents k.1 + 1),
    hole i (F.blackFace k) = upper i (.corner k j) - lower i (.corner (k.1, !k.2) j)
  /-- An endpoint is in the upper sphere next to the black gap before it, in the lower sphere next
  to the one after it. -/
  hole_endpoint : ∀ i (p : S.Endpoint), hole i (F.blackFace p.1) =
    upper i (.whiteSide p.1 p.2.succ) - lower i (.whiteSide p.1 p.2.castSucc)
  /-- The two white corners at a band lie in one region of either sphere. -/
  band_corner : ∀ i c, S.band c = true →
    upper i (.corner (c, false) 0) + lower i (.corner (c, false) 0) =
      upper i (.corner (c, true) 0) + lower i (.corner (c, true) 0)
  band_norm : ∀ c, S.band c = true →
    ∑ i, (hole i (F.blackFace (c, false)) - hole i (F.blackFace (c, true))) ^ 2 ≤ 2
  endpoint_norm : ∀ p : S.Endpoint,
    ∑ i, (upper i (S.faceBefore (.inl p)) + lower i (S.faceBefore (.inl p)) -
      upper i (S.faceAfter (.inl p)) - lower i (S.faceAfter (.inl p))) ^ 2 ≤ 2
  /-- The sum of the pieces is the parity, which is the same on the black faces in both spheres. -/
  sum_hole : ∀ r r' : F.BlackFace, ∑ i, hole i r = ∑ i, hole i r'
  separates : ∀ (K : Type) [Field K] (v : F.BlackFace → K),
    ∑ r, v r = 0 → (∀ i, ∑ r, v r * (hole i r : K) = 0) → v = 0

end ArcSystem

end Canon.Flyping

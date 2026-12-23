/-
The successors of the planar generators.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.Planar

/-!
# Planar generators

The generators of `2Cob^ext` are planar.  In the multiplication of intervals the free arcs lead
from the first incoming interval to the second, on to the outgoing one and back; the
comultiplication is read in the same way, the outgoing intervals in reverse order.  All other
generators have at most one interval on every boundary cycle.

## Main definitions

* `OpenClosedWord.mulSucc`, `OpenClosedWord.comulSucc`, `OpenClosedWord.stripSucc`.
* `OpenClosedWord.PlanarGenerators`: morphisms with the data of the generators.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT Equiv

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq

noncomputable section

namespace OpenClosedWord

/-- The first place of a word which begins with an interval. -/
abbrev firstInterval {a : List (Fin 2)} : Intervals (1 :: a) := Sum.inl ⟨rfl⟩

/-- The second place of a word which has an interval there. -/
abbrev secondInterval {x : Fin 2} {a : List (Fin 2)} : Intervals (x :: 1 :: a) :=
  Sum.inr firstInterval

/-- The cyclic permutation of three points in the given order. -/
abbrev cycle₃ {α : Type} [DecidableEq α] (a b c : α) : Perm α := swap a b * swap b c

/-- The cyclic permutation of four points in the given order. -/
abbrev cycle₄ {α : Type} [DecidableEq α] (a b c d : α) : Perm α := swap a b * swap b c * swap c d

/-- The successor of the multiplication of intervals. -/
def mulSucc : Perm (HomIntervals (interval ⊗ interval) interval) :=
  cycle₃ (Sum.inl firstInterval) (Sum.inl secondInterval) (Sum.inr firstInterval)

/-- The successor of the comultiplication of intervals. -/
def comulSucc : Perm (HomIntervals interval (interval ⊗ interval)) :=
  cycle₃ (Sum.inl firstInterval) (Sum.inr secondInterval) (Sum.inr firstInterval)

/-- The successor of the strip. -/
def stripSucc : Perm (HomIntervals interval interval) :=
  swap (Sum.inl firstInterval) (Sum.inr firstInterval)

/-- Morphisms of `2Cob^ext` with the data of its generators. -/
structure PlanarGenerators where
  /-- The multiplication of intervals. -/
  mulA : interval ⊗ interval ⟶ interval
  /-- The unit of the interval. -/
  oneA : 𝟙_ OpenClosedWord ⟶ interval
  /-- The comultiplication of intervals. -/
  comulA : interval ⟶ interval ⊗ interval
  /-- The counit of the interval. -/
  counitA : interval ⟶ 𝟙_ OpenClosedWord
  /-- The multiplication of circles. -/
  mulC : circle ⊗ circle ⟶ circle
  /-- The unit of the circle. -/
  oneC : 𝟙_ OpenClosedWord ⟶ circle
  /-- The comultiplication of circles. -/
  comulC : circle ⟶ circle ⊗ circle
  /-- The counit of the circle. -/
  counitC : circle ⟶ 𝟙_ OpenClosedWord
  /-- The zipper. -/
  ι : circle ⟶ interval
  /-- The cozipper. -/
  ιStar : interval ⟶ circle
  /-- The multiplication of intervals is the open pair of pants. -/
  isPlanar_mulA : IsPlanar mulA mulSucc
  /-- The unit of the interval is a half-disc. -/
  isPlanar_oneA : IsPlanar oneA 1
  /-- The comultiplication of intervals is the open pair of pants. -/
  isPlanar_comulA : IsPlanar comulA comulSucc
  /-- The counit of the interval is a half-disc. -/
  isPlanar_counitA : IsPlanar counitA 1
  /-- The multiplication of circles is a pair of pants. -/
  isPlanar_mulC : IsPlanar mulC 1
  /-- The unit of the circle is a disc. -/
  isPlanar_oneC : IsPlanar oneC 1
  /-- The comultiplication of circles is a pair of pants. -/
  isPlanar_comulC : IsPlanar comulC 1
  /-- The counit of the circle is a disc. -/
  isPlanar_counitC : IsPlanar counitC 1
  /-- The zipper is an annulus with one interval. -/
  isPlanar_ι : IsPlanar ι 1
  /-- The cozipper is an annulus with one interval. -/
  isPlanar_ιStar : IsPlanar ιStar 1

open SurfaceDatum in
/-- The identity of the interval is the strip. -/
theorem isPlanar_id_interval : IsPlanar (𝟙 interval) stripSucc := by
  refine (hasData_id interval).iso (Iso.symm ?_)
  have h : (cylinderDatum (Equiv.refl (Circles interval.seq))
      (Equiv.refl (Intervals interval.seq))).succ = stripSucc := Equiv.ext (by decide)
  exact h ▸ isoConnected _ (Sum.inr firstInterval) (by rintro ((⟨⟨h⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨_⟩⟩ | ⟨⟨⟩⟩)) <;>
    first | exact absurd h (by decide) | rfl)

open SurfaceDatum in
/-- The identity of the circle is the cylinder. -/
theorem isPlanar_id_circle : IsPlanar (𝟙 circle) 1 := by
  refine (hasData_id circle).iso (Iso.symm ?_)
  have h : (cylinderDatum (Equiv.refl (Circles circle.seq))
      (Equiv.refl (Intervals circle.seq))).succ = 1 := Equiv.ext (by decide)
  exact h ▸ isoConnected _ (Sum.inl (Sum.inl ⟨rfl⟩)) (by
    rintro ((⟨⟨_⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨h⟩⟩ | ⟨⟨⟩⟩)) <;> first | exact absurd h (by decide) | rfl)

end OpenClosedWord

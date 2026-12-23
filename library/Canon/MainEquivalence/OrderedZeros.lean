import Canon.MainEquivalence.ZerosOfSection

/-!
# The orders of the zeros of a section of a line

A section of a line on `X × S` with a fixed number of zeros at all geometric points of `S` gives a
finite scheme over `S`: its points are the zeros in some order. The permutations act on it, and
transitively on its fibres.

## Main definition

* `MainEquivalence.SectionOfLine.IsOrderedZeros`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X S T : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {ι : Type*} [Fintype ι]

/-- The scheme `T` over `S` is **the scheme of ordered zeros** of the section `s`: the points `y`
are the zeros over `T`, and the maps `a` change their order. -/
structure SectionOfLine.IsOrderedZeros (s : SectionOfLine L) (p : T ⟶ S) (y : ι → (T ⟶ X))
    (a : Equiv.Perm ι → (T ⟶ T)) : Prop where
  isFinite : IsFinite p.left
  hasZeros : (s.pullback (X ◁ p)).HasZeros y
  existsUnique {Q : Over (Spec (CommRingCat.of k))} (q : Q ⟶ S) (z : ι → (Q ⟶ X)) :
    (s.pullback (X ◁ q)).HasZeros z → ∃! f : Q ⟶ T, f ≫ p = q ∧ ∀ i, f ≫ y i = z i
  comp_mul (v w : Equiv.Perm ι) : a v ≫ a w = a (v * w)
  comp_proj (w : Equiv.Perm ι) : a w ≫ p = p
  comp_zero (w : Equiv.Perm ι) (i : ι) : a w ≫ y i = y (w i)
  exists_perm (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (z : (algSpec (.of k)).obj (op (.of k K)) ⟶ S) :
    ∃ x, x ≫ p = z ∧ ∀ x', x' ≫ p = z → ∃ w, x ≫ a w = x'

end MainEquivalence

end

import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Characters
import Canon.MainEquivalence.MovedCovector

/-!
# Loops that modify bundles with covectors

## Main definitions

* `SatakeTheory.MainEquivalence.modifyingLoops`: the loops that change a bundle with a covector into
  one with a covector of a half-twisted crystal.
* `SatakeTheory.MainEquivalence.modifyingLoopsFor`: the same at a point of the spectrum of the algebra
  that acts on the crystal.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open DerivedGeometry.ClassicalPrestack (Covector)
open AlgebraicGeometry (LoopGroup IsSmoothProjectiveCurve IsUniformizerAt ratPointImage loopSection)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {A : Type u} [CommRing A] [Algebra k A]
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  (α : A →ₐ[k] End ((ofHalfTwisted L).obj N))
  {x : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E : BunPoint X (hopfGroup k H)} (χ : A →ₐ[k] E.algebra) (r : DiscFrame ht E)
  (ξ : Covector (X := bunStack X (hopfGroup k H)) E)

/-- **The loops that modify a bundle with a covector** into one with a covector of a half-twisted
crystal. -/
def modifyingLoops : Set (LoopGroup k H E.algebra) :=
  {g | ∃ (F : Glueing (r.offPoint.move (loopSection k H E.algebra g)))
    (ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun),
      IsMoved r ξ g ξ' ∧ IsCovectorOf α ξ'}

/-- The same at a point of the spectrum of the algebra that acts on the crystal. -/
def modifyingLoopsFor : Set (LoopGroup k H E.algebra) :=
  {g | ∃ (F : Glueing (r.offPoint.move (loopSection k H E.algebra g)))
    (ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun),
      IsMoved r ξ g ξ' ∧ IsCovectorFor (x := F.toBun) α χ ξ'}

variable {α χ r ξ} in
/-- The covectors at a point of the spectrum are covectors of the crystal. -/
theorem modifyingLoopsFor_subset : modifyingLoopsFor α χ r ξ ⊆ modifyingLoops α r ξ :=
  fun _ ⟨F, ξ', h, h'⟩ => ⟨F, ξ', h, h'.isCovectorOf⟩

end SatakeTheory.MainEquivalence

end

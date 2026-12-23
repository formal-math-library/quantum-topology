import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwisted
import Canon.MainEquivalence.PointValues

/-!
# Irregular crystals

Let a field act on a half-twisted crystal on the stack of bundles.  The crystal is irregular if its
covectors over fields are nilpotent at all points of the curve and regular nilpotent at none.

## Main definition

* `SatakeTheory.MainEquivalence.IsIrregular`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsTheory
  ClassicalLanglands HopfAlgebra
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Irregular crystals**: the covectors over fields are nilpotent at all points of the curve and
regular nilpotent at none. -/
def IsIrregular {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι]
    (D : CellDatum k H ι Λ Y) (b : D.P.Base)
    {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
    (α : K →ₐ[k] End ((ofHalfTwisted L).obj N)) : Prop :=
  ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E), IsCovectorOf α ξ →
    ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (t : X.left.presheaf.stalk (ratPointImage x))
      (ht : IsUniformizerAt x t), IsNilpotentAt ht ξ ∧ ¬ IsRegularAt D b ht ξ

end SatakeTheory.MainEquivalence

end

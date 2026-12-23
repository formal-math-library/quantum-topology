import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.Torsors.PairCovectors

/-!
# Split covectors of a half-twisted crystal

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.of_isSplitCovector`: they depend only on the split pair.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement MonoidalCategory Opposite
open DerivedGeometry.ClassicalPrestack (Covector)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {L : StackLine (bunStack X (hopfGroup k H))}
  {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {N : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A]
  [Algebra k A] {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
  {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
  {ξ' : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k H))}

/-- **A split pair determines its covector**, so all its covectors belong to a crystal if one
does. -/
theorem IsCovectorOf.of_isSplitCovector (hG : IsReductive k H) {p : RootPair X D b}
    (h : IsCovectorOf α ξ) (hp : IsSplitCovector p ξ) (hp' : IsSplitCovector p ξ') :
    IsCovectorOf α ξ' :=
  have ⟨_, hu⟩ := hp.exists_isMap hG hp'
  h.of_isMap hu

end SatakeTheory.MainEquivalence

end

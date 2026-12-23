import Canon.Lemmas.MainEquivalence.DeepBundles.TypeParts

/-!
# The bundles of deep types for a given torus

The bundles for a maximal Levi subgroup that have a deep type, for the centraliser of a cocharacter
of the torus of the root datum.

## Main definition

* `HopfAlgebra.CellDatum.DeepTypes.leviPart`

## Main result

* `HopfAlgebra.CellDatum.DeepTypes.isOpenPart_leviPart`
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSpectral
open LanglandsStatement MainEquivalence SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover)

noncomputable section

namespace HopfAlgebra.CellDatum.DeepTypes

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [AddCommGroup Λ] [AddCommGroup Y] [Finite ι]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}
  (θ : DeepTypes V q μ j₀) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) (δ g m : ℕ) {τ : H →ₐc[k] AddMonoidAlgebra k Λ} (hτ : D.torus = τ)

/-- The bundles for the Levi subgroup that have the type `m`. -/
def leviPart : ObjectProperty (bunStack X (hopfGroup k (H ⧸ fixedIdeal (innerAction τ) μ))).obj :=
  hτ ▸ θ.levi (X := X) C δ g m Fin.elim0 Fin.elim0

theorem isOpenPart_leviPart (h₀ : μ (D.P.root j₀) < 0)
    (h : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0) :
    (bunStack X _).IsOpenPart (θ.leviPart C δ g m hτ) := by
  subst hτ
  exact θ.isOpenPart_levi C δ g m h₀ (fun j hj ↦ h j j.2 fun h ↦ hj (Subtype.ext h)) _
    fun a ↦ a.elim0

end HopfAlgebra.CellDatum.DeepTypes

end

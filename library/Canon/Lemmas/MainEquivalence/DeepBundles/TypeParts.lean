import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviTypeOpen
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases
import Canon.MainEquivalence.DeepTypes

/-!
# The open parts of a sequence of deep types

## Main results

* `HopfAlgebra.CellDatum.DeepTypes.isOpenPart_below`: the bundles below a stratum.
* `HopfAlgebra.CellDatum.DeepTypes.isOpenPart_levi`: the bundles for the Levi subgroup.
-/

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory.BunPicard
open LanglandsSpectral LanglandsStatement MainEquivalence SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

namespace HopfAlgebra.CellDatum.DeepTypes

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [AddCommGroup Λ] [AddCommGroup Y] [Finite ι]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}
  (θ : DeepTypes V q μ j₀) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) (δ g m : ℕ)

/-- The bundles below a stratum are an open part. -/
theorem isOpenPart_below : (bunStack X _).IsOpenPart (θ.below C δ g m) :=
  ClassicalPrestack.isOpenPart_iInf fun i ↦ isOpenPart_cohomologyLE (V i).isComatrix _ _ C

variable (h₀ : μ (D.P.root j₀) < 0) (h : ∀ j : b.support, j ≠ j₀ → μ (D.P.root j) = 0)

include h₀ h

/-- The bundles for the Levi subgroup that have a given type are an open part. -/
theorem isOpenPart_levi [CharZero k] {r : ℕ} {κ : Fin r → H} (χ : Fin r → Λ)
    (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a)) :
    (bunStack X _).IsOpenPart (θ.levi C δ g m κ χ) := by
  have h₁ := isOpenPart_hasLeviType (J := {j₀}) (δ := δ) (g := g) (θ := θ.type m) V (by simpa)
    (fun j hj ↦ h j hj) C
  have h₂ := (isOpenPart_hasDegreesLE V hκ g (θ.type m) (fun a ↦ q (χ a) - m * μ (χ a))
    (δ := δ) (C := C)).inverseImage (bunStackMap X (leviInclusion (innerAction D.torus) μ))
  have and {U V : ObjectProperty (bunStack X (leviGroup (innerAction D.torus) μ)).obj}
      (hU : (bunStack X _).IsOpenPart U) (hV : (bunStack X _).IsOpenPart V) :
      (bunStack X _).IsOpenPart fun W ↦ U W ∧ V W := by
    simpa using ClassicalPrestack.isOpenPart_iInf (U := fun i ↦ cond i V U) (Bool.rec hU hV)
  exact and h₁ h₂

end HopfAlgebra.CellDatum.DeepTypes

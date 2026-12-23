import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands

/-!
# The sheaf of the trivial representation

On the classifying stack of an affine group the sheaf of a dual of the trivial representation is the
structure sheaf.

## Main results

* `SatakeTheory.CoarseFunctor.eq_one_of_isRepresentationClass`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.CoarseFunctor

/-- **The sheaf of a dual of the trivial representation** is the structure sheaf. -/
theorem eq_one_of_isRepresentationClass {k : Type u} [Field k] [CharZero k] {B : Prestack k}
    {H : Type u} [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj}
    (hη : IsClassifyingStack k H η) {V : FDComod.{u, u} k H}
    (e : ExactPairing (𝟙_ (FDComod.{u, u} k H)) V) {c : SheafClasses B}
    (hc : IsRepresentationClass η (degreeZero V) c) : c = 1 := by
  have h : IsRepresentationClass η (degreeZero (𝟙_ (FDComod.{u, u} k H))) 1 := by
    rw [← pow_zero c]
    exact isRepresentationClass_tensorPow hη hc 0
  obtain ⟨x, rfl⟩ : ∃ x : sheafColours B, toSkeleton x = c := Quotient.exists_rep c
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 (nonempty_iso_of_isRepresentationClass hη
    (rightDualIso e exactPairingUnit) hc h)

end SatakeTheory.CoarseFunctor

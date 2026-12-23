import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Invertible
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Nondegenerate
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.Converse
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.OfNondegenerate
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Invertibility of braided fusion categories is non-degeneracy

The proof of `isInvertible_iff_isNondegenerate`.
-/

namespace Canon

universe w

/-- A braided fusion category over an algebraically closed field of characteristic zero is
invertible in the Morita 4-category exactly when it is non-degenerate.

Route: as in Brochier, Jordan, Safronov, Snyder, a non-degenerate `A` has inverse `A.rev`, the
1-morphisms being `A` on the product and its opposite
(`BraidedTensorCat.IsNondegenerate.isInvertible`). Factorisability, which they cite for trivial
Müger centre, is `BraidedTensorCatProduct.bijective_map` with
`BraidedTensorCatProduct.exists_retract_map`, from the pairing
`IsIndFusionCategory.exists_pairing_of_compact`; cofactorisability is
`BraidedTensorCatProduct.bijective_crossing`; Morita theory of multifusion categories is
`CenteredBimodule.areEquivalent_of_morita`, applied in
`BraidedTensorCatProduct.areEquivalent_id_product` and
`BraidedTensorCatProduct.areEquivalent_id_vect`.
Departures: the general criterion of invertibility for dualisable objects is not used, both
composites are compared with the identities directly; conversely, by
`BraidedTensorCat.IsInvertible.isNondegenerate`, a transparent object is shown to be a sum of
units directly from any inverse, by the two composite equivalences. -/
theorem isInvertible_iff_isNondegenerate_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (A : BraidedTensorCat.{w, w, w + 1} k) (hA : A.IsBraidedFusion) :
    A.IsInvertible ↔ A.IsNondegenerate :=
  ⟨fun h ↦ h.isNondegenerate hA, fun h ↦ h.isInvertible hA⟩

end Canon

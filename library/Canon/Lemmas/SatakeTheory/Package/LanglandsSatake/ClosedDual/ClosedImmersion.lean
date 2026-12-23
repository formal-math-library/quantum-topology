import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualForms
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.Iso
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.Resolution

/-!
# Duality and the direct image along a closed immersion

Duality commutes with the direct image along a closed immersion on holonomic complexes, from the
quasi-isomorphism of the complexes behind the two dualities.

## Main results

* `LanglandsSatake.nonempty_holDual_comp_holPush_iso_of_isClosedImmersion`: as in
  `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holDual_comp_holPush_iso`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Duality commutes with the direct image along a closed immersion** on holonomic complexes. -/
theorem nonempty_holDual_comp_holPush_iso_of_isClosedImmersion (P : HolonomicPreservation.{w} k)
    {X Y : SmoothVariety k} (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)) :
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y) := by
  have : IsClosedImmersion g.hom.left := hg
  obtain ⟨e⟩ := nonempty_transferSecondTensor_iso_transferFirstTensor g.hom
  obtain ⟨b, hb⟩ := exists_quasiIso_transferDualityResolution g.hom e
  exact nonempty_holDual_holPush_of_quasiIso P g b (hb := hb)

end SatakePackage.LanglandsSatake

end

import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferData
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualSetting

/-!
# The inputs of duality along a closed immersion

Along a closed immersion `g : X ⟶ Y` of smooth schemes `D_{Y←X}` is flat from the right and its
tensor products are killed by the equations of `X`, so `Hom(D_{Y←X}, g⁻¹I_Y)` is K-injective.

## Main results

* `ClassicalLanglands.isKInjective_embeddingDualityResolution_of_isClosedImmersion`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- `Hom(D_{Y←X}, g⁻¹I_Y)` is K-injective along a closed immersion. -/
theorem isKInjective_embeddingDualityResolution_of_isClosedImmersion :
    (embeddingDualityResolution g).IsKInjective :=
  isKInjective_embeddingDualityResolution g g.left.isClosedEmbedding
    (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
    (isAnnihilated_sheafTensor_transferBimoduleLeft g)

end SatakePackage.ClassicalLanglands

end

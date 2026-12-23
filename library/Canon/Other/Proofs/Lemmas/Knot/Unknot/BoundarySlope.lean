import Canon.Other.Proofs.Knot.BoundarySlope
import Canon.Other.Proofs.Lemmas.CharacterVariety.UnknotPeriphery
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Disc

/-!
# The slope of the meridian disc of the unknot

The exterior of the great circle is a solid torus, whose meridian disc meets the boundary torus of
the standard tube in a longitude.
-/

noncomputable section

namespace Canon

open SolidTorus

theorem hasBoundarySlope_exteriorMeridianDisc :
    HasBoundarySlope isTube_standardTube exteriorMeridianDisc (Slope.ofRat (0 : ℚ)) where
  isEssentialSurface := isEssentialSurface_exteriorMeridianDisc
  isLocallyFlat := exists_flat_chart_meridianLevel standardExteriorHomeomorph 1
  meets_torus := ⟨(1, 1), by rw [boundaryTorus_preimage_exteriorMeridianDisc]; rfl⟩
  isRepresentedBy t ht := by
    rw [boundaryTorus_preimage_exteriorMeridianDisc] at ht ⊢
    rw [connectedComponentIn_longitude ht]
    exact longitude_slope_zero

/-- The great circle has the boundary slope `0`. -/
theorem zero_mem_boundarySlopes_standardCircle :
    ((0 : ℚ) : OnePoint ℚ) ∈ boundarySlopes standardCircle :=
  ⟨standardTube, isTube_standardTube, UnknotPeriphery.isOrientationPreservingTube_standardTube,
    UnknotPeriphery.isSeifertFramed_standardTube, tubeCore_standardTube, exteriorMeridianDisc,
    hasBoundarySlope_exteriorMeridianDisc⟩

end Canon

end

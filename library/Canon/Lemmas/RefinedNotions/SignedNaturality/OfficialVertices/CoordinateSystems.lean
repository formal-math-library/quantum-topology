/-
Coordinate systems of orientations of a diagram have the absolute signs.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.FloerApplications.Signs.DiagramCoordinates
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CoordinateSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.AbsoluteSystems

/-!
# Coordinate systems have the absolute signs

The absolute orientations of discs are those of coordinate frames, which are unique up to signs of
the generators.

## Main results

* `RefinedNotions.SignedNaturality.exists_isAbsolute_of_isCoordinateOrientation`: the statement.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.Signs

namespace RefinedNotions.SignedNaturality

/-- **Coordinate systems of orientations** of a diagram have the absolute signs. -/
theorem exists_isAbsolute_of_isCoordinateOrientation {X : BasedThreeManifold}
    {D : AnalyticDiagram X.orientation} (hD : 0 < D.genus) {o : D.Orientations}
    (ho : IsCoordinateOrientation o) : ∃ ε, IsAbsolute o 1 univ ε := by
  obtain ⟨os, hos, rfl⟩ := ho
  have : NeZero (D.genus + 1 - 1) := ⟨by omega⟩
  obtain ⟨ha, hb, hab⟩ := isSmoothFamily_diagram D
  obtain ⟨μ, hμ⟩ := exists_hasSignRatio_of_isCoordinateSystem ha.1 hb.1 hab ha.2 hb.2
    (isCoordinateSystem_discOrientation ha hb hab) hos
  refine ⟨μ, fun x _ y _ φ J hJ r β hr hβ => (hμ x y φ J r (D.isTamedPath hJ) hr β hβ).trans ?_⟩
  exact congrArg (fun u : ℤˣ => (u : ℤ) * _) (mul_one _).symm

end RefinedNotions.SignedNaturality

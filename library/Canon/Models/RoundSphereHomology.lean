import Canon.Topology.ThreeManifold.HomologySphere.Surgery
import Canon.Topology.ThreeManifold.SphereOrientation
import Canon.Models.SphereHomology

noncomputable section

namespace RoundSphereHomology

/-- The round 3-sphere `S³ ⊂ ℝ⁴` as an integral homology sphere: the stereographic smooth
structure, the orientation `ThreeSphere.orientation`, connected as a sphere of dimension at least
one, and `H₁ = 0` (every singular 1-cycle bounds).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def threeSphere : IntegralHomologySphere where
  carrier := ThreeSphere.S3
  connectedSpace := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0 zero_le_one)
  orientation := ThreeSphere.orientation
  h₁ := SmallChains.cyclesBound_threeSphere.1

/-- The carrier of `threeSphere` is the unit sphere of `ℝ⁴`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem threeSphere_carrier : threeSphere.carrier = ThreeSphere.S3 := rfl

/-- The orientation of `threeSphere` has an oriented cube chart: the cube chart
`ThreeSphere.cubeChart` of the sphere.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem threeSphere_orientedCharts_nonempty :
    (SkeinCube.orientedCharts threeSphere.orientation).Nonempty :=
  ⟨ThreeSphere.cubeChart, ThreeSphere.cubeChart_mem_orientedCharts⟩

end RoundSphereHomology

import Canon.Lemmas.RiemannSurface.SphereFourDiscs
import Canon.Lemmas.RiemannSurface.BoundaryCircles

/-!
# Two discs and one disc on the Riemann sphere

Some of the holes of a family of coordinatised holes are again coordinatised holes.  Of the four
discs of `SphereFourDiscs.fourDiscs` this keeps the two around `0` and `3`, which leave an annulus
of the sphere, and the one around `6`, which leaves a disc.  On the circle of the latter, the
points with argument in `(-π / 2, 0)` or in `(π / 2, π)` lie on neither quarter arc.
-/

open Set OnePoint
open scoped Manifold ContDiff

noncomputable section

namespace BoundaryCoordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n m : ℕ}

/-- The holes of `c` with the indices `e 0, …, e (m - 1)`, numbered by `e`. -/
def comapEmbedding (c : BoundaryCoordinates X n) (e : Fin m ↪ Fin n) : BoundaryCoordinates X m where
  point i := c.point (e i)
  coord i := c.coord (e i)
  coord_mem i := c.coord_mem (e i)
  point_mem i := c.point_mem (e i)
  coord_point i := c.coord_point (e i)
  closedBall_subset i := c.closedBall_subset (e i)
  pairwise_disjoint _ _ hij := c.pairwise_disjoint (e.injective.ne hij)

/-- The boundary circles of the kept holes are those of `c`. -/
theorem comapEmbedding_boundaryParam (c : BoundaryCoordinates X n) (e : Fin m ↪ Fin n) (i : Fin m)
    (ζ : Circle) : (c.comapEmbedding e).boundaryParam i ζ = c.boundaryParam (e i) ζ :=
  rfl

end BoundaryCoordinates

namespace SphereFourDiscs

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Two coordinatised holes of the Riemann sphere: the closed unit discs around `0` and `3`. -/
def twoDiscs : BoundaryCoordinates (OnePoint ℂ) 2 :=
  fourDiscs.comapEmbedding (Fin.castLEEmb (by norm_num))

/-- One coordinatised hole of the Riemann sphere: the closed unit disc around `6`. -/
def oneDisc : BoundaryCoordinates (OnePoint ℂ) 1 :=
  fourDiscs.comapEmbedding ⟨fun _ => 2, fun a b _ => Subsingleton.elim a b⟩

/-- The two boundary circles of `twoDiscs` are `ζ ↦ ζ⁻¹` and `ζ ↦ 3 + ζ⁻¹`. -/
theorem twoDiscs_boundaryParam (ζ : Circle) :
    twoDiscs.boundaryParam 0 ζ = (((ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) ∧
      twoDiscs.boundaryParam 1 ζ = ((3 + (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) := by
  constructor
  · refine (fourDiscs_boundaryParam 0 ζ).trans ?_
    rw [centre_zero, zero_add]
  · refine (fourDiscs_boundaryParam 1 ζ).trans ?_
    rw [centre_one]

/-- The boundary circle of `oneDisc` is `ζ ↦ 6 + ζ⁻¹`. -/
theorem oneDisc_boundaryParam (i : Fin 1) (ζ : Circle) :
    oneDisc.boundaryParam i ζ = ((6 + (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) := by
  refine (fourDiscs_boundaryParam 2 ζ).trans ?_
  rw [centre_two]

/-- The points of the circle with argument in `(-π / 2, 0)` or in `(π / 2, π)` lie on neither
quarter arc. -/
theorem quarterPoint_ne_exp {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) 0 ∪ Ioo (Real.pi / 2) Real.pi) (o : Fin 1 ⊕ Fin 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : quarterPoint o t ≠ Circle.exp φ := by
  obtain ⟨i, ζ, ⟨-, hfree⟩, hx⟩ := boundaryParam_exp_mem_quarterFreeSet hφ
  obtain ⟨rfl, rfl⟩ := fourDiscs.boundaryParam_eq_iff.1 hx
  exact hfree o t ht rfl

end SphereFourDiscs

/-
Maps of Euclidean 3-space in the coordinates of the coordinate cube.
-/
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking

/-!
# Coordinate balls of `ℝ³` in coordinates

The Gauss linking integral is computed for curves in `ℝ × ℝ × ℝ`, whereas framed links live in
`EuclideanSpace ℝ (Fin 3)`.  This file translates between the two: the standard ball of the skein
relations is the coordinate cube `GaussLinking.cube`, and a map `φ` of Euclidean 3-space becomes
the map `Skein.cubeMap φ` of `ℝ × ℝ × ℝ`.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- The point of Euclidean 3-space with the coordinates `(x, y, z)`. -/
def ofCoords3 : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | 0 => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      | 1 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      | 2 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The point with the coordinates `(x, y, z)`, written out. -/
theorem ofCoords3_apply (q : ℝ × ℝ × ℝ) : ofCoords3 q = !₂[q.1, q.2.1, q.2.2] := by
  ext i
  fin_cases i <;> rfl

/-- The coordinates of the point with the coordinates `q` are `q`. -/
@[simp]
theorem coords3_ofCoords3 (q : ℝ × ℝ × ℝ) : coords3 (ofCoords3 q) = q := by
  rw [ofCoords3_apply, coords3_apply]
  rfl

/-- A point is the point with its coordinates. -/
@[simp]
theorem ofCoords3_coords3 (x : EuclideanSpace ℝ (Fin 3)) : ofCoords3 (coords3 x) = x :=
  coords3_injective (coords3_ofCoords3 _)

/-- The point with coordinates `q` lies in the standard ball exactly when `q` lies in the
coordinate cube. -/
theorem ofCoords3_mem_standardBall {q : ℝ × ℝ × ℝ} : ofCoords3 q ∈ standardBall ↔ q ∈ cube := by
  rw [mem_standardBall_iff, ofCoords3_apply]
  rfl

/-- A point lies in the standard ball exactly when its coordinates lie in the coordinate cube. -/
theorem coords3_mem_cube {x : EuclideanSpace ℝ (Fin 3)} : coords3 x ∈ cube ↔ x ∈ standardBall := by
  rw [← ofCoords3_mem_standardBall, ofCoords3_coords3]

/-- A map of Euclidean 3-space, in coordinates. -/
def cubeMap (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  coords3 (φ (ofCoords3 q))

/-- The map in coordinates, at the coordinates of a point. -/
@[simp]
theorem cubeMap_coords3 (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : cubeMap φ (coords3 x) = coords3 (φ x) := by
  rw [cubeMap, ofCoords3_coords3]

/-- A map of class `Cⁿ` is of class `Cⁿ` in coordinates. -/
theorem contDiff_cubeMap {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) : ContDiff ℝ n (cubeMap φ) :=
  coords3.contDiff.comp (hφ.comp ofCoords3.contDiff)

/-- A map which is injective on the standard ball is injective on the coordinate cube, in
coordinates. -/
theorem injOn_cubeMap {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : InjOn φ standardBall) : InjOn (cubeMap φ) cube := by
  intro p hp q hq h
  have h1 := hφ (ofCoords3_mem_standardBall.2 hp) (ofCoords3_mem_standardBall.2 hq)
    (coords3_injective h)
  have h2 := congrArg coords3 h1
  rwa [coords3_ofCoords3, coords3_ofCoords3] at h2

/-- The image of the coordinate cube under the map in coordinates is the image of the standard
ball, in coordinates. -/
theorem mem_image_cubeMap_cube {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} : coords3 x ∈ cubeMap φ '' cube ↔ x ∈ φ '' standardBall := by
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨ofCoords3 q, ofCoords3_mem_standardBall.2 hq, coords3_injective h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨coords3 y, coords3_mem_cube.2 hy, cubeMap_coords3 φ y⟩

end Skein

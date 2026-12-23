/-
Generic heights along a perturbed family of plane curves: the systems of equations on jets that
describe critical points of the height, crossings at critical points and nodes at one height.
-/
import Canon.Lemmas.Reidemeister.Smooth.MultiJet

/-!
# Generic heights of a family of plane curves

The second coordinate of the plane is read as a height.  A point of a plane curve is *critical*
when the velocity there is horizontal; the *nodes* of a family of plane curves at a time are its
critical points and its double points.  This file adds to the generic properties of
`Reidemeister.Smooth.GenericJetsOn` those that concern the height, as systems of linear equations
on the jets of the curves at finitely many points, and shows that almost every perturbation of a
family has them (`Reidemeister.Smooth.ae_heightJetsOn`).

In a one-parameter family the following happen at isolated times, and are then nondegenerate
zeros of a system with as many equations as unknowns:

* a critical point with vanishing second derivative of the height (`flatCritSys`);
* a double point one of whose branches is critical (`crossCritSys`);
* two nodes at one height: two critical points (`critLevelCritSys`), a double point and a
  critical point (`crossLevelCritSys`), two double points (`crossLevelCrossSys`).

The other systems have more equations than unknowns and have no zeros: a degenerate event of one
of these kinds, a cusp, a tangency or a triple point with a horizontal branch, a node at the
height of a degenerate point, and three nodes at one height.

## Main definitions and results

* `Reidemeister.Smooth.hgtL`, `Reidemeister.Smooth.vert`: the height and the vertical vectors.
* `Reidemeister.Smooth.HeightJetsOn`: the generic properties of the heights of a family.
* `Reidemeister.Smooth.ae_heightJetsOn`: almost every perturbation has them at the good points.
-/

open scoped BigOperators Topology ContDiff
open MeasureTheory

namespace Reidemeister.Smooth

/-- The height of a vector of the plane: its second coordinate. -/
noncomputable def hgtL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

/-- The height of a vector is its second coordinate. -/
theorem hgtL_apply (v : EuclideanSpace ℝ (Fin 2)) : hgtL v = v 1 := rfl

/-- The vertical vector of height `r`. -/
noncomputable def vert (r : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) r

/-- The height of a vertical vector. -/
@[simp]
theorem hgtL_vert (r : ℝ) : hgtL (vert r) = r := by simp [hgtL, vert]

/-! ### The systems with as many equations as unknowns -/

/-- The system of a critical point at which the second derivative of the height vanishes. -/
noncomputable def flatCritSys : (Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod (hgtL.comp (jetCoord 0 2))

/-- The system of a double point whose first branch is critical. -/
noncomputable def crossCritSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod (hgtL.comp (jetCoord 0 1))

/-- The system of two critical points at one height. -/
noncomputable def critLevelCritSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    ℝ × ℝ × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod ((hgtL.comp (jetCoord 1 1)).prod
    (hgtL.comp (jetCoord 0 0 - jetCoord 1 0)))

/-- The system of a double point, at the first two points, and a critical point, the third point,
at one height. -/
noncomputable def crossLevelCritSys : (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((hgtL.comp (jetCoord 2 1)).prod
    (hgtL.comp (jetCoord 0 0 - jetCoord 2 0)))

/-- The system of two double points at one height. -/
noncomputable def crossLevelCrossSys : (Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((jetCoord 2 0 - jetCoord 3 0).prod
    (hgtL.comp (jetCoord 0 0 - jetCoord 2 0)))

/-! ### The systems with more equations than unknowns: one point of the plane -/

/-- The system of a double point whose first branch has a critical point with vanishing second
derivative of the height. -/
noncomputable def crossFlatCritSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((hgtL.comp (jetCoord 0 1)).prod
    (hgtL.comp (jetCoord 0 2)))

/-- The system of a cusp with horizontal acceleration. -/
noncomputable def cuspFlatSys : (Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (jetCoord 0 1).prod (hgtL.comp (jetCoord 0 2))

/-- The system of a double point both of whose branches are critical; a tangency with a
horizontal tangent is one. -/
noncomputable def crossCritCritSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((hgtL.comp (jetCoord 0 1)).prod
    (hgtL.comp (jetCoord 1 1)))

/-- The system of a triple point whose first branch is critical. -/
noncomputable def tripleCritSys : (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((jetCoord 1 0 - jetCoord 2 0).prod
    (hgtL.comp (jetCoord 0 1)))

/-! ### The systems with more equations than unknowns: a node at the height of a degenerate
point -/

/-- The system of a critical point with vanishing second derivative of the height, the first
point, and a critical point at the same height. -/
noncomputable def flatCritLevelCritSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    ℝ × ℝ × ℝ × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod ((hgtL.comp (jetCoord 0 2)).prod
    ((hgtL.comp (jetCoord 1 1)).prod (hgtL.comp (jetCoord 0 0 - jetCoord 1 0))))

/-- The system of a critical point with vanishing second derivative of the height, the first
point, and a double point at the same height. -/
noncomputable def flatCritLevelCrossSys : (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    ℝ × ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod ((hgtL.comp (jetCoord 0 2)).prod
    ((jetCoord 1 0 - jetCoord 2 0).prod (hgtL.comp (jetCoord 0 0 - jetCoord 1 0))))

/-- The system of a double point whose first branch is critical and a critical point, the third
point, at the same height. -/
noncomputable def crossCritLevelCritSys : (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ × ℝ × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((hgtL.comp (jetCoord 0 1)).prod
    ((hgtL.comp (jetCoord 2 1)).prod (hgtL.comp (jetCoord 0 0 - jetCoord 2 0))))

/-- The system of a double point whose first branch is critical and a second double point at the
same height. -/
noncomputable def crossCritLevelCrossSys : (Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((hgtL.comp (jetCoord 0 1)).prod
    ((jetCoord 2 0 - jetCoord 3 0).prod (hgtL.comp (jetCoord 0 0 - jetCoord 2 0))))

/-- The system of a cusp, the first point, and a critical point at the same height. -/
noncomputable def cuspLevelCritSys : (Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × ℝ × ℝ :=
  (jetCoord 0 1).prod ((hgtL.comp (jetCoord 1 1)).prod
    (hgtL.comp (jetCoord 0 0 - jetCoord 1 0)))

/-- The system of a cusp, the first point, and a double point at the same height. -/
noncomputable def cuspLevelCrossSys : (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (jetCoord 0 1).prod ((jetCoord 1 0 - jetCoord 2 0).prod
    (hgtL.comp (jetCoord 0 0 - jetCoord 1 0)))

/-- The velocity at the first point, for the systems of a tangency and a node at one height. -/
noncomputable def levelTanA (k : ℕ) : Fin 1 →
    (Fin (k + 2) → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 0 1

/-- The velocity at the second point, for the systems of a tangency and a node at one height. -/
noncomputable def levelTanB (k : ℕ) : Fin 1 →
    (Fin (k + 2) → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fun _ => jetCoord 1 1

/-- The system of a triple point and a critical point, the fourth point, at the same height. -/
noncomputable def tripleLevelCritSys : (Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((jetCoord 1 0 - jetCoord 2 0).prod
    ((hgtL.comp (jetCoord 3 1)).prod (hgtL.comp (jetCoord 0 0 - jetCoord 3 0))))

/-- The system of a triple point and a double point at the same height. -/
noncomputable def tripleLevelCrossSys : (Fin 5 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((jetCoord 1 0 - jetCoord 2 0).prod
    ((jetCoord 3 0 - jetCoord 4 0).prod (hgtL.comp (jetCoord 0 0 - jetCoord 3 0))))

/-! ### The systems with more equations than unknowns: three nodes at one height -/

/-- The system of three critical points at one height. -/
noncomputable def critLevel3Sys : (Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod ((hgtL.comp (jetCoord 1 1)).prod
    ((hgtL.comp (jetCoord 2 1)).prod ((hgtL.comp (jetCoord 0 0 - jetCoord 1 0)).prod
      (hgtL.comp (jetCoord 0 0 - jetCoord 2 0)))))

/-- The system of two critical points, the first two points, and a double point at one height. -/
noncomputable def critCritLevelCrossSys : (Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod ((hgtL.comp (jetCoord 1 1)).prod
    ((hgtL.comp (jetCoord 0 0 - jetCoord 1 0)).prod ((jetCoord 2 0 - jetCoord 3 0).prod
      (hgtL.comp (jetCoord 0 0 - jetCoord 2 0)))))

/-- The system of a critical point, the first point, and two double points at one height. -/
noncomputable def critLevelCrossCrossSys : (Fin 5 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ :=
  (hgtL.comp (jetCoord 0 1)).prod ((jetCoord 1 0 - jetCoord 2 0).prod
    ((jetCoord 3 0 - jetCoord 4 0).prod ((hgtL.comp (jetCoord 0 0 - jetCoord 1 0)).prod
      (hgtL.comp (jetCoord 0 0 - jetCoord 3 0)))))

/-- The system of three double points at one height. -/
noncomputable def crossLevel3Sys : (Fin 6 → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ :=
  (jetCoord 0 0 - jetCoord 1 0).prod ((jetCoord 2 0 - jetCoord 3 0).prod
    ((jetCoord 4 0 - jetCoord 5 0).prod ((hgtL.comp (jetCoord 0 0 - jetCoord 2 0)).prod
      (hgtL.comp (jetCoord 0 0 - jetCoord 4 0)))))

/-! ### The systems are onto -/

/-- The system of a flat critical point is onto. -/
theorem surjective_flatCritSys : Function.Surjective flatCritSys := by
  rintro ⟨a, b⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 0 2 (vert b),
    by simp [flatCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a double point with a critical branch is onto. -/
theorem surjective_crossCritSys : Function.Surjective crossCritSys := by
  rintro ⟨y, a⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 0 1 (vert a),
    by simp [crossCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of two critical points at one height is onto. -/
theorem surjective_critLevelCritSys : Function.Surjective critLevelCritSys := by
  rintro ⟨a, b, r⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 1 1 (vert b) + jetSingle 0 0 (vert r),
    by simp [critLevelCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a double point and a critical point at one height is onto. -/
theorem surjective_crossLevelCritSys : Function.Surjective crossLevelCritSys := by
  rintro ⟨y, a, r⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 2 1 (vert a) + jetSingle 2 0 (vert (-r)),
    by simp [crossLevelCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of two double points at one height is onto. -/
theorem surjective_crossLevelCrossSys : Function.Surjective crossLevelCrossSys := by
  rintro ⟨y, z, r⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 2 0 (vert (-r)) + jetSingle 3 0 (vert (-r) - z),
    by simp [crossLevelCrossSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a double point with a flat critical branch is onto. -/
theorem surjective_crossFlatCritSys : Function.Surjective crossFlatCritSys := by
  rintro ⟨y, a, b⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 0 1 (vert a) + jetSingle 0 2 (vert b),
    by simp [crossFlatCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a cusp with horizontal acceleration is onto. -/
theorem surjective_cuspFlatSys : Function.Surjective cuspFlatSys := by
  rintro ⟨y, b⟩
  exact ⟨jetSingle 0 1 y + jetSingle 0 2 (vert b),
    by simp [cuspFlatSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a double point with two critical branches is onto. -/
theorem surjective_crossCritCritSys : Function.Surjective crossCritCritSys := by
  rintro ⟨y, a, b⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 0 1 (vert a) + jetSingle 1 1 (vert b),
    by simp [crossCritCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a triple point with a critical branch is onto. -/
theorem surjective_tripleCritSys : Function.Surjective tripleCritSys := by
  rintro ⟨y, z, a⟩
  exact ⟨jetSingle 0 0 (y + z) + jetSingle 1 0 z + jetSingle 0 1 (vert a),
    by simp [tripleCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a flat critical point and a critical point at one height is onto. -/
theorem surjective_flatCritLevelCritSys : Function.Surjective flatCritLevelCritSys := by
  rintro ⟨a, b, d, r⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 0 2 (vert b) + jetSingle 1 1 (vert d) +
      jetSingle 0 0 (vert r),
    by simp [flatCritLevelCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a flat critical point and a double point at one height is onto. -/
theorem surjective_flatCritLevelCrossSys : Function.Surjective flatCritLevelCrossSys := by
  rintro ⟨a, b, y, r⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 0 2 (vert b) + jetSingle 2 0 (-y) +
      jetSingle 0 0 (vert r),
    by simp [flatCritLevelCrossSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a double point with a critical branch and a critical point at one height is
onto. -/
theorem surjective_crossCritLevelCritSys : Function.Surjective crossCritLevelCritSys := by
  rintro ⟨y, a, b, r⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 0 1 (vert a) + jetSingle 2 1 (vert b) +
      jetSingle 2 0 (vert (-r)),
    by simp [crossCritLevelCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a double point with a critical branch and a double point at one height is
onto. -/
theorem surjective_crossCritLevelCrossSys : Function.Surjective crossCritLevelCrossSys := by
  rintro ⟨y, a, z, r⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 0 1 (vert a) + jetSingle 2 0 (vert (-r)) +
      jetSingle 3 0 (vert (-r) - z),
    by simp [crossCritLevelCrossSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a cusp and a critical point at one height is onto. -/
theorem surjective_cuspLevelCritSys : Function.Surjective cuspLevelCritSys := by
  rintro ⟨y, a, r⟩
  exact ⟨jetSingle 0 1 y + jetSingle 1 1 (vert a) + jetSingle 0 0 (vert r),
    by simp [cuspLevelCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a cusp and a double point at one height is onto. -/
theorem surjective_cuspLevelCrossSys : Function.Surjective cuspLevelCrossSys := by
  rintro ⟨y, z, r⟩
  exact ⟨jetSingle 0 1 y + jetSingle 2 0 (-z) + jetSingle 0 0 (vert r),
    by simp [cuspLevelCrossSys, jetCoord_apply, jetSingle_apply]⟩

/-- The linear data of the system of a tangency and a critical point at one height are
independent. -/
theorem surjective_tangencyLevelCrit_data :
    Function.Surjective fun J : Fin (1 + 2) → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (crossLevelCritSys J, fun r : Fin 1 => (levelTanA 1 r J, levelTanB 1 r J)) := by
  rintro ⟨⟨y, a, r⟩, w⟩
  refine ⟨jetSingle 1 0 (-y) + jetSingle 2 1 (vert a) + jetSingle 2 0 (vert (-r)) +
    jetSingle 0 1 (w 0).1 + jetSingle 1 1 (w 0).2, Prod.ext ?_ ?_⟩
  · simp [crossLevelCritSys, jetCoord_apply, jetSingle_apply]
  · funext s
    have hs : s = 0 := Subsingleton.elim _ _
    subst hs
    simp [levelTanA, levelTanB, jetCoord_apply, jetSingle_apply]

/-- The linear data of the system of a tangency and a double point at one height are
independent. -/
theorem surjective_tangencyLevelCross_data :
    Function.Surjective fun J : Fin (2 + 2) → Fin 4 → EuclideanSpace ℝ (Fin 2) =>
      (crossLevelCrossSys J, fun r : Fin 1 => (levelTanA 2 r J, levelTanB 2 r J)) := by
  rintro ⟨⟨y, z, r⟩, w⟩
  refine ⟨jetSingle 1 0 (-y) + jetSingle 2 0 (vert (-r)) + jetSingle 3 0 (vert (-r) - z) +
    jetSingle 0 1 (w 0).1 + jetSingle 1 1 (w 0).2, Prod.ext ?_ ?_⟩
  · simp [crossLevelCrossSys, jetCoord_apply, jetSingle_apply]
  · funext s
    have hs : s = 0 := Subsingleton.elim _ _
    subst hs
    simp [levelTanA, levelTanB, jetCoord_apply, jetSingle_apply]

/-- The system of a triple point and a critical point at one height is onto. -/
theorem surjective_tripleLevelCritSys : Function.Surjective tripleLevelCritSys := by
  rintro ⟨y, z, a, r⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 2 0 (-y - z) + jetSingle 3 1 (vert a) +
      jetSingle 3 0 (vert (-r)),
    by simp [tripleLevelCritSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a triple point and a double point at one height is onto. -/
theorem surjective_tripleLevelCrossSys : Function.Surjective tripleLevelCrossSys := by
  rintro ⟨y, z, w, r⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 2 0 (-y - z) + jetSingle 3 0 (vert (-r)) +
      jetSingle 4 0 (vert (-r) - w),
    by simp [tripleLevelCrossSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of three critical points at one height is onto. -/
theorem surjective_critLevel3Sys : Function.Surjective critLevel3Sys := by
  rintro ⟨a, b, d, r, s⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 1 1 (vert b) + jetSingle 2 1 (vert d) +
      jetSingle 1 0 (vert (-r)) + jetSingle 2 0 (vert (-s)),
    by simp [critLevel3Sys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of two critical points and a double point at one height is onto. -/
theorem surjective_critCritLevelCrossSys : Function.Surjective critCritLevelCrossSys := by
  rintro ⟨a, b, r, y, s⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 1 1 (vert b) + jetSingle 1 0 (vert (-r)) +
      jetSingle 2 0 (vert (-s)) + jetSingle 3 0 (vert (-s) - y),
    by simp [critCritLevelCrossSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of a critical point and two double points at one height is onto. -/
theorem surjective_critLevelCrossCrossSys : Function.Surjective critLevelCrossCrossSys := by
  rintro ⟨a, y, z, r, s⟩
  exact ⟨jetSingle 0 1 (vert a) + jetSingle 1 0 (vert (-r)) + jetSingle 2 0 (vert (-r) - y) +
      jetSingle 3 0 (vert (-s)) + jetSingle 4 0 (vert (-s) - z),
    by simp [critLevelCrossCrossSys, jetCoord_apply, jetSingle_apply]⟩

/-- The system of three double points at one height is onto. -/
theorem surjective_crossLevel3Sys : Function.Surjective crossLevel3Sys := by
  rintro ⟨y, z, w, r, s⟩
  exact ⟨jetSingle 1 0 (-y) + jetSingle 2 0 (vert (-r)) + jetSingle 3 0 (vert (-r) - z) +
      jetSingle 4 0 (vert (-s)) + jetSingle 5 0 (vert (-s) - w),
    by simp [crossLevel3Sys, jetCoord_apply, jetSingle_apply]⟩

/-! ### The generic properties of the heights -/

section Generic

variable {ι : Type*}

/-- The generic properties of the heights of a family `c` of plane curves, in terms of systems of
equations on jets, at the families of parameter points singled out by the predicate `P`
(`P k κ x` for the `k` points `(κ l, x.2 l)` at the time `x.1`).

The zeros of five systems are nondegenerate: a critical point with vanishing second derivative of
the height, a double point with a critical branch, and two nodes at one height (two critical
points, a double point and a critical point, two double points).  The other systems have no
zeros: a double point with a critical branch whose second derivative of the height vanishes or
whose other branch is critical as well, a cusp with horizontal acceleration, a triple point with
a critical branch, a node at the height of a degenerate point (a flat critical point, a double
point with a critical branch, a cusp, a tangency, a triple point), and three nodes at one
height. -/
structure HeightJetsOn (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2))
    (P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop) : Prop where
  /-- Critical points with vanishing second derivative of the height are nondegenerate. -/
  flatCrit : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), P 1 κ x →
    flatCritSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => flatCritSys (jets c κ x)) x)
  /-- Double points with a critical branch are nondegenerate. -/
  crossCrit : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    crossCritSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => crossCritSys (jets c κ x)) x)
  /-- Two critical points at one height are a nondegenerate zero. -/
  critLevelCrit : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    critLevelCritSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => critLevelCritSys (jets c κ x)) x)
  /-- A double point and a critical point at one height are a nondegenerate zero. -/
  crossLevelCrit : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x →
    crossLevelCritSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => crossLevelCritSys (jets c κ x)) x)
  /-- Two double points at one height are a nondegenerate zero. -/
  crossLevelCross : ∀ (κ : Fin 4 → ι) (x : ℝ × (Fin 4 → ℝ)), P 4 κ x →
    crossLevelCrossSys (jets c κ x) = 0 →
    Function.Injective (fderiv ℝ (fun x => crossLevelCrossSys (jets c κ x)) x)
  /-- No double point has a critical branch with vanishing second derivative of the height. -/
  crossFlatCrit : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    crossFlatCritSys (jets c κ x) ≠ 0
  /-- No cusp has a horizontal acceleration. -/
  cuspFlat : ∀ (κ : Fin 1 → ι) (x : ℝ × (Fin 1 → ℝ)), P 1 κ x → cuspFlatSys (jets c κ x) ≠ 0
  /-- No double point has two critical branches. -/
  crossCritCrit : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    crossCritCritSys (jets c κ x) ≠ 0
  /-- No triple point has a critical branch. -/
  tripleCrit : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x →
    tripleCritSys (jets c κ x) ≠ 0
  /-- No critical point lies at the height of a flat critical point. -/
  flatCritLevelCrit : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    flatCritLevelCritSys (jets c κ x) ≠ 0
  /-- No double point lies at the height of a flat critical point. -/
  flatCritLevelCross : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x →
    flatCritLevelCrossSys (jets c κ x) ≠ 0
  /-- No critical point lies at the height of a double point with a critical branch. -/
  crossCritLevelCrit : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x →
    crossCritLevelCritSys (jets c κ x) ≠ 0
  /-- No double point lies at the height of a double point with a critical branch. -/
  crossCritLevelCross : ∀ (κ : Fin 4 → ι) (x : ℝ × (Fin 4 → ℝ)), P 4 κ x →
    crossCritLevelCrossSys (jets c κ x) ≠ 0
  /-- No critical point lies at the height of a cusp. -/
  cuspLevelCrit : ∀ (κ : Fin 2 → ι) (x : ℝ × (Fin 2 → ℝ)), P 2 κ x →
    cuspLevelCritSys (jets c κ x) ≠ 0
  /-- No double point lies at the height of a cusp. -/
  cuspLevelCross : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x →
    cuspLevelCrossSys (jets c κ x) ≠ 0
  /-- No critical point lies at the height of a tangency. -/
  tangencyLevelCrit : ∀ (κ : Fin (1 + 2) → ι) (x : ℝ × (Fin (1 + 2) → ℝ)), P (1 + 2) κ x →
    jets c κ x ∈ detDomain (levelTanA 1) (levelTanB 1) →
    detSystem crossLevelCritSys (levelTanA 1) (levelTanB 1) (jets c κ x) ≠ 0
  /-- No double point lies at the height of a tangency. -/
  tangencyLevelCross : ∀ (κ : Fin (2 + 2) → ι) (x : ℝ × (Fin (2 + 2) → ℝ)), P (2 + 2) κ x →
    jets c κ x ∈ detDomain (levelTanA 2) (levelTanB 2) →
    detSystem crossLevelCrossSys (levelTanA 2) (levelTanB 2) (jets c κ x) ≠ 0
  /-- No critical point lies at the height of a triple point. -/
  tripleLevelCrit : ∀ (κ : Fin 4 → ι) (x : ℝ × (Fin 4 → ℝ)), P 4 κ x →
    tripleLevelCritSys (jets c κ x) ≠ 0
  /-- No double point lies at the height of a triple point. -/
  tripleLevelCross : ∀ (κ : Fin 5 → ι) (x : ℝ × (Fin 5 → ℝ)), P 5 κ x →
    tripleLevelCrossSys (jets c κ x) ≠ 0
  /-- No three critical points lie at one height. -/
  critLevel3 : ∀ (κ : Fin 3 → ι) (x : ℝ × (Fin 3 → ℝ)), P 3 κ x →
    critLevel3Sys (jets c κ x) ≠ 0
  /-- No two critical points and a double point lie at one height. -/
  critCritLevelCross : ∀ (κ : Fin 4 → ι) (x : ℝ × (Fin 4 → ℝ)), P 4 κ x →
    critCritLevelCrossSys (jets c κ x) ≠ 0
  /-- No critical point and two double points lie at one height. -/
  critLevelCrossCross : ∀ (κ : Fin 5 → ι) (x : ℝ × (Fin 5 → ℝ)), P 5 κ x →
    critLevelCrossCrossSys (jets c κ x) ≠ 0
  /-- No three double points lie at one height. -/
  crossLevel3 : ∀ (κ : Fin 6 → ι) (x : ℝ × (Fin 6 → ℝ)), P 6 κ x →
    crossLevel3Sys (jets c κ x) ≠ 0

/-- **Almost every perturbation has generic heights at the good points.**  For smooth families
`F` of space curves and `c` of plane curves and a smooth damping function `θ`, the perturbed
family `pertCurve S D θ F c p` has the generic properties of the heights at all good families of
parameter points (the damping function and the velocities of the space curves do not vanish at
them, and the points of the space curves are pairwise distinct), for almost every coefficient
vector `p`, as soon as `S > 42` and `D ≥ 23`. -/
theorem ae_heightJetsOn [Finite ι] {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D) {θ : ℝ → ι → ℝ → ℝ}
    {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, HeightJetsOn (pertCurve S D θ F c p) fun _ κ x => GoodPts θ F κ x := by
  have hS1 : 2 * ((1 : ℕ).choose 2 + 1) < S := by norm_num [Nat.choose]; omega
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hS3 : 2 * ((3 : ℕ).choose 2 + 3) < S := by norm_num [Nat.choose]; omega
  have hS4 : 2 * ((4 : ℕ).choose 2 + 4) < S := by norm_num [Nat.choose]; omega
  have hS5 : 2 * ((5 : ℕ).choose 2 + 5) < S := by norm_num [Nat.choose]; omega
  have hS6 : 2 * ((6 : ℕ).choose 2 + 6) < S := by norm_num [Nat.choose]; omega
  have hD1 : 4 * 1 ≤ D + 1 := by omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hD3 : 4 * 3 ≤ D + 1 := by omega
  have hD4 : 4 * 4 ≤ D + 1 := by omega
  have hD5 : 4 * 5 ≤ D + 1 := by omega
  have hD6 : 4 * 6 ≤ D + 1 := by omega
  filter_upwards [
    ae_nondegenerate_linSystem hS1 hD1 hθ hF hc (by simp) flatCritSys surjective_flatCritSys μ,
    ae_nondegenerate_linSystem hS2 hD2 hθ hF hc (by simp) crossCritSys surjective_crossCritSys μ,
    ae_nondegenerate_linSystem hS2 hD2 hθ hF hc (by simp) critLevelCritSys
      surjective_critLevelCritSys μ,
    ae_nondegenerate_linSystem hS3 hD3 hθ hF hc (by simp) crossLevelCritSys
      surjective_crossLevelCritSys μ,
    ae_nondegenerate_linSystem hS4 hD4 hθ hF hc (by simp) crossLevelCrossSys
      surjective_crossLevelCrossSys μ,
    ae_ne_zero_linSystem hS2 hD2 hθ hF hc (by simp) crossFlatCritSys
      surjective_crossFlatCritSys μ,
    ae_ne_zero_linSystem hS1 hD1 hθ hF hc (by simp) cuspFlatSys surjective_cuspFlatSys μ,
    ae_ne_zero_linSystem hS2 hD2 hθ hF hc (by simp) crossCritCritSys
      surjective_crossCritCritSys μ,
    ae_ne_zero_linSystem hS3 hD3 hθ hF hc (by simp) tripleCritSys surjective_tripleCritSys μ,
    ae_ne_zero_linSystem hS2 hD2 hθ hF hc (by simp) flatCritLevelCritSys
      surjective_flatCritLevelCritSys μ,
    ae_ne_zero_linSystem hS3 hD3 hθ hF hc (by simp) flatCritLevelCrossSys
      surjective_flatCritLevelCrossSys μ,
    ae_ne_zero_linSystem hS3 hD3 hθ hF hc (by simp) crossCritLevelCritSys
      surjective_crossCritLevelCritSys μ,
    ae_ne_zero_linSystem hS4 hD4 hθ hF hc (by simp) crossCritLevelCrossSys
      surjective_crossCritLevelCrossSys μ,
    ae_ne_zero_linSystem hS2 hD2 hθ hF hc (by simp) cuspLevelCritSys
      surjective_cuspLevelCritSys μ,
    ae_ne_zero_linSystem hS3 hD3 hθ hF hc (by simp) cuspLevelCrossSys
      surjective_cuspLevelCrossSys μ,
    ae_ne_zero_detSystem (k := 1 + 2) hS3 hD3 hθ hF hc (by simp) crossLevelCritSys
      (levelTanA 1) (levelTanB 1) surjective_tangencyLevelCrit_data μ,
    ae_ne_zero_detSystem (k := 2 + 2) hS4 hD4 hθ hF hc (by simp) crossLevelCrossSys
      (levelTanA 2) (levelTanB 2) surjective_tangencyLevelCross_data μ,
    ae_ne_zero_linSystem hS4 hD4 hθ hF hc (by simp) tripleLevelCritSys
      surjective_tripleLevelCritSys μ,
    ae_ne_zero_linSystem hS5 hD5 hθ hF hc (by simp) tripleLevelCrossSys
      surjective_tripleLevelCrossSys μ,
    ae_ne_zero_linSystem hS3 hD3 hθ hF hc (by simp) critLevel3Sys surjective_critLevel3Sys μ,
    ae_ne_zero_linSystem hS4 hD4 hθ hF hc (by simp) critCritLevelCrossSys
      surjective_critCritLevelCrossSys μ,
    ae_ne_zero_linSystem hS5 hD5 hθ hF hc (by simp) critLevelCrossCrossSys
      surjective_critLevelCrossCrossSys μ,
    ae_ne_zero_linSystem hS6 hD6 hθ hF hc (by simp) crossLevel3Sys surjective_crossLevel3Sys μ]
    with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  exact
    { flatCrit := fun κ x hx h0 => h1 κ x ⟨hx, Set.mem_univ _⟩ h0
      crossCrit := fun κ x hx h0 => h2 κ x ⟨hx, Set.mem_univ _⟩ h0
      critLevelCrit := fun κ x hx h0 => h3 κ x ⟨hx, Set.mem_univ _⟩ h0
      crossLevelCrit := fun κ x hx h0 => h4 κ x ⟨hx, Set.mem_univ _⟩ h0
      crossLevelCross := fun κ x hx h0 => h5 κ x ⟨hx, Set.mem_univ _⟩ h0
      crossFlatCrit := fun κ x hx => h6 κ x ⟨hx, Set.mem_univ _⟩
      cuspFlat := fun κ x hx => h7 κ x ⟨hx, Set.mem_univ _⟩
      crossCritCrit := fun κ x hx => h8 κ x ⟨hx, Set.mem_univ _⟩
      tripleCrit := fun κ x hx => h9 κ x ⟨hx, Set.mem_univ _⟩
      flatCritLevelCrit := fun κ x hx => h10 κ x ⟨hx, Set.mem_univ _⟩
      flatCritLevelCross := fun κ x hx => h11 κ x ⟨hx, Set.mem_univ _⟩
      crossCritLevelCrit := fun κ x hx => h12 κ x ⟨hx, Set.mem_univ _⟩
      crossCritLevelCross := fun κ x hx => h13 κ x ⟨hx, Set.mem_univ _⟩
      cuspLevelCrit := fun κ x hx => h14 κ x ⟨hx, Set.mem_univ _⟩
      cuspLevelCross := fun κ x hx => h15 κ x ⟨hx, Set.mem_univ _⟩
      tangencyLevelCrit := fun κ x hx hW => h16 κ x ⟨hx, hW⟩
      tangencyLevelCross := fun κ x hx hW => h17 κ x ⟨hx, hW⟩
      tripleLevelCrit := fun κ x hx => h18 κ x ⟨hx, Set.mem_univ _⟩
      tripleLevelCross := fun κ x hx => h19 κ x ⟨hx, Set.mem_univ _⟩
      critLevel3 := fun κ x hx => h20 κ x ⟨hx, Set.mem_univ _⟩
      critCritLevelCross := fun κ x hx => h21 κ x ⟨hx, Set.mem_univ _⟩
      critLevelCrossCross := fun κ x hx => h22 κ x ⟨hx, Set.mem_univ _⟩
      crossLevel3 := fun κ x hx => h23 κ x ⟨hx, Set.mem_univ _⟩ }

end Generic

end Reidemeister.Smooth

/-
A point of the half-cylinder inside the standard collar of its boundary circle.
-/
import Canon.Lemmas.QuantumRep.HalfCylinder

/-!
# A point of the half-cylinder inside the collar

The point `(1 / 2, 1)` of the half-cylinder `[0, ∞) × S¹` lies between the boundary circle and
the level circle of height `1`: the collar `(z, t) ↦ (t, z)`, `0 ≤ t ≤ 1`, of the boundary
circle holds it.  The level circle of height `1` lies in the complement of the point, and the
thickened complement carries the framed link over that circle.

* `QuantumRep.halfCylinderPoint`: the point.
* `QuantumRep.mem_punctured_halfCylinderPoint`: the points of another height lie in the
  complement of the closure of the point.
* `QuantumRep.exists_framedLink_halfCylinder_point`: the framed link over the level circle of
  height `1` in the thickened complement.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (halfLineCoord halfLineMk)

/-- The point `(1 / 2, 1)` of the half-cylinder `[0, ∞) × S¹`, of height `1 / 2`: it lies
between the boundary circle and the level circle of height `1`. -/
def halfCylinderPoint : EuclideanHalfSpace 1 × Circle := (halfLineMk (1 / 2), 1)

/-- The point `(1 / 2, 1)` has the height `1 / 2`. -/
theorem halfLineCoord_halfCylinderPoint : halfLineCoord halfCylinderPoint.1 = 1 / 2 :=
  Manifold.halfLineCoord_mk_of_nonneg (by norm_num)

/-- A point of the half-cylinder whose height is not `1 / 2` lies in the complement of the
closure of the point `(1 / 2, 1)`. -/
theorem mem_punctured_halfCylinderPoint {p : EuclideanHalfSpace 1 × Circle}
    (hp : halfLineCoord p.1 ≠ 1 / 2) :
    p ∈ punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) := by
  rw [mem_punctured]
  intro h
  have hclosed : IsClosed {x : EuclideanHalfSpace 1 × Circle | halfLineCoord x.1 = 1 / 2} :=
    isClosed_eq (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hsub : closure ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) ⊆
      {x : EuclideanHalfSpace 1 × Circle | halfLineCoord x.1 = 1 / 2} :=
    hclosed.closure_subset_iff.2 (singleton_subset_iff.2 halfLineCoord_halfCylinderPoint)
  exact hp (hsub h)

/-- The thickening of the half-cylinder punctured at the point `(1 / 2, 1)` carries the framed
link over the level circle of height `1`, at height `0` with its vertical framing: the level
circle misses the point. -/
theorem exists_framedLink_halfCylinder_point :
    ∃ K : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) × ℝ),
      Prod.map Subtype.val id ''
          (K : Set (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) × ℝ)) =
        {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} ×ˢ Icc (-1 : ℝ) 1 :=
  exists_framedLink_halfCylinder _ fun p hp =>
    mem_punctured_halfCylinderPoint (by rw [show halfLineCoord p.1 = 1 from hp]; norm_num)

end QuantumRep

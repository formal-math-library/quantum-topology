/-
The boundary of a topological manifold, read in half-spaces cut out by the last coordinate.
-/
import Canon.TopManifold.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The boundary and the last coordinate

`TopManifold.boundary` uses Mathlib's closed half-space, cut out by the coordinate of index `0`.
The sources cut the half-space out by the last coordinate.  Exchanging the two coordinates is a
homeomorphism between the two half-spaces, so both conventions give the same boundary.

## Main results

* `TopManifold.lastHalfSpaceHomeomorph n`: the homeomorphism from the half-space `0 ≤ y_last` of
  `ℝⁿ⁺¹` onto Mathlib's half-space that exchanges the coordinates of index `0` and `n`.
* `TopManifold.mem_boundary_iff_exists_chart_last`: a point is a boundary point exactly when a
  chart with values in the half-space `0 ≤ y_last` sends it to the hyperplane `y_last = 0`.
-/

namespace TopManifold

variable {X : Type*} [TopologicalSpace X]

/-- Exchanging the coordinates of index `0` and of the last index is a homeomorphism from the
half-space of `ℝⁿ⁺¹` cut out by the last coordinate onto the half-space cut out by the coordinate
of index `0`. -/
noncomputable def lastHalfSpaceHomeomorph (n : ℕ) :
    {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)} ≃ₜ EuclideanHalfSpace (n + 1) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin (n + 1)) (Fin.last n))).toHomeomorph.subtype fun y => by
      simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The coordinate of index `0` of the image is the last coordinate. -/
theorem lastHalfSpaceHomeomorph_apply_zero (n : ℕ)
    (y : {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)}) :
    (lastHalfSpaceHomeomorph n y).1 0 = y.1 (Fin.last n) := by
  show (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin (n + 1)) (Fin.last n)) y.1) 0 = _
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The last coordinate of the preimage is the coordinate of index `0`. -/
theorem lastHalfSpaceHomeomorph_symm_apply_last (n : ℕ) (y : EuclideanHalfSpace (n + 1)) :
    ((lastHalfSpaceHomeomorph n).symm y).1 (Fin.last n) = y.1 0 := by
  show ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin (n + 1)) (Fin.last n))).symm y.1) (Fin.last n) = _
  simp [LinearIsometryEquiv.piLpCongrLeft_symm]

/-- The boundary may be read in half-spaces cut out by the last coordinate: a point is a boundary
point exactly when a homeomorphism from an open neighbourhood of it onto an open subset of the
half-space `0 ≤ y_last` sends it to the hyperplane `y_last = 0`. -/
theorem mem_boundary_iff_exists_chart_last {n : ℕ} {x : X} :
    x ∈ boundary (n + 1) X ↔
      ∃ Φ : OpenPartialHomeomorph X {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)},
        x ∈ Φ.source ∧ (Φ x).1 (Fin.last n) = 0 := by
  constructor
  · rintro ⟨Φ, hx, h0⟩
    refine ⟨Φ.transHomeomorph (lastHalfSpaceHomeomorph n).symm, hx, ?_⟩
    simpa [lastHalfSpaceHomeomorph_symm_apply_last] using h0
  · rintro ⟨Φ, hx, h0⟩
    refine ⟨Φ.transHomeomorph (lastHalfSpaceHomeomorph n), hx, ?_⟩
    simpa [lastHalfSpaceHomeomorph_apply_zero] using h0

end TopManifold

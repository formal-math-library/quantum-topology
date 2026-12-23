import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Vertical affine maps of a cylinder and of its collars

For a manifold `M` without boundary, the cylinder `M × [0, 1]` carries the maps
`(y, t) ↦ (y, a + c t)`; the same formula on `M × [0, ∞)` maps a collar of the end `M × 0` into
the cylinder. Their derivatives, and which of them are smooth, closed embeddings or open
embeddings, are in the files under `Canon/Lemmas/Manifold/CylinderMaps/`.
-/

open Set Topology Manifold Fact.Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Cylinder

variable {M : Type*}

/-- The map `(y, t) ↦ (y, a + c t)` of the cylinder `M × [0, 1]`, with the second coordinate
clamped to `[0, 1]`. -/
def affine (a c : ℝ) (p : M × Icc (0 : ℝ) 1) : M × Icc (0 : ℝ) 1 :=
  (p.1, projIcc 0 1 zero_le_one (a + c * p.2))

/-- The map `(y, t) ↦ (y, a + c t)` from `M × [0, ∞)` to the cylinder `M × [0, 1]`, with the
second coordinate clamped to `[0, 1]`. -/
def collar (a c : ℝ) (p : M × EuclideanHalfSpace 1) : M × Icc (0 : ℝ) 1 :=
  (p.1, projIcc 0 1 zero_le_one (a + c * p.2.1 0))

end Manifold.Cylinder

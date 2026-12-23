/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.ModelTriangle

/-!
# The pieces of a cut curve, read in the model triangle

A closed curve which crosses the edges of an ideal triangulation transversally is cut by them
into pieces, each the image of a path of the triangle (`Surface.IdealTriangulation.IsCutStructure`).
This file reads the pieces in the model triangle, each on the interval `[0, 1]`.

## Main definitions

* `Surface.cutArc t y j`: the piece `j` of a curve with the cut times `t` and the lifted pieces
  `y`, as an arc of the model triangle on `[0, 1]`.
-/

universe u

namespace Surface

/-- The piece `j` of a closed curve with the cut times `t` and the lifted pieces `y`, as an arc
of the model triangle: the parameter `τ ∈ [0, 1]` goes to the point of the model triangle with
the barycentric coordinates `y j (t j + τ (t (j + 1) - t j))`.  (Outside the ideal triangle the
barycentric coordinates are read as those of the centre.) -/
noncomputable def cutArc (t : ℤ → ℝ) (y : ℤ → ℝ → Fin 3 → ℝ) (j : ℤ) (τ : ℝ) : ModelTriangle.{u} :=
  IdealRealization.mkOfPlane modelTriangleSide.{u} PUnit.unit
    (y j (t j + τ * (t (j + 1) - t j)))

end Surface

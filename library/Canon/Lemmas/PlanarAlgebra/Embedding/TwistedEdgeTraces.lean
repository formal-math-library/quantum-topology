/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.TwistedEdgeModel
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# The traces of the planar algebra of two inverse edge weights

The planar star algebra of two edges with inverse weights has all the properties of a subfactor
planar algebra apart from sphericality: its two traces differ on one box with two points.

## Main results

* `PlanarEmbedding.Twisted.leftTrace_ne_rightTrace`: the two traces differ.
-/

noncomputable section

namespace PlanarEmbedding.Twisted

open ShadedPlanar

/-- The empty diagrams do not vanish. -/
theorem empty_ne_zero (s : Bool) : operations.empty s ≠ 0 := fun h =>
  one_ne_zero (α := ℂ) (congrFun (congrArg Subtype.val h) [])

/-- The spaces without points are lines. -/
theorem smul_empty (s : Bool) (x : Box (s, 0)) : x.1 [] • operations.empty s = x :=
  Subtype.ext (smul_unit s x)

/-- The scalar of a box without points is its value at the empty loop. -/
theorem scalar_eq (s : Bool) (x : Box (s, 0)) : operations.scalar s x = x.1 [] := by
  have hu : ∃! c : ℂ, c • operations.empty s = x :=
    ⟨_, smul_empty s x, fun c hc => smul_left_injective ℂ (empty_ne_zero s)
      (hc.trans (smul_empty s x).symm)⟩
  rw [Operations.scalar, dif_pos hu]
  exact hu.unique hu.exists.choose_spec (smul_empty s x)

/-- Around the right the box of the first edge counts two. -/
theorem rightTrace_edgeBox : operations.rightTrace edgeBox = 2 :=
  (scalar_eq _ _).trans eval_closeRight_edgeBox

/-- Around the left it counts an eighth. -/
theorem leftTrace_edgeBox : operations.leftTrace edgeBox = 1 / 8 :=
  (scalar_eq _ _).trans eval_closeLeft_edgeBox

/-- The two traces differ. -/
theorem leftTrace_ne_rightTrace :
    operations.leftTrace edgeBox ≠ operations.rightTrace edgeBox := by
  rw [leftTrace_edgeBox, rightTrace_edgeBox]
  norm_num

end PlanarEmbedding.Twisted

end

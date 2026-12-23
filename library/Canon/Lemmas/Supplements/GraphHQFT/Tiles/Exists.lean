/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Basic
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Tiles
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension

/-!
# Marked surfaces have tiles

## Main results

* `FurtherTheory.GraphHQFT.nonempty_tiles`: marked points have disjoint tiles.
-/

open Set HQFT FurtherTheorems.GraphHQFT
open scoped Manifold

universe v'

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- **Marked points have disjoint tiles.** -/
theorem nonempty_tiles (M : MarkedSurface X x) : Nonempty (Tiles M) := by
  obtain ⟨U, hU, hUd⟩ := M.finite_marks.t2_separation
  have hb := (HQFTExterior.finite_basepoints M.toPointedClosedManifold).isClosed
  choose f hf hfa hfU hfd using fun a : M.marks => exists_tile (M := M.toPointedClosedManifold)
    (M.sign a) (a : M.M) (V := U a ∩ M.basepointsᶜ) (((hU a).2.inter hb.isOpen_compl).mem_nhds
      ⟨(hU a).1, fun h => disjoint_left.1 M.disjoint_marks a.2 h⟩)
    (v := (show EuclideanSpace ℝ (Fin 2) from (M.direction a).someVector))
    (M.direction a).someVector_ne_zero
  refine ⟨⟨f, hf, hfa, fun a => ?_, fun a b hab => disjoint_left.2 ?_, fun a => disjoint_left.2 ?_⟩⟩
  · rw [hfd]
  · rintro _ ⟨q, -, rfl⟩ ⟨q', -, e⟩
    exact disjoint_left.1 (hUd a.2 b.2 fun h => hab (Subtype.ext h)) (hfU a q).1 (e ▸ (hfU b q').1)
  · rintro _ ⟨q, -, rfl⟩ h
    exact (hfU a q).2 h

end FurtherTheory.GraphHQFT

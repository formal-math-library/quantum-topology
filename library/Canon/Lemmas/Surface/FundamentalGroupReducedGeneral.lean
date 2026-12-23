/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.Reduced
import Canon.Lemmas.Surface.OddCut.Glued
import Canon.Lemmas.Surface.ReducedExhaustion

/-!
# The skein algebra of the group of a compact surface is reduced

For a compact connected surface `S`, orientable or not, with or without boundary, the skein
algebra over `ℂ` of the group `π₁(S, x)` has no nilpotent elements.

## Main results

* `Surface.isReduced_groupSkeinAlgebra_fundamentalGroup_of_compactSpace`

## Implementation notes

The surface has the fundamental group of a connected surface `M` without boundary, modelled on
the half-plane (`Manifold.exists_boundaryless_model_fundamentalGroup_mulEquiv`).  Every compact
subset of `M` lies in the image of a compact oriented surface under a map which glues boundary
circles (`Surface.exists_glued_domain`), the skein algebra of the fundamental group of such an
image is reduced (`Surface.IsCircleGluing.isReduced_groupSkeinAlgebra`), and a nilpotent element
of the skein algebra of `π₁(M)` already lives over a compact subset
(`CharacterVariety.GroupSkeinAlgebra.isReduced_fundamentalGroup_of_forall_isCompact`).
-/

open scoped Manifold ContDiff
open Set

namespace Surface

/-- The skein algebra over `ℂ` of the fundamental group of a compact connected surface,
orientable or not, with or without boundary, is reduced. -/
theorem isReduced_groupSkeinAlgebra_fundamentalGroup_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S] (x : S) :
    IsReduced (CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup S x)) := by
  obtain ⟨M, _, _, _, _, _, _, _, m, ⟨e⟩⟩ :=
    Manifold.exists_boundaryless_model_fundamentalGroup_mulEquiv J hE x
  refine CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract e.symm.toMonoidHom
    e.toMonoidHom (fun a => by simp) ?_
  refine CharacterVariety.GroupSkeinAlgebra.isReduced_fundamentalGroup_of_forall_isCompact m
    fun K hK _ => ?_
  obtain ⟨P, _, _, _, g, a, b, d, γfold, γtube, γfree, q, hP, hq, hKq, -⟩ :=
    exists_glued_domain hK
  exact ⟨range q, hKq, fun u => hq.isReduced_groupSkeinAlgebra hP u⟩

end Surface

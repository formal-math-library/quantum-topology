/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.GroupSkeinPresented
import Canon.Lemmas.CharacterVariety.GroupSkeinRetract
import Canon.Lemmas.FundamentalGroup.CompactExhaustion
import Canon.Lemmas.Surface.InteriorModelUnoriented

/-!
# Reducedness of the skein algebra of a fundamental group by exhaustion

A nilpotent element of the skein algebra of a fundamental group `π₁(X, x)` involves finitely many
loops and finitely many homotopies, which lie in a compact subset of `X`.  So the skein algebra
is reduced as soon as every compact subset of `X` lies in a subset whose fundamental groups have
reduced skein algebras.

The fundamental group of a compact connected surface, with or without boundary, is that of its
interior, a connected surface without boundary over the half-plane whose points lie in `Type`.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.isReduced_fundamentalGroup_of_forall_isCompact`: the
  criterion.
* `Manifold.exists_boundaryless_model_fundamentalGroup_mulEquiv`: the fundamental group of a
  compact connected surface is isomorphic to that of a connected surface without boundary over
  the half-plane.
-/

open scoped Manifold ContDiff
open Set

namespace CharacterVariety.GroupSkeinAlgebra

/-- **Reducedness by exhaustion.**  Let `X` be a space such that every compact subset of `X`
which contains the point `x` lies in a subset `U` for which the skein algebras of the fundamental
groups of `U` are reduced.  Then the skein algebra of `π₁(X, x)` is reduced. -/
theorem isReduced_fundamentalGroup_of_forall_isCompact {R : Type*} [CommRing R] {X : Type}
    [TopologicalSpace X] (x : X)
    (h : ∀ K : Set X, IsCompact K → x ∈ K → ∃ U : Set X, K ⊆ U ∧
      ∀ u : U, IsReduced (GroupSkeinAlgebra R (FundamentalGroup U u))) :
    IsReduced (GroupSkeinAlgebra R (FundamentalGroup X x)) := by
  refine isReduced_of_forall_freeGroup_factor fun k rels φ hφ => ?_
  obtain ⟨K, hK, hx, ψ, hψR, hψ⟩ := FundamentalGroup.exists_lift_subtype_of_isCompact x rels φ hφ
  obtain ⟨U, hKU, hU⟩ := h K hK hx
  refine ⟨FundamentalGroup U ⟨x, hKU hx⟩, inferInstance,
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hKU hx⟩,
    (FundamentalGroup.map (ContinuousMap.inclusion hKU) ⟨x, hx⟩).comp ψ, fun r hr => ?_,
    fun a => ?_, hU _⟩
  · exact (congrArg (FundamentalGroup.map (ContinuousMap.inclusion hKU) ⟨x, hx⟩)
      (hψR r hr)).trans (map_one _)
  · exact (FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (hψ a)

end CharacterVariety.GroupSkeinAlgebra

namespace Manifold

/-- **The fundamental group of a compact surface is that of a surface without boundary.**  For
a compact connected Hausdorff surface `F` over any model with corners and a base point `x`,
there are a connected σ-compact Hausdorff surface `M` without boundary over the half-plane
model, whose set of points lies in `Type`, and a point `m` of `M` such that `π₁(M, m)` is
isomorphic to `π₁(F, x)`: the surface `M` is a copy of the interior of `F`. -/
theorem exists_boundaryless_model_fundamentalGroup_mulEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold J ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (hE : Module.finrank ℝ E = 2) (x : F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SigmaCompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (_ : BoundarylessManifold (𝓡∂ 2) M) (m : M),
      Nonempty (FundamentalGroup M m ≃* FundamentalGroup F x) := by
  obtain ⟨y, ⟨e⟩⟩ := exists_interior_fundamentalGroup_mulEquiv (J := J) x
  obtain ⟨M, _, _, _, _, _, _, h, hh, hrange, hconn⟩ :=
    exists_interior_model_unoriented (J := J) (F := F) hE
  let g : M ≃ₜ J.interior F :=
    hh.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  obtain ⟨m₀, rfl⟩ := g.surjective y
  exact ⟨M, inferInstance, inferInstance, inferInstance, hconn inferInstance, inferInstance,
    inferInstance, inferInstance, m₀,
    ⟨(MulEquiv.ofBijective (FundamentalGroup.map (g : C(M, J.interior F)) m₀)
      (FundamentalGroup.map_homeomorph_bijective g m₀)).trans e⟩⟩

end Manifold

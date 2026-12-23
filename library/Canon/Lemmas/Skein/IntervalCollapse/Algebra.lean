/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.IntervalCollapse.Tangle
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.MullerRestrict

/-!
# The skein algebra of the points covers that of the intervals

For a collapse of the marked set `P` to `P₀` the identity of the surface is an embedding of the
marked surface with the marked points `P₀` into the one with `P`, and the homomorphism of skein
algebras it induces is surjective, as every `P`-tangle is isotopic to a `P₀`-tangle.

## Main results

* `Skein.IsIntervalCollapse.exists_algHom_surjective`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.IsIntervalCollapse

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P P₀ : Set S} {Φ : ℝ → S → S}

/-- The identity embeds the marked surface with the points into the one with the intervals. -/
theorem isMarkedEmbedding_id (h : IsIntervalCollapse o P P₀ Φ) :
    IsMarkedEmbedding o o P₀ P id where
  contMDiff := contMDiff_id
  injective := injective_id
  preserves x := Manifold.Orientation.preservesAt_id o x
  boundary _ hx := hx
  mapsTo _ hx := h.subset hx
  component x hx y hy e := by
    have e' : y ∈ connectedComponentIn P x :=
      (show connectedComponentIn P x = connectedComponentIn P y from e).symm ▸
        mem_connectedComponentIn (h.subset hy)
    rw [h.eq_of_mem_component x hx y hy e']

/-- **The skein algebra of the points maps onto that of the intervals**, a `P₀`-tangle going to
the same tangle read as a `P`-tangle. -/
theorem exists_algHom_surjective [T2Space S] (h : IsIntervalCollapse o P P₀ Φ) (R : Type*)
    [CommRing R] (q : Rˣ) :
    ∃ F : MullerSkein o P₀ R q →ₐ[R] MullerSkein o P R q, Surjective F ∧
      ∀ (T₀ : MarkedTangle (𝓡∂ 2) P₀) (T : MarkedTangle (𝓡∂ 2) P), T.1.1 = T₀.1.1 →
        F (MullerSkein.mk o P₀ R q T₀) = MullerSkein.mk o P R q T := by
  obtain ⟨F, hF⟩ := MullerSkein.exists_algHom_mapEmbedding h.isMarkedEmbedding_id R q
  have hmk : ∀ (T₀ : MarkedTangle (𝓡∂ 2) P₀) (T : MarkedTangle (𝓡∂ 2) P), T.1.1 = T₀.1.1 →
      F (MullerSkein.mk o P₀ R q T₀) = MullerSkein.mk o P R q T := fun T₀ T hT => by
    rw [hF]
    refine congrArg _ (StatedTangle.ext_of_fst_eq ?_)
    show Prod.map id id '' T₀.1.1 = T.1.1
    rw [Prod.map_id, image_id, hT]
  refine ⟨F, fun y => ?_, hmk⟩
  induction y using MullerSkein.induction_on with
  | hmk T =>
    obtain ⟨T₀, hT₀, hiso⟩ := h.exists_isotopicB T
    exact ⟨MullerSkein.mk o P₀ R q T₀,
      (hmk T₀ ⟨T₀.1, hT₀⟩ rfl).trans (MullerSkein.mk_eq_of_isotopic o P R q hiso).symm⟩
  | hzero => exact ⟨0, _root_.map_zero F⟩
  | hadd y₁ y₂ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, map_add F x₁ x₂⟩
  | hsmul r y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact ⟨r • x, map_smul F r x⟩

end Skein.IsIntervalCollapse

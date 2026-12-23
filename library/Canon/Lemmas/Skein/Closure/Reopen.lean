/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedSummand
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Skein.Splitting

/-!
# Cutting a surface and keeping a summand: the bands of the terms

Let `j : S₁ → S` cut the surface `S`, and let `i₀ : S₀ → S₁` be a summand of the cut surface
(`Skein.IsSummand`), with `i = j ∘ i₀ : S₀ → S`.  Let `θ` be a linear map of stated skein
modules which sends the class of every stated tangle transverse to the wall to the sum of the
classes of its lifts, and `C` a linear map from the stated skein module of `S₁` to that of `S₀`
which sends the class of every stated tangle to a multiple of the class of its part over `S₀`.
Then `C ∘ θ` sends the class of a stated tangle `x` transverse to the wall to a linear
combination of classes of stated tangles of `S₀` whose bands are the points of the bands of `x`
over `S₀`.

For the closure of a glued space of ideal triangles this is the step of *reopening*: the cut
along the wall of the fans followed by the contraction of the triangles of the fans carries a
stated tangle of the closure to a combination of stated tangles of the surface with the bands
of its part in the surface.

## Main statements

* `Skein.IsSummand.apply_apply_mk_mem_span_preimage`: the bands of the terms of `C (θ [x])`.
-/

open scoped Manifold ContDiff
open Set Function

universe u

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S₁ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁]
  {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {R : Type*} [CommRing R] {r : Rˣ}

/-- **The bands of the terms of a cut tangle over a summand.**  Let `i₀ : S₀ → S₁` be a summand
of the surface `S₁`, let `j : S₁ → S` and `i = j ∘ i₀`.  Let the linear map `θ` send the class
of every stated tangle of `S` transverse to the wall `W` to the sum of the classes of its lifts
to `S₁`, and let the linear map `C` send the class of every stated tangle of `S₁` to a multiple
of the class of its part over `S₀`.  Then for every stated tangle `x` of `S` transverse to the
wall, `C (θ [x])` is a linear combination of classes of stated tangles of `S₀` whose bands are
the preimage of the bands of `x` under `i`. -/
theorem IsSummand.apply_apply_mk_mem_span_preimage {i₀ : S₀ → S₁} {r₀ : S₁ → S₀}
    (h₀ : IsSummand o₀ o₁ i₀ r₀) {j : S₁ → S} {i : S₀ → S} (hi : ∀ z, j (i₀ z) = i z)
    {W : Set S} {θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r}
    (hθ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse W →
      θ (StatedSkein.mk o R r T) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁)
    {C : StatedSkein o₁ R r →ₗ[R] StatedSkein o₀ R r}
    (hC : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S₁, ∃ a : R,
      C (StatedSkein.mk o₁ R r T) = a • StatedSkein.mk o₀ R r (T.boundaryPart h₀))
    {x : StatedSurfaceTangle (𝓡∂ 2) S} (hx : x.IsWallTransverse W) :
    C (θ (StatedSkein.mk o R r x)) ∈ Submodule.span R
      {z | ∃ X : StatedSurfaceTangle (𝓡∂ 2) S₀,
        X.1.1 = Prod.map i (id : ℝ → ℝ) ⁻¹' x.1.1 ∧ StatedSkein.mk o₀ R r X = z} := by
  have h1 : θ (StatedSkein.mk o R r x) ∈
      Submodule.span R (StatedSkein.mk o₁ R r '' IsSplittingHom.lifts j x) := by
    rw [hθ x hx]
    exact finsum_mem_induction (· ∈ Submodule.span R _) (zero_mem _) (fun _ _ => add_mem)
      fun T₁ hT₁ => Submodule.subset_span ⟨T₁, hT₁, rfl⟩
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span C h1)
  rintro _ ⟨_, ⟨T₁, hT₁, rfl⟩, rfl⟩
  obtain ⟨a, ha⟩ := hC T₁
  rw [ha]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨T₁.boundaryPart h₀, ?_, rfl⟩)
  rw [StatedTangle.boundaryPart_fst, hT₁.1 (), ← preimage_comp]
  congr 1
  funext p
  exact Prod.ext (hi p.1) rfl

end Skein

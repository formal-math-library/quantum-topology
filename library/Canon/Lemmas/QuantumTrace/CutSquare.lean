/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.LiftGluing
import Canon.Lemmas.Skein.Cut.Gluing
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# Cutting along the glued edge, then along all the edges

Let the triangulated surface `(S, lam)` be glued from `(S₁, lam₁)` by gluing two of its boundary
edges (`Surface.IdealTriangulation.SelfGluing`), or from `(S₁, lam₁)` and `(S₂, lam₂)` along a
boundary edge of each (`Surface.IdealTriangulation.Gluing`), the gluing maps being smooth with
injective differentials, and let the faces of the triangulations be read on one ideal triangle
(`Surface.IdealTriangulation.IsFaceMapFamily`).  A linear map out of the stated skein module of
a triangulated surface is a *cut along the edges* here when it sends the class of every stated
tangle that is vertically transverse to all the interior edges at once to the sum, over the lifts
of the tangle to the faces, of the tensor product over the faces of the values of a fixed
function `m` on the pieces.

This file shows that cutting `S` along the glued edge and then the result along the edges of
`lam₁` (and `lam₂`) is cutting `S` along the edges of `lam`, under the identification of the
tensor powers over the faces: on the class of a tangle that is transverse to all the interior
edges of `lam` (`map_cut_mk`), and as an equality of linear maps when every stated tangle is
isotopic to such a tangle (`faceTensorEquiv_comp_eq`).

## Main statements

* `Surface.IdealTriangulation.SelfGluing.map_cut_mk`,
  `Surface.IdealTriangulation.SelfGluing.faceTensorEquiv_comp_eq`: a self-gluing.
* `Surface.IdealTriangulation.Gluing.map_cut_mk`,
  `Surface.IdealTriangulation.Gluing.faceTensorEquiv_comp_eq`: a gluing of two surfaces.
-/

open scoped Manifold ContDiff TensorProduct
open Set

universe u v w

namespace Surface.IdealTriangulation

open Skein

variable {S₁ S₂ S D : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {F₁ F₂ F : Type v} {E₁ E₂ E : Type w}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {χ₁ : F₁ → D → S₁} {χ₂ : F₂ → D → S₂} {χ : F → D → S}
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {r : Rˣ}
  {M : Type*} [AddCommGroup M] [Module R M] {m : StatedSurfaceTangle (𝓡∂ 2) D → M}

/-! ### A self-gluing -/

/-- **Cutting along the glued edge, then along the edges: a transverse tangle.**  Let `(S, lam)`
be obtained from `(S₁, lam₁)` by a self-gluing whose map is smooth with injective differentials,
let `ρ₁` be a cut of `S₁` along the edges of `lam₁`, and let the linear map `θ` send the class of
the stated tangle `K` of `S` to the sum of the classes of the stated tangles into which `K` is
cut along the glued edge.  If `K` is vertically transverse to all the interior edges of `lam` at
once, then `ρ₁ ∘ θ` sends the class of `K` to the sum over the lifts of `K` to the faces of
`lam`, read through the identification of the tensor powers over the faces. -/
theorem SelfGluing.map_cut_mk (G : SelfGluing lam₁ lam) (h₁ : lam₁.IsFaceMapFamily τ χ₁)
    (h : lam.IsFaceMapFamily τ χ) (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map x))
    {ρ₁ : StatedSkein o₁ R r →ₗ[R] ⨂[R] _ : F₁, M}
    (hρ₁ : ∀ L : StatedSurfaceTangle (𝓡∂ 2) S₁,
      (L.IsJointlyVerticallyTransverse
        fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1) →
      ρ₁ (StatedSkein.mk o₁ R r L) = ∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ L,
        PiTensorProduct.tprod R fun f => m (T₁ f))
    {θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r} {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hθ : θ (StatedSkein.mk o R r K) =
      ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L),
        StatedSkein.mk o₁ R r L)
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) :
    ρ₁ (θ (StatedSkein.mk o R r K)) =
      G.faceTensorEquiv R M (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun f => m (T₀ f)) := by
  obtain ⟨K₁, hK₁⟩ := G.exists_isSelfGluing hsm hd
    (hK.isVerticallyTransverse ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩)
  rw [G.faceTensorEquiv_finsum_lifts h₁ h m hK₁, hθ]
  refine (AddMonoidHom.map_finsum_mem _ ρ₁.toAddMonoidHom
    (StatedTangle.finite_setOf_isSelfGluing G.map K)).trans ?_
  exact finsum_mem_congr rfl fun L hL =>
    hρ₁ L (G.isJointlyVerticallyTransverse_interiorEdges hsm hd hK hL)

/-- **Cutting along the glued edge, then along the edges, is cutting along the edges.**  Let
`(S, lam)` be obtained from `(S₁, lam₁)` by a self-gluing whose map is smooth with injective
differentials, let `ρ` and `ρ₁` be cuts of `S` and `S₁` along the edges of `lam` and `lam₁`, and
let the linear map `θ` send the class of every stated tangle of `S` that is vertically transverse
to the glued edge to the sum of the classes of the stated tangles into which it is cut.  If every
stated tangle of `S` is isotopic to one that is vertically transverse to all the interior edges
of `lam` at once, then `ρ`, followed by the identification of the tensor powers over the faces,
is `ρ₁ ∘ θ`. -/
theorem SelfGluing.faceTensorEquiv_comp_eq (G : SelfGluing lam₁ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h : lam.IsFaceMapFamily τ χ)
    (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map x))
    {ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, M}
    (hρ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      (K.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) →
      ρ (StatedSkein.mk o R r K) = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun f => m (T₀ f))
    {ρ₁ : StatedSkein o₁ R r →ₗ[R] ⨂[R] _ : F₁, M}
    (hρ₁ : ∀ L : StatedSurfaceTangle (𝓡∂ 2) S₁,
      (L.IsJointlyVerticallyTransverse
        fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1) →
      ρ₁ (StatedSkein.mk o₁ R r L) = ∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ L,
        PiTensorProduct.tprod R fun f => m (T₁ f))
    {θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r}
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
      θ (StatedSkein.mk o R r K) =
        ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L),
          StatedSkein.mk o₁ R r L)
    (hspan : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsotopicB K' ∧ K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) :
    (G.faceTensorEquiv R M).toLinearMap ∘ₗ ρ = ρ₁ ∘ₗ θ := by
  refine StatedSkein.linearMap_ext o R r fun K => ?_
  obtain ⟨K', hKK', hK'⟩ := hspan K
  rw [StatedSkein.mk_eq_of_isotopic hKK', LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hρ K' hK']
  exact (G.map_cut_mk h₁ h hsm hd hρ₁ (hθ K'
    (hK'.isVerticallyTransverse ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩)) hK').symm

/-! ### A gluing of two surfaces -/

/-- **Cutting along the glued edge, then along the edges: a transverse tangle.**  Let `(S, lam)`
be glued from the oriented triangulated surfaces `(S₁, lam₁)` and `(S₂, lam₂)`, the two maps
being smooth with injective differentials, let `ρ₁` and `ρ₂` be cuts of `S₁` and `S₂` along the
edges of `lam₁` and `lam₂`, and let the linear map `θ` send the class of the stated tangle `K`
of `S` to the sum of the tensor products of the classes of the pairs of stated tangles into
which `K` is cut along the glued edge.  If `K` is vertically transverse to all the interior
edges of `lam` at once, then `(ρ₁ ⊗ ρ₂) ∘ θ` sends the class of `K` to the sum over the lifts of
`K` to the faces of `lam`, read through the identification of the tensor powers over the
faces. -/
theorem Gluing.map_cut_mk (G : Gluing lam₁ lam₂ lam) (h₁ : lam₁.IsFaceMapFamily τ χ₁)
    (h₂ : lam₂.IsFaceMapFamily τ χ₂) (h : lam.IsFaceMapFamily τ χ)
    (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hd₁ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₁ x))
    (hd₂ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₂ x))
    {ρ₁ : StatedSkein o₁ R r →ₗ[R] ⨂[R] _ : F₁, M}
    (hρ₁ : ∀ L : StatedSurfaceTangle (𝓡∂ 2) S₁,
      (L.IsJointlyVerticallyTransverse
        fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1) →
      ρ₁ (StatedSkein.mk o₁ R r L) = ∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ L,
        PiTensorProduct.tprod R fun f => m (T₁ f))
    {ρ₂ : StatedSkein o₂ R r →ₗ[R] ⨂[R] _ : F₂, M}
    (hρ₂ : ∀ L : StatedSurfaceTangle (𝓡∂ 2) S₂,
      (L.IsJointlyVerticallyTransverse
        fun e : {e : E₂ // ¬ lam₂.IsBoundaryEdge e} => lam₂.edgeSet e.1) →
      ρ₂ (StatedSkein.mk o₂ R r L) = ∑ᶠ T₂ ∈ IsTriangularDecomposition.lifts χ₂ L,
        PiTensorProduct.tprod R fun f => m (T₂ f))
    {θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r}
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hθ : θ (StatedSkein.mk o R r K) =
      ∑ᶠ (q : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂)
        (_ : K.IsGluing G.map₁ G.map₂ q.1 q.2),
        StatedSkein.mk o₁ R r q.1 ⊗ₜ[R] StatedSkein.mk o₂ R r q.2)
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) :
    TensorProduct.map ρ₁ ρ₂ (θ (StatedSkein.mk o R r K)) =
      G.faceTensorEquiv R M (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun f => m (T₀ f)) := by
  obtain ⟨K₁, K₂, hK₁₂⟩ := G.exists_isGluing o₁ o₂ hsm₁ hsm₂ hd₁ hd₂
    (hK.isVerticallyTransverse ⟨G.edgeMap₁ G.edge₁, G.not_isBoundaryEdge_glued⟩)
  rw [G.faceTensorEquiv_finsum_lifts h₁ h₂ h m hK₁₂, hθ]
  refine (AddMonoidHom.map_finsum_mem _ (TensorProduct.map ρ₁ ρ₂).toAddMonoidHom
    (StatedTangle.finite_setOf_isGluing G.map₁ G.map₂ K)).trans ?_
  refine finsum_mem_congr rfl fun q hq => ?_
  obtain ⟨hq₁, hq₂⟩ := G.isJointlyVerticallyTransverse_interiorEdges o₁ o₂ hsm₁ hsm₂ hd₁ hd₂
    hK hq
  change TensorProduct.map ρ₁ ρ₂ (StatedSkein.mk o₁ R r q.1 ⊗ₜ[R] StatedSkein.mk o₂ R r q.2) = _
  rw [TensorProduct.map_tmul, hρ₁ q.1 hq₁, hρ₂ q.2 hq₂]

/-- **Cutting along the glued edge, then along the edges, is cutting along the edges.**  Let
`(S, lam)` be glued from the oriented triangulated surfaces `(S₁, lam₁)` and `(S₂, lam₂)`, the
two maps being smooth with injective differentials, let `ρ`, `ρ₁` and `ρ₂` be cuts of `S`, `S₁`
and `S₂` along the edges of `lam`, `lam₁` and `lam₂`, and let the linear map `θ` send the class
of every stated tangle of `S` that is vertically transverse to the glued edge to the sum of the
tensor products of the classes of the pairs of stated tangles into which it is cut.  If every
stated tangle of `S` is isotopic to one that is vertically transverse to all the interior edges
of `lam` at once, then `ρ`, followed by the identification of the tensor powers over the faces,
is `(ρ₁ ⊗ ρ₂) ∘ θ`. -/
theorem Gluing.faceTensorEquiv_comp_eq (G : Gluing lam₁ lam₂ lam)
    (h₁ : lam₁.IsFaceMapFamily τ χ₁) (h₂ : lam₂.IsFaceMapFamily τ χ₂)
    (h : lam.IsFaceMapFamily τ χ)
    (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hd₁ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₁ x))
    (hd₂ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₂ x))
    {ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, M}
    (hρ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      (K.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) →
      ρ (StatedSkein.mk o R r K) = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
        PiTensorProduct.tprod R fun f => m (T₀ f))
    {ρ₁ : StatedSkein o₁ R r →ₗ[R] ⨂[R] _ : F₁, M}
    (hρ₁ : ∀ L : StatedSurfaceTangle (𝓡∂ 2) S₁,
      (L.IsJointlyVerticallyTransverse
        fun e : {e : E₁ // ¬ lam₁.IsBoundaryEdge e} => lam₁.edgeSet e.1) →
      ρ₁ (StatedSkein.mk o₁ R r L) = ∑ᶠ T₁ ∈ IsTriangularDecomposition.lifts χ₁ L,
        PiTensorProduct.tprod R fun f => m (T₁ f))
    {ρ₂ : StatedSkein o₂ R r →ₗ[R] ⨂[R] _ : F₂, M}
    (hρ₂ : ∀ L : StatedSurfaceTangle (𝓡∂ 2) S₂,
      (L.IsJointlyVerticallyTransverse
        fun e : {e : E₂ // ¬ lam₂.IsBoundaryEdge e} => lam₂.edgeSet e.1) →
      ρ₂ (StatedSkein.mk o₂ R r L) = ∑ᶠ T₂ ∈ IsTriangularDecomposition.lifts χ₂ L,
        PiTensorProduct.tprod R fun f => m (T₂ f))
    {θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r}
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap₁ G.edge₁)) →
      θ (StatedSkein.mk o R r K) =
        ∑ᶠ (q : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂)
          (_ : K.IsGluing G.map₁ G.map₂ q.1 q.2),
          StatedSkein.mk o₁ R r q.1 ⊗ₜ[R] StatedSkein.mk o₂ R r q.2)
    (hspan : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S,
      K.IsotopicB K' ∧ K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) :
    (G.faceTensorEquiv R M).toLinearMap ∘ₗ ρ = TensorProduct.map ρ₁ ρ₂ ∘ₗ θ := by
  refine StatedSkein.linearMap_ext o R r fun K => ?_
  obtain ⟨K', hKK', hK'⟩ := hspan K
  rw [StatedSkein.mk_eq_of_isotopic hKK', LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hρ K' hK']
  exact (G.map_cut_mk h₁ h₂ h hsm₁ hsm₂ hd₁ hd₂ hρ₁ hρ₂ (hθ K'
    (hK'.isVerticallyTransverse ⟨G.edgeMap₁ G.edge₁, G.not_isBoundaryEdge_glued⟩)) hK').symm

end Surface.IdealTriangulation

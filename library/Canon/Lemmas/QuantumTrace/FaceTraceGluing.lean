/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.FaceCut
import Canon.Lemmas.QuantumTrace.FaceTraceStateSum
import Canon.Lemmas.QuantumTrace.GluingCut

/-!
# The State Sum Property of the face traces, for every tangle that can be cut

A face trace of a triangulated surface (`Skein.IsFaceTrace`) is the tensor power of the triangle
trace applied to the triangular decomposition.  This file proves the two clauses of the State
Sum Property of `Skein.IsQuantumTrace` for face traces, for a smooth gluing of triangulated
surfaces that preserves the orientations and for every stated tangle that the gluing cuts into
pieces, whether it crosses the glued edge transversally or not.

One fact of the theory of stated tangles and walls enters as a hypothesis, `hθ`, the cut along
the glued edge: a linear map from the stated skein module of the glued surface to that of the
surface before the gluing (for two surfaces: of their disjoint union) which sends the class of
every stated tangle that has a lift to the sum of the classes of its lifts
(`Skein.IsSplittingHom.lifts`).

The proof puts together the State Sum Property on one tangle
(`Skein.IsFaceTrace.balancedHom_eq_selfStateSum`, `Skein.IsFaceTrace.chekhovFockHom_eq_stateSum`),
the fact that cutting along the glued edge and then along all the edges is cutting along all the
edges (`Surface.IdealTriangulation.SelfGluing.faceTensorEquiv_comp_eq`,
`Surface.IdealTriangulation.Gluing.faceTensorEquiv_comp_eq`), general position
(`Skein.StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges`: every stated
tangle is isotopic to one transverse to all the interior edges), and the reading of the lifts
along the gluing maps as the pieces of a cut
(`Surface.IdealTriangulation.SelfGluing.finsum_lifts_eq`,
`Surface.IdealTriangulation.Gluing.symm_finsum_lifts_sumElim`).

## Main statements

* `Skein.IsFaceTrace.balancedHom_eq_selfStateSum_of_isSelfGluing`: a surface glued to itself.
* `Skein.IsFaceTrace.chekhovFockHom_eq_stateSum_of_isGluing`: two surfaces glued along an edge.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Surface Surface.IdealTriangulation

universe u v t

namespace Skein

variable {R : Type*} [CommRing R] {w : Rˣ}
  {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type t} [Fintype F₁] [Fintype F₂] [Fintype F]
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {lam : IdealTriangulation S F E}

omit [Fintype F] in
/-- A triangular decomposition is the sum over the lifts to the faces on every stated tangle
that is vertically transverse to all the interior edges at once, the faces being read through
their characteristic maps. -/
theorem IsTriangularDecomposition.exists_isFaceMapFamily_forall_mk {D : Type u}
    [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)} {r : Rˣ}
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}
    (hρ : IsTriangularDecomposition lam τ ρ) :
    ∃ χ : F → D → S, lam.IsFaceMapFamily τ χ ∧
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        (K.IsJointlyVerticallyTransverse
          fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) →
        ρ.toLinearMap (StatedSkein.mk o R r K) = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
          PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  obtain ⟨-, -, χ, hχ, -, hsum⟩ := hρ
  exact ⟨χ, hχ, fun K hK =>
    hsum K ((StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hK)⟩

namespace IsFaceTrace

variable
  {T₁ : (CoarseStatedSkein o₁ R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam₁.side}
  {T₂ : (CoarseStatedSkein o₂ R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam₂.side}
  {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}

/-- **The State Sum Property of face traces, for a surface glued to itself.**  Let `(S, lam)` be
`(S₁, lam₁)` with two boundary edges glued by a smooth map that preserves the orientations, and
let `T₁`, `T` be face traces of the two triangulations.  Suppose that a linear map `θ` of the
stated skein modules sends the class of every stated tangle of `S` that has a lift to `S₁` to
the sum of the classes of its lifts.  Then for every stated tangle `K` of `S` that is cut into a
stated tangle `K₁` of `S₁`, `G.balancedHom w` sends `T [K]` to the sum of the `T₁ [L₁]` over
the stated tangles `L₁` that glue to `K`. -/
theorem balancedHom_eq_selfStateSum_of_isSelfGluing (hT₁ : IsFaceTrace w o₁ lam₁ T₁)
    (hT : IsFaceTrace w o lam T) (G : SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    {θ : StatedSkein o R w⁻¹ →ₗ[R] StatedSkein o₁ R w⁻¹}
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, (IsSplittingHom.lifts G.map K).Nonempty →
      θ (StatedSkein.mk o R w⁻¹ K) =
        ∑ᶠ L ∈ IsSplittingHom.lifts G.map K, StatedSkein.mk o₁ R w⁻¹ L)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hK : K.IsSelfGluing G.map K₁) :
    G.balancedHom w (T (op (CoarseStatedSkein.mk o R _ K))) =
      IsQuantumTrace.selfStateSum G.map
        (fun L₁ => T₁ (op (CoarseStatedSkein.mk o₁ R _ L₁))) K := by
  have hθ' : ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (L₀ : StatedSurfaceTangle (𝓡∂ 2) S₁),
      K.IsSelfGluing G.map L₀ → θ (StatedSkein.mk o R w⁻¹ K) =
        ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L),
          StatedSkein.mk o₁ R w⁻¹ L := fun K L₀ hL₀ => by
    rw [hθ K ⟨L₀, by rw [G.lifts_eq]; exact hL₀⟩, G.finsum_lifts_eq]
  refine balancedHom_eq_selfStateSum hT₁ hT G θ K (hθ' K K₁ hK) fun ρ ρ₁ hρ hρ₁ => ?_
  have h := hρ.1
  obtain ⟨χ, hχ, hsum⟩ := hρ.exists_isFaceMapFamily_forall_mk
  obtain ⟨χ₁, hχ₁, hsum₁⟩ := hρ₁.exists_isFaceMapFamily_forall_mk
  have key := G.faceTensorEquiv_comp_eq hχ₁ hχ hG hG'.injective_mfderiv hsum hsum₁
    (fun K hK => by
      obtain ⟨L₀, hL₀⟩ := G.exists_isSelfGluing hG hG'.injective_mfderiv hK
      exact hθ' K L₀ hL₀)
    (StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h)
  exact LinearMap.congr_fun key (StatedSkein.mk o R w⁻¹ K)

/-- **The State Sum Property of face traces, for two surfaces glued along an edge.**  Let
`(S, lam)` be glued from `(S₁, lam₁)` and `(S₂, lam₂)` by smooth maps that preserve the
orientations, and let `T₁`, `T₂`, `T` be face traces of the three triangulations.  Suppose that
a linear map `θ` from the stated skein module of `S` to that of the disjoint union of `S₁` and
`S₂` sends the class of every stated tangle of `S` that has a lift to the disjoint union to the
sum of the classes of its lifts.  Then for every stated tangle `K` of `S` that is cut into
stated tangles `K₁` of `S₁` and `K₂` of `S₂`, `G.chekhovFockHom w` sends `T [K]` to the sum of
the `T₁ [L₁] ⊗ T₂ [L₂]` over the pairs `(L₁, L₂)` that glue to `K`. -/
theorem chekhovFockHom_eq_stateSum_of_isGluing (hT₁ : IsFaceTrace w o₁ lam₁ T₁)
    (hT₂ : IsFaceTrace w o₂ lam₂ T₂) (hT : IsFaceTrace w o lam T) (G : Gluing lam₁ lam₂ lam)
    (hG₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hG₁' : o₁.Preserves o G.map₁)
    (hG₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (hG₂' : o₂.Preserves o G.map₂)
    {θ : StatedSkein o R w⁻¹ →ₗ[R] StatedSkein (o₁.sum o₂) R w⁻¹}
    (hθ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      (IsSplittingHom.lifts (Sum.elim G.map₁ G.map₂) K).Nonempty →
      θ (StatedSkein.mk o R w⁻¹ K) =
        ∑ᶠ L ∈ IsSplittingHom.lifts (Sum.elim G.map₁ G.map₂) K,
          StatedSkein.mk (o₁.sum o₂) R w⁻¹ L)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    {K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂} (hK : K.IsGluing G.map₁ G.map₂ K₁ K₂) :
    G.chekhovFockHom w (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
      IsQuantumTrace.stateSum G.map₁ G.map₂
        (fun L₁ => (T₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)) : ChekhovFock R w lam₁.side))
        (fun L₂ => (T₂ (op (CoarseStatedSkein.mk o₂ R _ L₂)) : ChekhovFock R w lam₂.side))
        K := by
  obtain ⟨x₁, -⟩ := lam₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, -⟩ := lam₂.edgeSet_nonempty G.edge₂
  have : Nonempty S₁ := ⟨x₁⟩
  have : Nonempty S₂ := ⟨x₂⟩
  obtain ⟨e, he⟩ := StatedSkein.exists_linearEquiv_sum o₁ o₂ R w⁻¹
  have hθ' : ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
      (L₂ : StatedSurfaceTangle (𝓡∂ 2) S₂), K.IsGluing G.map₁ G.map₂ L₁ L₂ →
      (e.symm.toLinearMap ∘ₗ θ) (StatedSkein.mk o R w⁻¹ K) =
        ∑ᶠ (q : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂)
          (_ : K.IsGluing G.map₁ G.map₂ q.1 q.2),
          StatedSkein.mk o₁ R w⁻¹ q.1 ⊗ₜ[R] StatedSkein.mk o₂ R w⁻¹ q.2 :=
    fun K L₁ L₂ hL => by
      rw [LinearMap.comp_apply, hθ K (G.lifts_sumElim_nonempty o₁ o₂ hL)]
      exact G.symm_finsum_lifts_sumElim he K
  refine chekhovFockHom_eq_stateSum hT₁ hT₂ hT G (e.symm.toLinearMap ∘ₗ θ) K (hθ' K K₁ K₂ hK)
    fun ρ ρ₁ ρ₂ hρ hρ₁ hρ₂ => ?_
  have h := hρ.1
  obtain ⟨χ, hχ, hsum⟩ := hρ.exists_isFaceMapFamily_forall_mk
  obtain ⟨χ₁, hχ₁, hsum₁⟩ := hρ₁.exists_isFaceMapFamily_forall_mk
  obtain ⟨χ₂, hχ₂, hsum₂⟩ := hρ₂.exists_isFaceMapFamily_forall_mk
  have key := G.faceTensorEquiv_comp_eq hχ₁ hχ₂ hχ hG₁ hG₂ hG₁'.injective_mfderiv
    hG₂'.injective_mfderiv hsum hsum₁ hsum₂
    (fun K hK => by
      obtain ⟨L₁, L₂, hL⟩ := G.exists_isGluing o₁ o₂ hG₁ hG₂ hG₁'.injective_mfderiv
        hG₂'.injective_mfderiv hK
      exact hθ' K L₁ L₂ hL)
    (StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h)
  exact LinearMap.congr_fun key (StatedSkein.mk o R w⁻¹ K)

end IsFaceTrace

end Skein

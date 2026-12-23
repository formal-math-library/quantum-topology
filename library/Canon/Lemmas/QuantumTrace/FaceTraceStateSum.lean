/-
The State Sum Property for the face traces of triangulated surfaces.
-/
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.StateSumSplit
import Canon.Lemmas.Skein.GluingFinite
import Canon.QuantumTrace.Trace

/-!
# The State Sum Property for face traces

A face trace of a triangulated surface (`Skein.IsFaceTrace`) is an algebra map `T` whose
splitting over the faces is the tensor power of the triangle trace applied to the triangular
decomposition.  This file derives the two clauses of the State Sum Property of
`Skein.IsQuantumTrace` for face traces, from the two facts about the cut maps that the geometry
gives:

* the gluing cut `θ` sends the class of a stated tangle `K` that can be cut along the glued edge
  to the sum of the classes of its cuts;
* the triangular decomposition of the glued surface, after the identification of the faces, is
  the triangular decomposition of the pieces applied to the gluing cut.

## Main results

* `Skein.IsFaceTrace.chekhovFockHom_eq_stateSum`: the clause for two surfaces glued along an
  edge.
* `Skein.IsFaceTrace.balancedHom_eq_selfStateSum`: the clause for a surface glued to itself.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Surface

universe u v t

namespace Skein

namespace IsFaceTrace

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
  {T₁ : (CoarseStatedSkein o₁ R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam₁.side}
  {T₂ : (CoarseStatedSkein o₂ R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam₂.side}
  {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}

/-- **The State Sum Property of face traces, for two surfaces glued along an edge.**  Let
`(S, lam)` be glued from `(S₁, lam₁)` and `(S₂, lam₂)`, let `T₁`, `T₂`, `T` be face traces of
the three triangulations and `K` a stated tangle of `S`.  Let `θ` be a linear map from the
stated skein algebra of `S` to the tensor product of those of `S₁` and `S₂` that sends the class
of `K` to the sum of the `[L₁] ⊗ [L₂]` over the pairs `(L₁, L₂)` that glue to `K`, and suppose
that for all triangular decompositions `ρ`, `ρ₁`, `ρ₂` of the three surfaces the identification
of the faces sends `ρ [K]` to `(ρ₁ ⊗ ρ₂) (θ [K])`.  Then `G.chekhovFockHom w` sends `T [K]` to
the sum of the `T₁ [L₁] ⊗ T₂ [L₂]` over the pairs that glue to `K`. -/
theorem chekhovFockHom_eq_stateSum (hT₁ : IsFaceTrace w o₁ lam₁ T₁)
    (hT₂ : IsFaceTrace w o₂ lam₂ T₂) (hT : IsFaceTrace w o lam T)
    (G : IdealTriangulation.Gluing lam₁ lam₂ lam)
    (θ : StatedSkein o R w⁻¹ →ₗ[R] StatedSkein o₁ R w⁻¹ ⊗[R] StatedSkein o₂ R w⁻¹)
    (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hθ : θ (StatedSkein.mk o R w⁻¹ K) =
      ∑ᶠ (q : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂)
        (_ : StatedTangle.IsGluing G.map₁ G.map₂ K q.1 q.2),
        StatedSkein.mk o₁ R w⁻¹ q.1 ⊗ₜ[R] StatedSkein.mk o₂ R w⁻¹ q.2)
    (hcut : ∀ (ρ : StatedSkein o R w⁻¹ →ₐ[R]
        ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹)
      (ρ₁ : StatedSkein o₁ R w⁻¹ →ₐ[R]
        ⨂[R] _ : F₁, StatedSkein ModelTriangle.orientation.{u} R w⁻¹)
      (ρ₂ : StatedSkein o₂ R w⁻¹ →ₐ[R]
        ⨂[R] _ : F₂, StatedSkein ModelTriangle.orientation.{u} R w⁻¹),
      IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ →
      IsTriangularDecomposition lam₁ ModelTriangle.triangulation.{u} ρ₁ →
      IsTriangularDecomposition lam₂ ModelTriangle.triangulation.{u} ρ₂ →
      G.faceTensorEquiv R _ (ρ (StatedSkein.mk o R w⁻¹ K)) =
        TensorProduct.map ρ₁.toLinearMap ρ₂.toLinearMap (θ (StatedSkein.mk o R w⁻¹ K))) :
    G.chekhovFockHom w (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
      IsQuantumTrace.stateSum G.map₁ G.map₂
        (fun L₁ => (T₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)) : ChekhovFock R w lam₁.side))
        (fun L₂ => (T₂ (op (CoarseStatedSkein.mk o₂ R _ L₂)) : ChekhovFock R w lam₂.side))
        K := by
  obtain ⟨ρ, ψ, hρ, hψ, h⟩ := hT
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hT₁.exists_faceSplit_eq hψ
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hT₂.exists_faceSplit_eq hψ
  exact G.chekhovFockHom_eq_finsum w
    (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u}) (triangleTrace w ψ)
    ρ.toLinearMap ρ₁.toLinearMap ρ₂.toLinearMap θ
    (StatedTangle.finite_setOf_isGluing G.map₁ G.map₂ K) _ _ (hcut ρ ρ₁ ρ₂ hρ hρ₁ hρ₂) hθ (h K)
    h₁ h₂

/-- **The State Sum Property of face traces, for a surface glued to itself.**  Let `(S, lam)`
be `(S₁, lam₁)` with two boundary edges glued, let `T₁`, `T` be face traces of the two
triangulations and `K` a stated tangle of `S`.  Let `θ` be a linear map from the stated skein
algebra of `S` to that of `S₁` that sends the class of `K` to the sum of the classes of the
stated tangles `L₁` that glue to `K`, and suppose that for all triangular decompositions `ρ`,
`ρ₁` of the two surfaces the identification of the faces sends `ρ [K]` to `ρ₁ (θ [K])`.  Then
`G.balancedHom w` sends `T [K]` to the sum of the `T₁ [L₁]` over the stated tangles that glue to
`K`. -/
theorem balancedHom_eq_selfStateSum (hT₁ : IsFaceTrace w o₁ lam₁ T₁)
    (hT : IsFaceTrace w o lam T) (G : IdealTriangulation.SelfGluing lam₁ lam)
    (θ : StatedSkein o R w⁻¹ →ₗ[R] StatedSkein o₁ R w⁻¹) (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hθ : θ (StatedSkein.mk o R w⁻¹ K) =
      ∑ᶠ (q : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : StatedTangle.IsSelfGluing G.map K q),
        StatedSkein.mk o₁ R w⁻¹ q)
    (hcut : ∀ (ρ : StatedSkein o R w⁻¹ →ₐ[R]
        ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹)
      (ρ₁ : StatedSkein o₁ R w⁻¹ →ₐ[R]
        ⨂[R] _ : F₁, StatedSkein ModelTriangle.orientation.{u} R w⁻¹),
      IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ →
      IsTriangularDecomposition lam₁ ModelTriangle.triangulation.{u} ρ₁ →
      G.faceTensorEquiv R _ (ρ (StatedSkein.mk o R w⁻¹ K)) =
        ρ₁ (θ (StatedSkein.mk o R w⁻¹ K))) :
    G.balancedHom w (T (op (CoarseStatedSkein.mk o R _ K))) =
      IsQuantumTrace.selfStateSum G.map
        (fun L₁ => T₁ (op (CoarseStatedSkein.mk o₁ R _ L₁))) K := by
  obtain ⟨ρ, ψ, hρ, hψ, h⟩ := hT
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hT₁.exists_faceSplit_eq hψ
  exact G.balancedHom_eq_finsum w
    (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u}) (triangleTrace w ψ)
    ρ.toLinearMap ρ₁.toLinearMap θ (StatedTangle.finite_setOf_isSelfGluing G.map K) _
    (hcut ρ ρ₁ hρ hρ₁) hθ (h K) h₁

end IsFaceTrace

end Skein

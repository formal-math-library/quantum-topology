/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.CutSquare
import Canon.Lemmas.QuantumTrace.FaceCutBase
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.Skein.CutProduct
import Canon.Lemmas.Skein.Wall.TransverseIsotopic
import Canon.Lemmas.Surface.Cut.InteriorEdges
import Canon.Lemmas.Surface.Cut.SelfGluing

/-!
# The triangular decomposition of a triangulated surface exists

Every smooth triangulated oriented surface is reached from a disjoint union of triangles by a
chain of self-gluings along pairs of boundary edges
(`Surface.IdealTriangulation.induction_selfGluing`).  For a disjoint union of triangles the
stated skein module is cut into its faces without moving any tangle
(`Skein.exists_linearMap_faceCut_of_injective`); for a self-gluing, cutting along the glued edge
and then along the edges of the surface before the gluing is cutting along all the edges
(`Surface.IdealTriangulation.SelfGluing.map_cut_mk`).  So the linear map that cuts the stated
skein module of a triangulated surface along all its edges exists as soon as the cut along one
glued edge does.  It is multiplicative, hence a triangular decomposition
(`Skein.IsTriangularDecomposition`), and the triangulation has a face trace
(`Skein.IsFaceTrace`).

One fact of the theory of stated tangles transverse to a wall enters as a hypothesis, `hθ`, the
cut along one glued edge: for a self-gluing of smooth triangulated surfaces by a smooth map that
preserves the orientations there is a linear map of the stated skein modules which sends the
class of every stated tangle that is vertically transverse to the glued edge to the sum of the
classes of the stated tangles into which it is cut.  General position is a theorem: every
stated tangle is isotopic to one transverse to a given wall curve
(`Skein.StatedTangle.exists_isotopicB_isWallTransverse`), hence to one vertically transverse to
all the interior edges of a smooth triangulation at once.

## Main statements

* `Skein.StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges`: a position
  transverse to all the interior edges.
* `Skein.exists_linearMap_faceCut`: the linear cut along all the edges.
* `Skein.exists_isTriangularDecomposition`: the triangular decomposition exists.
* `Skein.IsTriangularDecomposition.exists_mk_eq_finsum_lifts`: every class has a representative
  on which a triangular decomposition is the sum over the lifts to the faces.
* `Skein.exists_isFaceTrace_of_isSmooth`: a smooth triangulation has a face trace.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

universe u v t

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation

section Cut

variable {R : Type*} [CommRing R] {r : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The cut of a triangulated surface along all its edges.**  Suppose that for every
self-gluing of smooth triangulated surfaces by a smooth map that preserves the orientations the
stated skein module can be cut along the glued edge (`hθ`).  Then for every smooth ideal
triangulation, its faces being read on a smooth triangle through their characteristic maps
`χ f`, there is a linear map from the stated skein module of the surface to the tensor power,
over the faces, of the stated skein module of the triangle which sends the class of every
stated tangle that is vertically transverse to all the interior edges at once to the sum, over
its lifts to the faces, of the tensor product of the classes of the pieces. -/
theorem exists_linearMap_faceCut
    (hθ : ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F : Type v) (E₁ E : Type t) [Fintype F₁]
      [Fintype F] (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E),
      lam₁.IsSmooth (𝓡∂ 2) o₁ → lam.IsSmooth (𝓡∂ 2) o → ∀ G : SelfGluing lam₁ lam,
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
      ∃ θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r,
        ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
          K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
          θ (StatedSkein.mk o R r K) =
            ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L),
              StatedSkein.mk o₁ R r L)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t} [Fintype F]
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) {χ : F → D → S}
    (hχ : lam.IsFaceMapFamily τ χ) :
    ∃ ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, StatedSkein o' R r,
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        (K.IsJointlyVerticallyTransverse
          fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) →
        ρ (StatedSkein.mk o R r K) = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
          PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  refine induction_selfGluing
    (P := fun S _ _ _ o F E _ lam _ => ∀ χ : F → D → S, lam.IsFaceMapFamily τ χ →
      ∃ ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, StatedSkein o' R r,
        ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
          (K.IsJointlyVerticallyTransverse
            fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) →
          ρ (StatedSkein.mk o R r K) = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
            PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f)) ?_ ?_ S o F E lam h χ
      hχ
  · intro S _ _ _ o F E _ lam h hinj χ hχ
    obtain ⟨ρ, hρ⟩ := exists_linearMap_faceCut_of_injective h hτ hinj hχ R r
    exact ⟨ρ, fun K _ => hρ K⟩
  · intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG hG' ih χ hχ
    obtain ⟨χ₁, hχ₁⟩ := exists_isFaceMapFamily lam₁ τ
    obtain ⟨ρ₁, hρ₁⟩ := ih χ₁ hχ₁
    obtain ⟨θ, hθ'⟩ := hθ S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hG'
    have hinj : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map x) := fun x => by
      obtain ⟨A, hA, -⟩ := hG' x
      intro a b hab
      exact A.injective ((hA a).trans (hab.trans (hA b).symm))
    refine ⟨(G.faceTensorEquiv R (StatedSkein o' R r)).symm.toLinearMap ∘ₗ ρ₁ ∘ₗ θ,
      fun K hK => ?_⟩
    have key := G.map_cut_mk hχ₁ hχ hG hinj hρ₁
      (hθ' K (hK.isVerticallyTransverse ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩)) hK
    change (G.faceTensorEquiv R (StatedSkein o' R r)).symm
      (ρ₁ (θ (StatedSkein.mk o R r K))) = _
    rw [key, LinearEquiv.symm_apply_apply]

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : IdealTriangulation S F E}

omit [Fintype F] in
/-- **A position transverse to all the interior edges.**  Every stated tangle of a smoothly
triangulated oriented surface is isotopic to one that is vertically transverse to all the
interior edges of the triangulation at once. -/
theorem StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges
    (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' ∧
      K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1 := by
  have := lam.t2Space
  exact h.exists_isotopicB_isJointlyVerticallyTransverse
    (fun _ hc K => StatedTangle.exists_isotopicB_isWallTransverse (by simp) o hc K) K

/-- **The triangular decomposition exists.**  Suppose that the stated skein module can be cut
along the glued edge of every smooth self-gluing (`hθ`).  Then every smooth ideal triangulation
has a triangular decomposition, with the faces read on any smooth triangle. -/
theorem exists_isTriangularDecomposition
    (hθ : ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F : Type v) (E₁ E : Type t) [Fintype F₁]
      [Fintype F] (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E),
      lam₁.IsSmooth (𝓡∂ 2) o₁ → lam.IsSmooth (𝓡∂ 2) o → ∀ G : SelfGluing lam₁ lam,
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
      ∃ θ : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r,
        ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
          K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
          θ (StatedSkein.mk o R r K) =
            ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L),
              StatedSkein.mk o₁ R r L)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsTriangularDecomposition lam τ ρ := by
  obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily lam τ
  obtain ⟨ρ, hρ⟩ := exists_linearMap_faceCut hθ hτ h hχ
  have hrep : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S,
      (K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1) ∧
      StatedSkein.mk o R r K' = StatedSkein.mk o R r K := fun K => by
    obtain ⟨K', hKK', hK'⟩ :=
      StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h K
    exact ⟨K', hK', (StatedSkein.mk_eq_of_isotopic hKK').symm⟩
  obtain ⟨ρ', hρ'⟩ := IsTriangularDecomposition.exists_algHom_of_linearMap χ _ ρ hrep hρ
  refine ⟨ρ', h, hτ, χ, hχ, ⟨hχ.isQuotientMap, fun _ _ _ _ hxy => hχ.eq_or_mem_boundary hxy⟩,
    fun K hK => ?_⟩
  exact (hρ' _).trans
    (hρ K ((StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).1 hK))

omit [Fintype F] in
/-- **A triangular decomposition is a sum over lifts on a representative of every class.**
Every class of stated tangles in the stated skein algebra of a triangulated surface is the class
of a stated tangle on which a given triangular decomposition is the sum, over the lifts of the
tangle to the faces, of the tensor product of the classes of the pieces. -/
theorem IsTriangularDecomposition.exists_mk_eq_finsum_lifts
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}
    (hρ : IsTriangularDecomposition lam τ ρ) {χ : F → D → S} (hχ : lam.IsFaceMapFamily τ χ)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S,
      StatedSkein.mk o R r K' = StatedSkein.mk o R r K ∧
      ρ (StatedSkein.mk o R r K') = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K',
        PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f) := by
  obtain ⟨h, -, χ', hχ', -, hsum⟩ := hρ
  obtain rfl := hχ'.eq hχ
  obtain ⟨K', hKK', hK'⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h K
  exact ⟨K', (StatedSkein.mk_eq_of_isotopic hKK').symm,
    hsum K' ((StatedTangle.isJointlyVerticallyTransverse_congr hχ'.range_cut).2 hK')⟩

end Cut

section FaceTrace

variable {R : Type*} [CommRing R] {w : Rˣ} {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t} [Fintype F]
  {lam : IdealTriangulation S F E}

/-- **A smooth triangulation has a face trace.**  Suppose that the stated skein module can be
cut along the glued edge of every smooth self-gluing (`hθ`) and that the stated skein algebra of
the model triangle has a presentation `ψ` by the corner arcs.  Then every smooth ideal
triangulation has a face trace. -/
theorem exists_isFaceTrace_of_isSmooth
    (hθ : ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F : Type v) (E₁ E : Type t) [Fintype F₁]
      [Fintype F] (lam₁ : IdealTriangulation S₁ F₁ E₁) (lam : IdealTriangulation S F E),
      lam₁.IsSmooth (𝓡∂ 2) o₁ → lam.IsSmooth (𝓡∂ 2) o → ∀ G : SelfGluing lam₁ lam,
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
      ∃ θ : StatedSkein o R w⁻¹ →ₗ[R] StatedSkein o₁ R w⁻¹,
        ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
          K.IsVerticallyTransverse (lam.edgeSet (G.edgeMap G.edge₁)) →
          θ (StatedSkein.mk o R w⁻¹ K) =
            ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : K.IsSelfGluing G.map L),
              StatedSkein.mk o₁ R w⁻¹ L)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ) :
    ∃ T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side,
      IsFaceTrace w o lam T := by
  obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily lam ModelTriangle.triangulation.{u}
  obtain ⟨ρ, hρ⟩ := exists_isTriangularDecomposition (R := R) (r := w⁻¹) hθ
    ModelTriangle.isSmooth_triangulation.{u} h
  exact exists_isFaceTrace hχ hρ (hρ.exists_mk_eq_finsum_lifts hχ) hψ

end FaceTrace

end Skein

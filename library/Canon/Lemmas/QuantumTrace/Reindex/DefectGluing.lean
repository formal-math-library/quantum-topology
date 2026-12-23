/-
The relabelling defect of a family of traces under the gluings of the State Sum Property.
-/
import Canon.Lemmas.QuantumTrace.Reindex.Defect
import Canon.Lemmas.QuantumTrace.Reindex.RelabelGluing

/-!
# The relabelling defect and gluings

The relabelling defect `Skein.IsQuantumTrace.relabelDefect` of a quantum trace measures, at a
stated tangle, how far the value of the trace for a second ideal triangulation of a surface is
from the relabelled value for a first one.  The State Sum Property expresses the image of a
value of the trace under the embedding of a gluing as a sum over the pieces of the tangle, and
the relabelling maps commute with these embeddings.  So the defect is transported through
gluings, when two gluings of the same surfaces by the same maps are given for the two
triangulations.

## Main statements

* `Skein.IsQuantumTrace.chekhovFockHom_relabelDefect`: for two surfaces glued along an edge,
  the embedding of the gluing sends the defect at a glued tangle to the sum of the defects at
  its first pieces tensor the values at its second pieces, if the defect of the second surface
  vanishes at these.
* `Skein.IsQuantumTrace.sum_relabelDefect_eq_zero_of_selfGluing`: for a surface glued to
  itself, if the defect vanishes at a glued tangle, then the sum of the defects at the tangles
  above it vanishes.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

noncomputable section

universe u v t

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o : Manifold.Orientation (𝓡∂ 2) S}
  {F₁ F₁' F₂ F₂' F F' : Type v} {E₁ E₁' E₂ E₂' E E' : Type t}
  [Fintype F₁] [Fintype F₁'] [Fintype F₂] [Fintype F₂'] [Fintype F] [Fintype F']
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₁' : IdealTriangulation S₁ F₁' E₁'}
  {lam₂ : IdealTriangulation S₂ F₂ E₂} {lam₂' : IdealTriangulation S₂ F₂' E₂'}
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **The relabelling defect under a gluing.**  Let `G` and `G'` glue the same two surfaces by
the same maps, for the triangulations `lam₁`, `lam₂`, `lam` and `lam₁'`, `lam₂'`, `lam'`, and
let the relabellings of the pieces and of the glued surface correspond under the maps of edges
of the gluings.  Suppose that the state sum of the glued stated tangle `K` is, for the traces
of the first triangulations and for those of the second ones, the sum over `i` of the tensors
of the values at `L₁ i` and `L₂ i`, and that the defect of the second piece vanishes at every
`L₂ i`.  Then the embedding of `G'` sends the defect at `K` to the sum of the defects at the
`L₁ i` tensor the values at the `L₂ i`. -/
theorem chekhovFockHom_relabelDefect (hTr : IsQuantumTrace w Tr)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₁' : lam₁'.IsSmooth (𝓡∂ 2) o₁)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h₂' : lam₂'.IsSmooth (𝓡∂ 2) o₂)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (G : Gluing lam₁ lam₂ lam) (G' : Gluing lam₁' lam₂' lam')
    (hm₁ : G'.map₁ = G.map₁) (hm₂ : G'.map₂ = G.map₂)
    (hs₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (ho₁ : o₁.Preserves o G.map₁)
    (hs₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (ho₂ : o₂.Preserves o G.map₂)
    (σ₁ : E₁ ≃ E₁') (τ₁ : F₁ ≃ F₁') (r₁ : F₁ → Fin 3)
    (hside₁ : ∀ f k, lam₁'.side (τ₁ f) (k + r₁ f) = σ₁ (lam₁.side f k))
    (σ₂ : E₂ ≃ E₂') (τ₂ : F₂ ≃ F₂') (r₂ : F₂ → Fin 3)
    (hside₂ : ∀ f k, lam₂'.side (τ₂ f) (k + r₂ f) = σ₂ (lam₂.side f k))
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hσ₁ : ∀ a, σ (G.edgeMap₁ a) = G'.edgeMap₁ (σ₁ a))
    (hσ₂ : ∀ a, σ (G.edgeMap₂ a) = G'.edgeMap₂ (σ₂ a))
    (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hK : ∃ K₁ K₂, StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂)
    {ι : Type*} [Fintype ι] (L₁ : ι → StatedSurfaceTangle (𝓡∂ 2) S₁)
    (L₂ : ι → StatedSurfaceTangle (𝓡∂ 2) S₂)
    (hsum : IsQuantumTrace.stateSum (R := R) G.map₁ G.map₂
        (fun L => (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L)) :
          ChekhovFock R w lam₁.side))
        (fun L => (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ L)) :
          ChekhovFock R w lam₂.side)) K =
      ∑ i, (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ (L₁ i))) :
          ChekhovFock R w lam₁.side) ⊗ₜ[R]
        (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ (L₂ i))) :
          ChekhovFock R w lam₂.side))
    (hsum' : IsQuantumTrace.stateSum (R := R) G.map₁ G.map₂
        (fun L => (Tr S₁ o₁ F₁' E₁' lam₁' h₁' (op (CoarseStatedSkein.mk o₁ R _ L)) :
          ChekhovFock R w lam₁'.side))
        (fun L => (Tr S₂ o₂ F₂' E₂' lam₂' h₂' (op (CoarseStatedSkein.mk o₂ R _ L)) :
          ChekhovFock R w lam₂'.side)) K =
      ∑ i, (Tr S₁ o₁ F₁' E₁' lam₁' h₁' (op (CoarseStatedSkein.mk o₁ R _ (L₁ i))) :
          ChekhovFock R w lam₁'.side) ⊗ₜ[R]
        (Tr S₂ o₂ F₂' E₂' lam₂' h₂' (op (CoarseStatedSkein.mk o₂ R _ (L₂ i))) :
          ChekhovFock R w lam₂'.side))
    (hL₂ : ∀ i, relabelDefect Tr h₂ h₂' σ₂ τ₂ r₂ hside₂ (L₂ i) = 0) :
    G'.chekhovFockHom w (relabelDefect Tr h h' σ τ r hside K) =
      ∑ i, relabelDefect Tr h₁ h₁' σ₁ τ₁ r₁ hside₁ (L₁ i) ⊗ₜ[R]
        (Tr S₂ o₂ F₂' E₂' lam₂' h₂' (op (CoarseStatedSkein.mk o₂ R _ (L₂ i))) :
          ChekhovFock R w lam₂'.side) := by
  obtain ⟨K₁, K₂, hglue⟩ := hK
  -- the State Sum Property for the two gluings
  have e := hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hs₁ ho₁ hs₂ ho₂ K K₁ K₂
    hglue
  have e' := hTr.1 S₁ S₂ S o₁ o₂ o F₁' F₂' F' E₁' E₂' E' lam₁' lam₂' lam' h₁' h₂' h' G'
    (hm₁ ▸ hs₁) (hm₁ ▸ ho₁) (hm₂ ▸ hs₂) (hm₂ ▸ ho₂) K K₁ K₂ (by rw [hm₁, hm₂]; exact hglue)
  rw [hm₁, hm₂, hsum'] at e'
  rw [hsum] at e
  -- the value for the second triangulation of the second piece is the relabelled value
  have hL₂' : ∀ i, (Tr S₂ o₂ F₂' E₂' lam₂' h₂' (op (CoarseStatedSkein.mk o₂ R _ (L₂ i))) :
        ChekhovFock R w lam₂'.side) =
      ChekhovFock.relabel w lam₂.side lam₂'.side σ₂ τ₂ r₂ hside₂
        (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ (L₂ i))) :
          ChekhovFock R w lam₂.side) := fun i => relabelDefect_eq_zero_iff.1 (hL₂ i)
  rw [relabelDefect, map_sub, e',
    G.chekhovFockHom_relabel G' w σ₁ τ₁ r₁ hside₁ σ₂ τ₂ r₂ hside₂ σ τ r hside hσ₁ hσ₂, e,
    map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ← hL₂' i,
    relabelDefect, TensorProduct.sub_tmul]

end Gluing

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {F₁ F₁' F F' : Type v} {E₁ E₁' E E' : Type t}
  [Fintype F₁] [Fintype F₁'] [Fintype F] [Fintype F']
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₁' : IdealTriangulation S₁ F₁' E₁'}
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **The relabelling defect under a self-gluing.**  Let `G` and `G'` glue the same surface to
itself by the same map, for the triangulations `lam₁`, `lam` and `lam₁'`, `lam'`, and let the
relabellings of the surface that is glued and of the glued surface correspond under the maps of
edges of the self-gluings.  Suppose that the state sum of the glued stated tangle `K` is, for
the traces of the first triangulations and for those of the second ones, the sum over `i` of
the values at `L i`, and that the defect vanishes at `K`.  Then the sum of the defects at the
`L i` vanishes. -/
theorem sum_relabelDefect_eq_zero_of_selfGluing (hTr : IsQuantumTrace w Tr)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₁' : lam₁'.IsSmooth (𝓡∂ 2) o₁)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (G : SelfGluing lam₁ lam) (G' : SelfGluing lam₁' lam') (hm : G'.map = G.map)
    (hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (ho : o₁.Preserves o G.map)
    (σ₁ : E₁ ≃ E₁') (τ₁ : F₁ ≃ F₁') (r₁ : F₁ → Fin 3)
    (hside₁ : ∀ f k, lam₁'.side (τ₁ f) (k + r₁ f) = σ₁ (lam₁.side f k))
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hσ : ∀ a, σ (G.edgeMap a) = G'.edgeMap (σ₁ a))
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (hK : ∃ K₁, StatedTangle.IsSelfGluing G.map K K₁)
    {ι : Type*} [Fintype ι] (L : ι → StatedSurfaceTangle (𝓡∂ 2) S₁)
    (hsum : IsQuantumTrace.selfStateSum G.map
        (fun L => Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L))) K =
      ∑ i, Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ (L i))))
    (hsum' : IsQuantumTrace.selfStateSum G.map
        (fun L => Tr S₁ o₁ F₁' E₁' lam₁' h₁' (op (CoarseStatedSkein.mk o₁ R _ L))) K =
      ∑ i, Tr S₁ o₁ F₁' E₁' lam₁' h₁' (op (CoarseStatedSkein.mk o₁ R _ (L i))))
    (hrel : relabelDefect Tr h h' σ τ r hside K = 0) :
    ∑ i, relabelDefect Tr h₁ h₁' σ₁ τ₁ r₁ hside₁ (L i) = 0 := by
  obtain ⟨K₁, hglue⟩ := hK
  -- the State Sum Property for the two self-gluings
  have e := hTr.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hs ho K K₁ hglue
  have e' := hTr.2.1 S₁ S o₁ o F₁' F' E₁' E' lam₁' lam' h₁' h' G' (hm ▸ hs) (hm ▸ ho) K K₁
    (by rw [hm]; exact hglue)
  rw [hm, hsum'] at e'
  rw [hsum] at e
  have key := G.coe_balancedHom_relabel G' w σ₁ τ₁ r₁ hside₁ σ τ r hside hσ
    (relabelDefect_eq_zero_iff.1 hrel)
  rw [e, e', AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum] at key
  simp only [relabelDefect]
  rw [Finset.sum_sub_distrib, key, sub_self]

end SelfGluing

end IsQuantumTrace

end Skein

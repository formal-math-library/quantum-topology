/-
Transfer of the quantum trace between two smooth triangulations with the same pattern.
-/
import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.QuantumTrace.Components.Smooth
import Canon.Lemmas.Surface.FlatComparison.SplitSquare

/-!
# The quantum trace on two smooth triangulations with the same pattern

Two smooth ideal triangulations `lam₁` of `S₁` and `lam₂` of `S₂` whose faces correspond through
a bijection `τ` and whose edges correspond through a bijection `σ`, the side `k` of a face of
`lam₁` lying on the edge which corresponds to that of the side `k` of the corresponding face of
`lam₂`, are related by an orientation-preserving diffeomorphism of the surfaces which carries
faces to faces and edges to edges.  The quantum traces of Bonahon and Wong of the two
triangulations correspond under it, through the relabelling map of the Chekhov–Fock algebras.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_faceMap_of_side_eq`: the
  diffeomorphism, with a homeomorphism of the ideal triangle for every face which fixes the
  sides pointwise.
* `Skein.IsQuantumTrace.exists_isMarkedEmbedding_relabel`: the transfer of the quantum trace.
-/

open scoped Manifold ContDiff
open Set MulOpposite

universe u v t

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'} {F E : Type*}

/-- **Smooth ideal triangulations with the same labelling, face by face.**  Two smooth ideal
triangulations with the same labelling of the sides of their faces by edges are related by an
orientation-preserving diffeomorphism of the surfaces which carries every face of the first one
onto the same face of the second one: on the face `f` it is the characteristic map of the face
`f` of the second triangulation composed with a homeomorphism of the ideal triangle which fixes
the three sides pointwise. -/
theorem IsSmooth.exists_diffeomorph_faceMap_of_side_eq {lam : IdealTriangulation S F E}
    {lam' : IdealTriangulation S' F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o') (hside : lam.side = lam'.side) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧ o'.Preserves o Φ.symm ∧
      ∀ f : F, ∃ β : idealTriangle ≃ₜ idealTriangle,
        (∀ x, Φ (lam.faceMap f x) = lam'.faceMap f (β x)) ∧
        ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 → β x = x := by
  have hs : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  have hs' : Fact (SideLeTwo lam'.side) := ⟨lam'.side_le_two⟩
  obtain ⟨Θ, hΘ, hκ⟩ := h.exists_diffeomorph_idealRealization_faceMap
  obtain ⟨Θ', hΘ', hκ'⟩ := h'.exists_diffeomorph_idealRealization_faceMap
  obtain ⟨Ψ, hΨ, hΨmk⟩ := IdealRealization.exists_diffeomorph_of_eq hside
  have hΦ : o.Preserves o' (Θ.symm.trans (Ψ.trans Θ')) :=
    hΘ.diffeomorph_symm.diffeomorph_trans (hΨ.diffeomorph_trans hΘ')
  refine ⟨Θ.symm.trans (Ψ.trans Θ'), hΦ, hΦ.diffeomorph_symm, fun f => ?_⟩
  obtain ⟨κ, hκ1, hκ2⟩ := hκ f
  obtain ⟨κ', hκ1', hκ2'⟩ := hκ' f
  refine ⟨κ.symm.trans κ', fun x => ?_, fun k x hx => ?_⟩
  · change Θ' (Ψ (Θ.symm (lam.faceMap f x))) = lam'.faceMap f (κ' (κ.symm x))
    have e1 : lam.faceMap f x = Θ (IdealRealization.mk lam.side f (κ.symm x)) := by
      rw [hκ1, κ.apply_symm_apply]
    rw [e1, Θ.symm_apply_apply, hΨmk, hκ1']
  · change κ' (κ.symm x) = x
    have e1 : κ.symm x = x := by
      rw [Homeomorph.symm_apply_eq, hκ2 k x hx]
    rw [e1, hκ2' k x hx]

end Surface.IdealTriangulation

namespace Skein

namespace IsQuantumTrace

open ChekhovFock Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S₁ S₂ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {F₁ F₂ : Type v} {E₁ E₂ : Type t} [Fintype F₁]
  [Fintype F₂] {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}

/-- **Transfer of the quantum trace between triangulations with the same pattern.**  Let `lam₁`
and `lam₂` be smooth ideal triangulations of two oriented surfaces whose faces correspond
through a bijection `τ` and whose edges correspond through a bijection `σ`, the side `k` of the
face `τ f` of `lam₂` lying on the edge `σ e` when the side `k` of the face `f` of `lam₁` lies on
`e`.  Then there is an orientation-preserving diffeomorphism `j` of the first surface onto the
second one which carries every edge `e` of `lam₁` onto the edge `σ e` of `lam₂`, and under which
the quantum traces of Bonahon and Wong correspond: the trace of `lam₂` of the class of the image
under `j` of a stated tangle `K` is the image of the trace of `lam₁` of the class of `K` under
the relabelling map of the Chekhov–Fock algebras. -/
theorem exists_isMarkedEmbedding_relabel (hTr : IsQuantumTrace w Tr)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (σ : E₁ ≃ E₂) (τ : F₁ ≃ F₂)
    (hside : ∀ f k, lam₂.side (τ f) (k + (fun _ => (0 : Fin 3)) f) = σ (lam₁.side f k)) :
    ∃ (j : S₁ → S₂)
      (hj : IsMarkedEmbedding o₁ o₂ ((𝓡∂ 2).boundary S₁) ((𝓡∂ 2).boundary S₂) j),
      (∀ e, j '' lam₁.edgeSet e = lam₂.edgeSet (σ e)) ∧
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S₁,
        (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ (K.mapEmbedding hj))) :
            ChekhovFock R w lam₂.side) =
          ChekhovFock.relabel w lam₁.side lam₂.side σ τ (fun _ => 0) hside
            (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ K)) :
              ChekhovFock R w lam₁.side) := by
  -- the second triangulation with the indices of the first one
  have hs : lam₁.side = (lam₂.reindexBoth τ σ).side := by
    funext f k
    rw [reindexBoth_side, Equiv.eq_symm_apply, ← hside f k, add_zero]
  obtain ⟨Φ, hΦ, hΦ', hface⟩ :=
    h₁.exists_diffeomorph_faceMap_of_side_eq (h₂.reindexBoth τ σ) hs
  choose β hβ hβside using hface
  have hβ' : ∀ f x, Φ (lam₁.faceMap f x) = lam₂.faceMap (τ f) (β f x) := hβ
  have hβside' : ∀ (f : F₁) (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔
        ((β f x : idealTriangle) : Fin 3 → ℝ) (i + (fun _ => (0 : Fin 3)) f) = 0 := by
    intro f i x
    rw [add_zero]
    constructor
    · intro hx
      rwa [hβside f i x hx]
    · intro hx
      have e1 : (β f).symm (β f x) = β f x := by
        rw [Homeomorph.symm_apply_eq, hβside f i _ hx]
      rw [Homeomorph.symm_apply_apply] at e1
      rwa [e1]
  refine ⟨Φ, IsMarkedEmbedding.of_inverse Φ.symm_apply_apply Φ.apply_symm_apply Φ.contMDiff
    Φ.symm.contMDiff hΦ hΦ', fun e => ?_, fun K => ?_⟩
  · exact image_edgeSet_of_faceMap σ τ (fun _ => 0) hside hβ' hβside' e
  · exact (hTr.isFaceTrace h₁).coe_apply_mapEmbedding (hTr.isFaceTrace h₂) σ τ (fun _ => 0)
      hside Φ.symm_apply_apply Φ.apply_symm_apply Φ.contMDiff Φ.symm.contMDiff hΦ hΦ'
      (fun f => ⟨β f, hβ' f, hβside' f⟩) K

end IsQuantumTrace

end Skein

import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Manifold.Surface

/-!
# Components of a sheet at the edge

A component of a sheet that meets the edge is a surface with boundary, whose boundary circles are
its parts on the edge.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_isSurfaceOfType`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {x : N}

/-- A component of a sheet that meets the edge is a surface of some type `(g, b)` with `b > 0`,
whose boundary is its part on the edge; that is made of `b` connected sets, and is connected only
for `b = 1`. -/
theorem IsSheet.exists_isSurfaceOfType (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hm : (connectedComponentIn (P.sheet φ) x ∩ P.edge).Nonempty) :
    ∃ g b : ℕ, 0 < b ∧ IsSurfaceOfType g b (connectedComponentIn (P.sheet φ) x) ∧
      manifoldBoundary 2 (connectedComponentIn (P.sheet φ) x) =
        {y : connectedComponentIn (P.sheet φ) x | P.height y = 0} ∧
      (IsPreconnected (connectedComponentIn (P.sheet φ) x ∩ P.edge) → b = 1) ∧
      ∃ C : Fin b → Set N, (∀ i, IsConnected (C i)) ∧
        connectedComponentIn (P.sheet φ) x ∩ P.edge = ⋃ i, C i := by
  obtain ⟨z, hz, hz0⟩ := hm
  have hx : x ∈ P.sheet φ := connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩
  obtain ⟨hM, hB⟩ := hφ.isTopologicalManifoldWithBoundary_sheet
  have hor := isOrientableManifold_levelPart hN P.isCompactSide hφ.contMDiff_im
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet (fun y hy => hφ.regular y hy.1 hy.2)
    (fun y hy h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hφ.transverse y h0 hy.2)) ⟨x, hx⟩
  have := hM.locallyPathConnectedSpace
  have : CompactSpace (P.sheet φ) := isCompact_iff_compactSpace.1 hφ.isCompact_sheet
  set K := connectedComponentIn (P.sheet φ) x with hK
  have hsub : K ⊆ P.sheet φ := connectedComponentIn_subset _ _
  have hrange : range (inclusion hsub) = connectedComponent (⟨x, hx⟩ : P.sheet φ) := by
    rw [range_inclusion, hK, connectedComponentIn_eq_image hx]
    exact Subtype.val_injective.preimage_image _
  have hι : IsOpenEmbedding (inclusion hsub) :=
    ⟨IsEmbedding.inclusion hsub, hrange ▸ isOpen_connectedComponent⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 (by
    rw [hK, connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val)
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  have : Nonempty K := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
  have hKor := hor.of_isOpenEmbedding hι
  have hbd : ∀ y : K, y ∈ manifoldBoundary 2 K ↔ P.height y = 0 := fun y => by
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hι, hB]; rfl
  obtain ⟨g, b, hgb, -, -⟩ := hKor.exists_isSurfaceOfType ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨σ⟩ := hgb.boundaryComponents
  let v : manifoldBoundary 2 K → N := fun w => w.1.1
  have hv : IsEmbedding v := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hvr : v '' univ = K ∩ P.edge := by
    ext y
    refine ⟨?_, fun ⟨hy, hy0⟩ => ⟨⟨⟨y, hy⟩, (hbd _).2 hy0⟩, trivial, rfl⟩⟩
    rintro ⟨w, -, rfl⟩
    exact ⟨w.1.2, (hbd w.1).1 w.2⟩
  have hb : 0 < b := Fin.pos (σ (ConnectedComponents.mk ⟨⟨z, hz⟩, (hbd _).2 hz0⟩))
  refine ⟨g, b, hb, hgb, ext hbd, fun hpre => ?_, ?_⟩
  · exact hgb.eq_one_of_isPreconnected ⟨⟨z, hz⟩, (hbd _).2 hz0⟩
      (isPreconnected_iff_preconnectedSpace.2
        ⟨hv.isInducing.isPreconnected_image.1 (hvr.symm ▸ hpre)⟩)
  choose w hw using fun i : Fin b => ConnectedComponents.surjective_coe (σ.symm i)
  refine ⟨fun i => v '' connectedComponent (w i),
    fun i => isConnected_connectedComponent.image v hv.continuous.continuousOn, ?_⟩
  rw [← hvr, ← image_iUnion]
  congr 1
  refine (eq_univ_of_forall fun p => mem_iUnion.2 ⟨σ (ConnectedComponents.mk p), ?_⟩).symm
  exact ConnectedComponents.coe_eq_coe'.1 (by rw [hw, Equiv.symm_apply_apply])

end Canon.Sutured.Piece

end

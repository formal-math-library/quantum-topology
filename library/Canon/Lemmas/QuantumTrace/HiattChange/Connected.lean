/-
Smooth ideal triangulations of a connected oriented surface are joined by diagonal exchanges.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.QuantumTrace.Bridge.FaceFlipChain
import Canon.Lemmas.QuantumTrace.Bridge.SecondLift
import Canon.Lemmas.QuantumTrace.Components.FaceChainReindex
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.QuantumTrace.Flip.CutExchange
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.IdealRealization.ExchangeSmooth
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Smooth ideal triangulations of a connected surface are joined by diagonal exchanges

Any two smooth ideal triangulations of a connected oriented surface, with the same index sets,
are joined by a finite sequence of smooth ideal triangulations, each obtained from the previous
one by a straight diagonal exchange in a square of two different faces or by an isotopy and a
re-indexing that carry the faces onto the faces
(`Surface.IdealTriangulation.IsFaceMoveChain`).

The proof goes through the universal cover.  The first triangulation `lam` gives a universal
cover of the surface with its Farey set, in which it lifts to an ideal triangulation on the
Farey set (`FareySet.IdealTriangulation.exists_marking_of_connected`); the second triangulation
`lam'` lifts to the same cover
(`FareySet.IdealTriangulation.exists_isLabelling_isCornerMap_hasFaceLifts`).  On the Farey set
the two lifts are joined by diagonal exchanges, and this chain is followed on the surface
(`FareySet.IdealTriangulation.isFaceMoveChain_of_hasFaceLifts`): before each exchange the
triangulation is replaced by the image of its flat model under a diffeomorphism, for which the
straight diagonal exchange is smooth.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_isFaceReparam_diagonalExchange`: a smooth ideal
  triangulation has a smooth re-parametrisation all of whose straight diagonal exchanges are
  smooth.
* `Surface.IdealTriangulation.IsSmooth.isFaceMoveChain_of_connectedSpace`: two smooth ideal
  triangulations of a connected oriented surface are joined by a sequence of straight diagonal
  exchanges and of face-wise isotopies and re-indexings of smooth ideal triangulations.
-/

open scoped Manifold ContDiff
open Surface

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}

/-- **A smooth triangulation in which the straight diagonal exchanges are smooth.**  A smooth
ideal triangulation `μ` of an oriented surface has a smooth re-parametrisation `μ₁` (the same
table of sides, every face composed with a homeomorphism of the triangle that fixes the sides)
such that the straight diagonal exchange of `μ₁` in any square of two different faces is
smooth: `μ₁` is the image of the flat triangulation of the glued triangles of `μ` under a
diffeomorphism onto the surface. -/
theorem IsSmooth.exists_isFaceReparam_diagonalExchange [DecidableEq F]
    {μ : IdealTriangulation S F E} (h : μ.IsSmooth (𝓡∂ 2) o) :
    ∃ μ₁ : IdealTriangulation S F E, μ₁.IsSmooth (𝓡∂ 2) o ∧ μ.IsFaceReparam μ₁ ∧
      ∀ (f₁ f₂ : F) (k₁ k₂ : Fin 3) (hf : f₁ ≠ f₂) (hd : μ₁.side f₁ k₁ = μ₁.side f₂ k₂),
        (μ₁.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o := by
  have hs : Fact (SideLeTwo μ.side) := ⟨μ.side_le_two⟩
  have hfin : Finite F := μ.finite_faces
  obtain ⟨Θ, hΘo, hΘf⟩ := h.exists_diffeomorph_idealRealization_faceMap
  have hΘs : o.Preserves (IdealRealization.orientation (side := μ.side)) Θ.symm :=
    hΘo.diffeomorph_symm
  have hΘc : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Θ.symm := Θ.symm.contMDiff
  refine ⟨(ofSide μ.side μ.side_surjective μ.side_le_two).congr Θ.toHomeomorph, ?_, ?_, ?_⟩
  · refine IsSmooth.of_comp_faceMap
      (isSmooth_ofSideEquiv (ε := Equiv.refl F) hfin μ.side_surjective) hΘc hΘs id fun f x => ?_
    exact Θ.symm_apply_apply _
  · exact IsFaceReparam.of_forall_side_eq rfl hΘf
  · intro f₁ f₂ k₁ k₂ hf hd
    refine IsSmooth.of_comp_faceMap (isSmooth_diagonalExchange_ofSide μ.side_surjective hf hd)
      hΘc hΘs id fun f x => ?_
    exact Θ.symm_apply_apply _

/-- Two smooth ideal triangulations of a connected oriented surface with faces indexed by
`Fin n` are joined by a sequence of straight diagonal exchanges and of face-wise isotopies and
re-indexings of smooth ideal triangulations. -/
theorem IsSmooth.isFaceMoveChain_of_connectedSpace_fin [ConnectedSpace S] {n : ℕ}
    {lam lam' : IdealTriangulation S (Fin n) E} (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hlam' : lam'.IsSmooth (𝓡∂ 2) o) : IsFaceMoveChain (IsSmooth (𝓡∂ 2) o) lam lam' := by
  have : T2Space S := lam.t2Space
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_marking_of_connected lam
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', T', π', hπ', hL'⟩ :=
    FareySet.IdealTriangulation.exists_marking_of_connected lam'
  have : LocallyPathConnectedSpace X :=
    T.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X' :=
    T'.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace
  obtain ⟨label₁, π₁, hT₁, hπ₁, hL₁⟩ :=
    T.exists_isLabelling_isCornerMap_hasFaceLifts hlam hπ hL T' hlam' hπ' hL'
  exact T.isFaceMoveChain_of_hasFaceLifts
    (fun μ hμ => hμ.exists_isFaceReparam_diagonalExchange) hlam hlam' hπ hL hT₁ hπ₁ hL₁

/-- **Smooth ideal triangulations of a connected surface are joined by diagonal exchanges.**
Any two ideal triangulations of a connected oriented surface, with the same index sets and
smooth for the orientation, are joined by a finite sequence of smooth ideal triangulations in
which each is obtained from the previous one by a straight diagonal exchange in a square of two
different faces, or by an isotopy and a re-indexing of the faces and of the edges that carry
every face onto a face, side by side. -/
theorem IsSmooth.isFaceMoveChain_of_connectedSpace [ConnectedSpace S] [DecidableEq F]
    {lam lam' : IdealTriangulation S F E} (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hlam' : lam'.IsSmooth (𝓡∂ 2) o) : IsFaceMoveChain (IsSmooth (𝓡∂ 2) o) lam lam' := by
  have hfin : Finite F := lam.finite_faces
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  exact isFaceMoveChain_isSmooth_of_reindexBoth e.symm (Equiv.refl E)
    (IsSmooth.isFaceMoveChain_of_connectedSpace_fin (hlam.reindexBoth e.symm (Equiv.refl E))
      (hlam'.reindexBoth e.symm (Equiv.refl E)))

end IdealTriangulation

end Surface

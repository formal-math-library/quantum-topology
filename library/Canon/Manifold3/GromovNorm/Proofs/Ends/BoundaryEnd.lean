/-
A boundary component of a compact 3-manifold gives an end of its interior.
-/
import Canon.Bridge.Proofs.Hyperbolic.TorusEnd
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Ends from boundary components

A collar of the boundary of a compact manifold gives for each component `C` of the boundary an
open embedding of `C × ℝ` in the interior with closed upper parts.

## Main results

* `Manifold3.GromovThurston.exists_end_of_boundaryComponent`: the end of a boundary component.
-/

noncomputable section

open Set Topology TopManifold
open scoped unitInterval

namespace Manifold3.GromovThurston

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {X : Type*} [TopologicalSpace X]

/-- A component of the boundary of a compact 3-manifold gives an end of every space homeomorphic
to the interior. -/
theorem exists_end_of_boundaryComponent (hM : IsTopologicalManifold 3 M)
    (ψ : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) (x : TopManifold.boundary 3 M) :
    CompactSpace (connectedComponent x) ∧
      ∃ e : connectedComponent x × ℝ → X, IsOpenEmbedding e ∧
        ∀ t : ℝ, IsClosed (e '' {q | t ≤ q.2}) := by
  have := hM.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1
    (IsTopologicalManifold.isTopologicalManifold_boundary (n := 2) hM)
  have : LocallyConnectedSpace ↥(TopManifold.boundary 3 M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hBc : IsClosed (TopManifold.boundary 3 M) :=
    isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart
  have : CompactSpace ↥(TopManifold.boundary 3 M) := isCompact_iff_compactSpace.1 hBc.isCompact
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  refine ⟨this, ?_⟩
  obtain ⟨k, hk, hk0, hkb, hko⟩ := exists_boundaryCollar hM
  let ι : Ico (0 : ℝ) 1 → I := inclusion Ico_subset_Icc_self
  let c : ↥(TopManifold.boundary 3 M) × Ico (0 : ℝ) 1 → M := fun p => k (p.1, ι p.2)
  have hc : IsOpenEmbedding c := by
    refine ⟨hk.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion _)), ?_⟩
    convert hko using 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.2.2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, p.2.2.1, hp⟩), rfl⟩
  let eM : connectedComponent x × ℝ → M := fun q => c (q.1.1, collarHeight q.2)
  have heM : IsOpenEmbedding eM :=
    hc.comp (isOpen_connectedComponent.isOpenEmbedding_subtypeVal.prodMap
      isOpenEmbedding_collarHeight)
  have hmem : ∀ q, eM q ∈ (TopManifold.boundary 3 M)ᶜ := fun q hq =>
    (collarHeight_pos q.2).ne' (congrArg Subtype.val (hkb _ _ hq))
  let e : connectedComponent x × ℝ → X := fun q => ψ ⟨eM q, hmem q⟩
  refine ⟨e, ψ.isOpenEmbedding.comp (IsOpenEmbedding.of_comp _
    hBc.isOpen_compl.isOpenEmbedding_subtypeVal heM), fun t => ?_⟩
  have hcpt : IsCompact
      (k '' ((connectedComponent x) ×ˢ {r : I | (r : ℝ) ≤ collarHeight t})) :=
    (isClosed_connectedComponent.isCompact.prod
      (isClosed_le continuous_subtype_val continuous_const).isCompact).image k.continuous
  have : e '' {q | t ≤ q.2} = ψ '' (Subtype.val ⁻¹'
      (k '' ((connectedComponent x) ×ˢ {r : I | (r : ℝ) ≤ collarHeight t}))) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨(q.1.1, ι (collarHeight q.2)), ⟨q.1.2, collarHeight_le_iff.2 hq⟩, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨⟨b, r⟩, ⟨hb, hr⟩, hy⟩, rfl⟩
      have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 fun h => y.2 <| by
        rw [← hy, show r = 0 from Subtype.ext h.symm, hk0]
        exact b.2
      let r' : Ico (0 : ℝ) 1 :=
        ⟨r, r.2.1, (show (r : ℝ) ≤ collarHeight t from hr).trans_lt (collarHeight t).2.2⟩
      refine ⟨(⟨b, hb⟩, Real.log ((r' : ℝ)⁻¹ - 1)), collarHeight_le_iff.1 ?_,
        congrArg ψ (Subtype.ext ?_)⟩
      · rw [collarHeight_log (r := r') hpos]
        exact hr
      · show k (b, ι (collarHeight (Real.log ((r' : ℝ)⁻¹ - 1)))) = y.1
        rw [collarHeight_log (r := r') hpos]
        exact hy
  rw [this]
  exact ψ.isClosedMap _ (hcpt.isClosed.preimage continuous_subtype_val)

end Manifold3.GromovThurston

end

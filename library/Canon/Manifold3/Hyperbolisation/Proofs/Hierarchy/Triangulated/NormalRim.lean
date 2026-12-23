/-
The rim fields of a normal cut from a rim stage.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Stage
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerStrips

/-!
# Normal rims

If a polyhedral surface in a level, read in the polyhedron as a space, is without shortcuts along
the frontier of the cusp part, its rim meets the cusp part as the rim of a normal cut does.

## Main results

* `Manifold3.Hyperbolisation.IsRimStage.rim_normal`
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] {A C L S : Set E}

/-- **Rims without shortcuts are normal.** -/
theorem IsRimStage.rim_normal (hM : IsTopologicalManifold 3 A) (hA : IsConnected A)
    {T : Canon.TwoSidedCut A} (hT : T.surface = Subtype.val ⁻¹' S) (hCA : C ⊆ setBoundary A)
    {Q : Set A} (h : IsRimStage T (boundary 3 A) (Subtype.val ⁻¹' C) Q (Subtype.val ⁻¹' L)) :
    S ∩ C ∩ outerBoundary A C ⊆ L ∧
    (∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v)) ∧
    ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
      ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C),
        Disjoint (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w)
            (p ⁻¹' (Subtype.val ⁻¹' L ∪ closure (boundary 3 A \ Subtype.val ⁻¹' C))) ∨
          ∃ a b, connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w ∩
                p ⁻¹' (Subtype.val ⁻¹' L) = {a, b} ∧
            connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ≠
              connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) b := by
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hA
  have : LocallyPathConnectedSpace A := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := IsSplitting.exists_nhds_loops_null hM
  obtain ⟨W₀, _, p₀, hp₀, hsurj, hsc, -⟩ := Canon.exists_simplyConnected_covering hloc
  have hQS : Q ∩ T.surface ⊆ Subtype.val ⁻¹' L :=
    h.inter_subset hloc ⟨W₀, _, p₀, hp₀, hsurj, hsc⟩
  refine ⟨?_, fun W _ p hp u v => hT ▸ h.once hloc hp u v, fun W _ p hp w hw => ?_⟩
  · rintro z ⟨⟨hzS, hzC⟩, hzO⟩
    obtain ⟨w, -, rfl⟩ := hCA hzC
    refine hQS ⟨h.frontier.ge ⟨hzC, ?_⟩, hT ▸ hzS⟩
    rw [← preimage_outerBoundary]
    exact hzO
  · rw [← hT] at hw ⊢
    exact h.span hloc hp hQS hw

end Manifold3.Hyperbolisation

end

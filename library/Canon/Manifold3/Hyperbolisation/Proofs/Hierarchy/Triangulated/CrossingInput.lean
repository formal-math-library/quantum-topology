/-
Crossed cusps of a level.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CrossedCusp.Region
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspBoxInput
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralBand
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.RimNoncompact
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerStrips

/-!
# Crossed cusps of a level

A band in a level whose rim leaves the cusp part only at sides, meets each lifted cusp component
once, spans it and has no null circle in the boundary crosses lifted cusps as a normal cut does.

## Main results

* `Manifold3.Hyperbolisation.IsTowerShape.rim_arc`: the arcs of the rim.
* `Manifold3.Hyperbolisation.IsTowerShape.crossing`: what a piece has of a lifted cusp component.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex TopManifold Canon

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A C L P S H : Set E} (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
  (hb : IsPolyhedralBand A S H) (hfront : S ∩ C ∩ outerBoundary A C ⊆ L)
  (hspan : ∀ (W : Type) [TopologicalSpace W] (p : W → A), IsUniversalCover p →
    ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C),
      Disjoint (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w)
          (p ⁻¹' (Subtype.val ⁻¹' L ∪ closure (boundary 3 A \ Subtype.val ⁻¹' C))) ∨
        ∃ a b, connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w ∩
              p ⁻¹' (Subtype.val ⁻¹' L) = {a, b} ∧
          connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ≠
            connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) b)
  (hess : ∀ e : C(Circle, ↥(boundary 3 A)), IsEmbedding e → (∀ u, ((e u : A) : E) ∈ S) →
    ¬ e.Nullhomotopic)

include h hs hb hfront hess in
/-- The collar of a band, with what the lemmas on lifted rims ask of it. -/
theorem IsTowerShape.exists_rim_cut :
    ∃ T : TwoSidedCut A, T.surface = Subtype.val ⁻¹' S ∧ IsTopologicalManifold 2 T.surface ∧
      IsClosed (Subtype.val ⁻¹' C : Set A) ∧ (Subtype.val ⁻¹' C : Set A) ⊆ boundary 3 A ∧
      T.surface ∩ Subtype.val ⁻¹' C ∩ closure (boundary 3 A \ Subtype.val ⁻¹' C) ⊆
        Subtype.val ⁻¹' L ∧
      ∀ (W : Type) [TopologicalSpace W] (p : W → A), IsUniversalCover p →
        ∀ z, p z ∈ T.surface ∩ boundary 3 A →
          connectedComponentIn (p ⁻¹' (T.surface ∩ boundary 3 A)) z ⊆
            p ⁻¹' (Subtype.val ⁻¹' C) →
          ¬ IsCompact (connectedComponentIn (p ⁻¹' (T.surface ∩ boundary 3 A)) z) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron)
  obtain ⟨c, hc, hc0, -⟩ := hb.exists_collar
  have hS : IsTopologicalManifold 2 (Subtype.val ⁻¹' S : Set A) := hb.witness.2.2.2.1
  let T : TwoSidedCut A := ⟨Subtype.val ⁻¹' S, c, hb.witness.1.2.1.isCompact, hc, hc0⟩
  refine ⟨T, rfl, hS,
    (GluingSpines.isCompact_of_isCompactPolyhedron h.cusp).isClosed.preimage continuous_subtype_val,
    fun y hy => ?_, ?_, fun W _ p hp z hz hsub =>
      hs.not_isCompact_lifted_rim h T hS hess hp hz hsub⟩
  · obtain ⟨x, hx, hxy⟩ := h.cusp_subset hy
    exact Subtype.ext hxy ▸ hx
  · rw [← preimage_outerBoundary]
    exact fun y hy => hfront ⟨hy.1, hy.2⟩

include h hs hb hfront hspan hess in
/-- **The arcs of the rim**: the field of a normal cut. -/
theorem IsTowerShape.rim_arc (W : Type) [TopologicalSpace W] (p : W → A) (hp : IsUniversalCover p) :
    ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C),
      let Z := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w
      IsPreconnected (Z \ p ⁻¹' (Subtype.val ⁻¹' L)) ∧
        (Disjoint Z (p ⁻¹' (Subtype.val ⁻¹' L)) →
          Disjoint (connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) (p w))
            (Subtype.val ⁻¹' L) ∧ ¬ IsCompact Z) := by
  obtain ⟨T, hTS, hS, hK, hKb, hfr, hrim⟩ := hs.exists_rim_cut h hb hfront hess
  have := h.isManifold.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  intro w hw
  rw [← hTS] at hw ⊢
  refine ⟨Pattern.isPreconnected_arc_diff hp hS hK hKb isClosed_closure subset_closure hfr
    (fun z hz => (hspan W p hp z (hTS ▸ hz)).imp
      (fun hd => hTS ▸ hd.mono_right (preimage_mono subset_union_left)) (fun he => hTS ▸ he))
    (hrim W p hp) hw, fun hd => ⟨Pattern.disjoint_component_sides hp hS hK hKb hfr hw hd, ?_⟩⟩
  have heq := Pattern.rim_component_eq hp hS hK hKb hfr hw hd
  rw [← heq]
  refine hrim W p hp w ⟨hw.1, hKb hw.2⟩ ?_
  rw [heq]
  exact fun y hy => (connectedComponentIn_subset (p ⁻¹' (T.surface ∩ Subtype.val ⁻¹' C)) w hy).2

include h hs hb hfront hspan hess in
/-- **What a piece has of a lifted cusp component**: the field of a normal cut. -/
theorem IsTowerShape.crossing
    (honce : ∀ (W : Type) [TopologicalSpace W] (p : W → A), IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v))
    (W : Type) [TopologicalSpace W] (p : W → A) (hp : IsUniversalCover p) :
    ∀ u w : W, (p u : E) ∉ S → (p w : E) ∈ C →
      let P := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w
      let R := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) u
      let Q := (P ∩ R) \ p ⁻¹' (closure (boundary 3 A \ Subtype.val ⁻¹' C))
      let E' := P ∩ closure R ∩ p ⁻¹' (Subtype.val ⁻¹' S)
      let T := P ∩ closure R ∩ p ⁻¹' (Subtype.val ⁻¹' L)
      IsPreconnected Q ∧
        ((T ∩ p ⁻¹' (Subtype.val ⁻¹' S)).Nonempty →
          IsCompact (P ∩ closure R) ∧
          (∀ z ∈ E', ¬ Disjoint
            (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) z)
            (p ⁻¹' (Subtype.val ⁻¹' L))) ∧
          (∀ a ∈ E', ∀ b ∈ E', ∀ z ∈ E', b ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) a ∨
            z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) a ∨
              z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) b) ∧
          (∀ a ∈ E', E' ⊆ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) a →
            (closure Q ∩ p ⁻¹' (closure (boundary 3 A \ Subtype.val ⁻¹' C) \
              (Subtype.val ⁻¹' L ∪ Subtype.val ⁻¹' S))).Nonempty) ∧
          ∀ a ∈ T, ∀ b ∈ T, ∀ z ∈ T, b ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ∨
            z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ∨
              z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) b) := by
  obtain ⟨T, hTS, hS, hK, hKb, hfr, hrim⟩ := hs.exists_rim_cut h hb hfront hess
  have : CompactSpace A := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron)
  have := h.isManifold.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have := hp.simplyConnectedSpace
  have : PathConnectedSpace A := hp.surjective.pathConnectedSpace hp.isCoveringMap.continuous
  intro u w hu hw
  rw [← hTS]
  exact Pattern.crossing_regions hp (IsSplitting.exists_nhds_loops_null h.isManifold) hS hK hKb
    isClosed_closure subset_closure hfr (hs.side_subset_outer h) (hTS.symm ▸ honce W p hp)
    (fun z hz => (hspan W p hp z (hTS ▸ hz)).imp
      (fun hd => hTS ▸ hd.mono_right (preimage_mono subset_union_left)) (fun he => hTS ▸ he))
    (hrim W p hp) (hs.exists_cuspBox h hp) u (show p u ∉ T.surface from hTS.symm ▸ hu) hw

end Manifold3.Hyperbolisation

/-
The part of a cut space over a component of the cusp part.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Rim
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerCut
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.Ball
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.CutModel
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.RimPieces
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ThinRims

/-!
# The cut of a component of the cusp part

Over a component of the cusp part the projection of a cut space is a cut along the rim.  What is
off the rim is dense there: the rest of the old boundary is a surface with the rim as boundary, and
the points of the rim on the frontier of the cusp part are ends of its arcs.  So models of the cut
component parametrise the components of the new cusp part.

## Main results

* `Manifold3.Hyperbolisation.IsBandCut.isCutMap_piece`: the cut map.
* `Manifold3.Hyperbolisation.IsBandCut.dense_piece`: the rim is nowhere dense there.
* `Manifold3.Hyperbolisation.IsBandCut.exists_child_homeomorph`: the components.
* `Manifold3.Hyperbolisation.IsBandCut.mem_outerBoundary_child_iff`: their frontier.
-/

noncomputable section

open Set Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S C L P H : Set E}
  {A' : Set (E × ℝ)}

/-- Near a point off the frontier the boundary is in the component. -/
theorem eventually_mem_component (hC : IsCompactPolyhedron C) {z : E}
    (hzo : z ∉ outerBoundary A C) :
    ∀ᶠ w in 𝓝 z, w ∈ setBoundary A → w ∈ connectedComponentIn C z := by
  have hCc := (GluingSpines.isCompact_of_isCompactPolyhedron hC).isClosed
  have hclosed : IsClosed (⋃₀ ({K | ∃ y ∈ C, K = connectedComponentIn C y} \
      {connectedComponentIn C z})) := by
    rw [sUnion_eq_biUnion]
    refine (finite_cuspComponents hC).sdiff.isClosed_biUnion ?_
    rintro K ⟨⟨y, hy, rfl⟩, -⟩
    refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hy))
      (closure_minimal (connectedComponentIn_subset _ _) hCc)
  have hnot : z ∉ ⋃₀ ({K | ∃ y ∈ C, K = connectedComponentIn C y} \
      {connectedComponentIn C z}) := by
    rintro ⟨K, ⟨⟨y, hy, rfl⟩, hne⟩, hzK⟩
    exact hne (connectedComponentIn_eq hzK)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzo,
    hclosed.isOpen_compl.mem_nhds hnot] with w h1 h2 hw
  have hwC : w ∈ C := by_contra fun h => h1 (subset_closure ⟨hw, h⟩)
  by_contra h
  exact h2 ⟨_, ⟨⟨w, hwC, rfl⟩, fun e =>
    h ((e : connectedComponentIn C w = _) ▸ mem_connectedComponentIn hwC)⟩,
    mem_connectedComponentIn hwC⟩

namespace IsBandCut

/-- **The cut map** over a part of the cut polyhedron. -/
theorem isCutMap_piece (h : IsBandCut A S A') {K : Set E} (hK : K ⊆ A) :
    IsCutMap (fun y : ↥(A' ∩ Prod.fst ⁻¹' K) => (⟨(y : E × ℝ).1, y.2.2⟩ : K))
      (Subtype.val ⁻¹' S) where
  continuous := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  surjective r := by
    obtain ⟨y, hy, hyr⟩ := h.exists_preimage (hK r.2)
    exact ⟨⟨y, hy, show y.1 ∈ K by rw [hyr]; exact r.2⟩, Subtype.ext hyr⟩
  injOn y hy z _ he := Subtype.ext (h.eq_of_fst_eq y.2.1 z.2.1 hy (congrArg Subtype.val he))
  pair r hr := by
    obtain ⟨a, ha, har⟩ := h.isSplitting.image_left.symm.subset
      (show (⟨r, hK r.2⟩ : A) ∈ Subtype.val ⁻¹' S from hr)
    obtain ⟨b, hb, hbr⟩ := h.isSplitting.image_right.symm.subset
      (show (⟨r, hK r.2⟩ : A) ∈ Subtype.val ⁻¹' S from hr)
    have ha1 : (a : E × ℝ).1 = r := congrArg Subtype.val har
    have hb1 : (b : E × ℝ).1 = r := congrArg Subtype.val hbr
    refine ⟨⟨a, a.2, show (a : E × ℝ).1 ∈ K by rw [ha1]; exact r.2⟩,
      ⟨b, b.2, show (b : E × ℝ).1 ∈ K by rw [hb1]; exact r.2⟩, fun e => ?_,
      Subset.antisymm (fun y hy => ?_) ?_⟩
    · have h01 : (a : E × ℝ).2 = (b : E × ℝ).2 :=
        congrArg (fun y : ↥(A' ∩ Prod.fst ⁻¹' K) => (y : E × ℝ).2) e
      rw [ha.2, hb.2] at h01
      exact zero_ne_one h01
    · have hy1 : (y : E × ℝ).1 = r := congrArg Subtype.val hy
      rcases h.snd_eq y.2.1 (hy1.symm ▸ hr) with h0 | h1
      · exact Or.inl (Subtype.ext (Prod.ext (hy1.trans ha1.symm) (h0.trans ha.2.symm)))
      · exact Or.inr (Subtype.ext (Prod.ext (hy1.trans hb1.symm) (h1.trans hb.2.symm)))
    · rintro y (rfl | rfl)
      exacts [Subtype.ext ha1, Subtype.ext hb1]

variable (hl : IsTowerLevel A C L P) (hconn : IsConnected A) (hband : IsPolyhedralBand A S H)
  (h : IsBandCut A S A') (hn : IsNormalCut A C L S)
  {W : Type} [TopologicalSpace W] {p : W → A} (hW : Canon.IsUniversalCover p)
include hl hconn hband h hn hW

/-- **What is off the rim is dense** over a component of the cusp part. -/
theorem dense_piece {x : E} :
    Dense ({y | (y : E × ℝ).1 ∉ S} :
      Set ↥(A' ∩ Prod.fst ⁻¹' connectedComponentIn C x)) := by
  set K := connectedComponentIn C x
  have hKC : K ⊆ C := connectedComponentIn_subset C x
  have hAc := GluingSpines.isCompact_of_isCompactPolyhedron hl.isCompactPolyhedron
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have : CompactSpace A' := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron)
  have := hl.isManifold.toOther.locallyPathConnectedSpace
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hconn
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hSc : IsClosed S :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hband.surface_isCompactPolyhedron).isClosed
  obtain ⟨c, hc, hc0, -⟩ := hband.exists_collar
  let D : Canon.TwoSidedCut A :=
    ⟨Subtype.val ⁻¹' S, c, (hSc.preimage continuous_subtype_val).isCompact, hc, hc0⟩
  have hq : IsSplitting h.mapsTo.restrict D.surface _ _ := h.isSplitting
  have hS : IsTopologicalManifold 2 D.surface := hband.witness.1.isTopologicalManifold hl.isManifold
  have hR := hq.isTopologicalManifold_rim h.isManifold hl.isManifold hS
  have hbR := hq.boundary_rim h.isManifold hl.isManifold hS
  have hdense := dense_compl_boundary_of_forall_exists_chart (n := 2)
    fun a : ↥(h.mapsTo.restrict ⁻¹' boundary 3 A) => hR.exists_halfSpace_chart a
  set T : Set ↥(A' ∩ Prod.fst ⁻¹' K) := {y | (y : E × ℝ).1 ∉ S}
  -- off the frontier the rest of the boundary surrounds the point
  have hinner : ∀ y : ↥(A' ∩ Prod.fst ⁻¹' K), (y : E × ℝ).1 ∉ outerBoundary A C →
      y ∈ closure T := fun y hyo => by
    have hyb : (y : E × ℝ).1 ∈ setBoundary A := hl.cusp_subset (hKC y.2.2)
    obtain ⟨z, hz, hzy⟩ := hyb
    let a : ↥(h.mapsTo.restrict ⁻¹' boundary 3 A) := ⟨⟨y, y.2.1⟩,
      show (⟨(y : E × ℝ).1, h.mapsTo y.2.1⟩ : A) ∈ boundary 3 A by
        rw [show (⟨(y : E × ℝ).1, h.mapsTo y.2.1⟩ : A) = z from Subtype.ext hzy.symm]
        exact hz⟩
    rw [mem_closure_iff]
    intro O hO hyO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨V, hV, hVo, hyV⟩ := _root_.mem_nhds_iff.1
      (eventually_mem_component hl.cusp hyo)
    obtain ⟨b, hb, hbO, hbV⟩ := hdense.exists_mem_open
      ((hO'.preimage continuous_subtype_val).preimage continuous_subtype_val |>.inter
        ((hVo.preimage continuous_fst).preimage continuous_subtype_val |>.preimage
          continuous_subtype_val)) ⟨a, hyO, hyV⟩
    have hbS : (b.1 : E × ℝ).1 ∉ S := fun hS' => hb (by
      rw [hbR]
      exact h.isSplitting.preimage_eq.subset (show b.1 ∈ _ from hS'))
    have hbK : (b.1 : E × ℝ).1 ∈ K := by
      rw [show K = connectedComponentIn C (y : E × ℝ).1 from connectedComponentIn_eq y.2.2]
      exact hV hbV ⟨_, b.2, rfl⟩
    exact ⟨⟨b.1, b.1.2, hbK⟩, hbO, hbS⟩
  intro y
  by_cases hyS : (y : E × ℝ).1 ∈ S
  swap
  · exact subset_closure hyS
  by_cases hyo : (y : E × ℝ).1 ∈ outerBoundary A C
  swap
  · exact hinner y hyo
  -- an end of an arc is a limit of inner points of it on the same copy
  have hyA : (y : E × ℝ).1 ∈ A := h.mapsTo y.2.1
  have hyC : (y : E × ℝ).1 ∈ C := hKC y.2.2
  have hyL : (y : E × ℝ).1 ∈ L := hn.rim_frontier ⟨⟨hyS, hyC⟩, hyo⟩
  have hyR : (⟨_, hyA⟩ : A) ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) := ⟨hyS, hyC⟩
  rcases hn.rim_piece_cases hl.cusp_subset
    (GluingSpines.isCompact_of_isCompactPolyhedron hl.cusp).isClosed
    (hSc.preimage continuous_subtype_val) hband.witness.1 hS hW
    (z := ⟨_, hyA⟩) ⟨hyS, hyC⟩ with ⟨e, -, her, heL, -⟩ | ⟨e, -, her, -, heL, -⟩
  swap
  · obtain ⟨u, hu⟩ := her.ge (mem_connectedComponentIn hyR)
    exact absurd (show (e u : E) ∈ L by rw [hu]; exact hyL) (heL u)
  have heR : ∀ t, e t ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) := fun t =>
    connectedComponentIn_subset _ _ (her.le (mem_range_self t))
  have heK : ∀ t, (e t : E) ∈ K := fun t => by
    rw [show K = connectedComponentIn C (y : E × ℝ).1 from connectedComponentIn_eq y.2.2]
    exact (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨⟨_, hyA⟩, mem_connectedComponentIn hyR, rfl⟩
      (image_subset_iff.2 fun z hz => (connectedComponentIn_subset _ _ hz).2)
      (mem_image_of_mem _ (her.le (mem_range_self t)))
  have hlift : ∀ t, ((e t : E), (y : E × ℝ).2) ∈ A' := fun t => by
    rcases h.snd_eq y.2.1 hyS with h0 | h1
    · obtain ⟨z, hz, hzt⟩ := h.isSplitting.image_left.symm.subset
        (show e t ∈ Subtype.val ⁻¹' S from (heR t).1)
      rw [h0, show ((e t : E), (0 : ℝ)) = z from Prod.ext (congrArg Subtype.val hzt).symm hz.2.symm]
      exact z.2
    · obtain ⟨z, hz, hzt⟩ := h.isSplitting.image_right.symm.subset
        (show e t ∈ Subtype.val ⁻¹' S from (heR t).1)
      rw [h1, show ((e t : E), (1 : ℝ)) = z from Prod.ext (congrArg Subtype.val hzt).symm hz.2.symm]
      exact z.2
  let g : unitInterval → ↥(A' ∩ Prod.fst ⁻¹' K) := fun t =>
    ⟨((e t : E), (y : E × ℝ).2), hlift t, heK t⟩
  have hg : Continuous g :=
    ((continuous_subtype_val.comp e.continuous).prodMk continuous_const).subtype_mk _
  obtain ⟨t₀, ht₀⟩ :=
    her.ge (mem_connectedComponentIn hyR)
  have hgy : g t₀ = y := Subtype.ext (Prod.ext (congrArg Subtype.val ht₀) rfl)
  have hd : Dense {t : unitInterval | t ≠ 0 ∧ t ≠ 1} := fun t => by
    rw [closure_subtype]
    refine closure_mono (show Ioo (0 : ℝ) 1 ⊆ Subtype.val '' {t : unitInterval | t ≠ 0 ∧ t ≠ 1}
      from fun s hs => ⟨⟨s, Ioo_subset_Icc_self hs⟩,
      ⟨fun h => hs.1.ne' (congrArg Subtype.val h), fun h => hs.2.ne (congrArg Subtype.val h)⟩,
      rfl⟩) ?_
    rw [closure_Ioo zero_ne_one]
    exact t.2
  have hin : g '' {t | t ≠ 0 ∧ t ≠ 1} ⊆ closure T := by
    rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
    refine hinner _ fun ho => ?_
    exact ((heL t).1 (hn.rim_frontier ⟨heR t, ho⟩)).elim h0 h1
  rw [← hgy]
  exact closure_minimal hin isClosed_closure
    (image_closure_subset_closure_image hg ⟨t₀, hd t₀, rfl⟩)

/-- **The components of the new cusp part** over a component of the old one are the parts of a
model. -/
theorem exists_child_homeomorph {N κ : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [Finite κ] {B : Set N} (hB : IsThin B) {y : E × ℝ}
    (hy : y ∈ A' ∩ Prod.fst ⁻¹' C) {f : (Σ _ : κ, N) → ↥(connectedComponentIn C y.1)}
    (hf : IsCutMap f (Subtype.val ⁻¹' S)) (hfB : ∀ z, (f z : E) ∈ S → z.2 ∈ B) :
    ∃ (k : κ) (e : N ≃ₜ ↥(connectedComponentIn (A' ∩ Prod.fst ⁻¹' C) y)),
      ∀ m, ((e m : E × ℝ).1) = f ⟨k, m⟩ := by
  revert hf hfB f
  set K := connectedComponentIn C y.1
  intro f hf hfB
  have hKC : K ⊆ C := connectedComponentIn_subset C y.1
  have hKA : K ⊆ A := (hKC.trans hl.cusp_subset).trans (setBoundary_subset A)
  set Q := A' ∩ Prod.fst ⁻¹' K
  have : CompactSpace ↥Q := by
    refine isCompact_iff_compactSpace.1 ((GluingSpines.isCompact_of_isCompactPolyhedron
      h.isCompactPolyhedron).inter_right (IsClosed.preimage continuous_fst ?_))
    refine isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hy.2))
      (closure_minimal hKC (GluingSpines.isCompact_of_isCompactPolyhedron hl.cusp).isClosed))
  have hthin := hB.sigma (ι := κ)
  have hsub : f ⁻¹' (Subtype.val ⁻¹' S) ⊆ {z : Σ _ : κ, N | z.2 ∈ B} := fun z hz => hfB z hz
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_cut hf (h.isCutMap_piece hKA)
    (hthin.dense_compl hsub) (h.dense_piece hl hconn hband hn hW) fun m U hU => by
      obtain ⟨V, hV, hVU, hc⟩ := hthin.exists_nhds_isPreconnected hsub m U hU
      exact ⟨V, hV, hVU, by rwa [Set.sdiff_eq] at hc⟩
  have hyQ : y ∈ Q := ⟨hy.1, mem_connectedComponentIn hy.2⟩
  obtain ⟨⟨k, x⟩, hkx⟩ := Φ.surjective ⟨y, hyQ⟩
  have hcomp : connectedComponentIn (A' ∩ Prod.fst ⁻¹' C) y =
      Subtype.val '' (Φ '' range (Sigma.mk (β := fun _ : κ => N) k)) := by
    rw [← connectedComponent_eq_image_sigma Φ k x, hkx, ← connectedComponentIn_eq_image hyQ]
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy) fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1, ?_⟩)
      (connectedComponentIn_mono y fun z hz => ⟨hz.1, hKC hz.2⟩)
    exact (isPreconnected_connectedComponentIn.image Prod.fst
      continuous_fst.continuousOn).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn hy, rfl⟩
      (image_subset_iff.2 fun w hw => (connectedComponentIn_subset _ _ hw).2) ⟨z, hz, rfl⟩
  have hj : IsEmbedding fun m : N => (Φ ⟨k, m⟩ : E × ℝ) :=
    IsEmbedding.subtypeVal.comp (Φ.isEmbedding.comp IsEmbedding.sigmaMk)
  have hr : range (fun m : N => (Φ ⟨k, m⟩ : E × ℝ)) =
      connectedComponentIn (A' ∩ Prod.fst ⁻¹' C) y := by
    rw [hcomp, ← range_comp, ← range_comp]
    rfl
  exact ⟨k, hj.toHomeomorph.trans (Homeomorph.setCongr hr),
    fun m => congrArg Subtype.val (hΦ ⟨k, m⟩)⟩

omit hconn hn hW in
/-- **The frontier of the new cusp part** lies over the old one and over the surface. -/
theorem mem_outerBoundary_child_iff {y : E × ℝ} (hy : y ∈ A' ∩ Prod.fst ⁻¹' C) :
    y ∈ outerBoundary A' (A' ∩ Prod.fst ⁻¹' C) ↔ y.1 ∈ S ∨ y.1 ∈ outerBoundary A C := by
  have hSc : IsClosed S :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hband.surface_isCompactPolyhedron).isClosed
  refine ⟨fun h' => ?_, h.mem_outerBoundary hl.cusp_subset hSc hband.witness.1 hy.1⟩
  by_cases hS : y.1 ∈ S
  exacts [Or.inl hS, Or.inr (h.fst_mem_outerBoundary h' hSc hS)]

end IsBandCut

end Manifold3.Hyperbolisation

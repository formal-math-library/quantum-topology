import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Correspondence.Rim
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Parts

/-!
# What two frames on one link have in common

When the white surface of each of two frames on one link is transverse to the other frame, one
cut of the second surface by the first frame refines each face of the second and holds the edges
along which the first surface runs, and the endpoints of the two traces are the same points.

## Main results

* `Canon.Flyping.FrameCells.IsTransverse.exists_commonCut`
* `Canon.Flyping.FrameCells.IsCut.isCutRim`, `Canon.Flyping.FrameCells.IsCut.isCutRim_other`
* `Canon.Flyping.FrameCells.Trace.exists_end_eq`: the endpoints are the same points.
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C₁ C₂ : Type} {F₁ : Frame C₁} {F₂ : Frame C₂} {S₁ : FrameCells F₁ E}
  {S₂ : FrameCells F₂ E} {R : Finset (Finset E)} {M₁ : Marks F₁} {M₂ : Marks F₂}

/-- **One cut for two traces.** The second white surface can be cut by the first frame so that
each of its faces is refined and each step of the trace of the first white surface is cut. -/
theorem IsTransverse.exists_commonCut (h : S₁.IsTransverse S₂.whiteTriangles)
    (hlink : S₂.linkSet = S₁.linkSet) (Tr₂ : S₂.Trace S₁.whiteTriangles M₂) :
    ∃ R, S₁.IsCut S₂.whiteTriangles R ∧
      (∀ l, IsSurfaceRefinement (surfacePart R (S₂.white l)) (S₂.white l)) ∧
      ∀ k j, j < Tr₂.rimLength k → IsCutSegment R (Tr₂.rim k j) (Tr₂.rim k (j + 1)) := by
  classical
  obtain ⟨R, hR, hparts, hcut⟩ := exists_isSurfaceRefinement_parts h.isEmbedded h.isSurface
    (S₁.triangles.biUnion Finset.powerset ∪ boundary S₁.whiteTriangles).finite_toSet
  refine ⟨R, ⟨h, hR, fun s hs τ hτ f hf => hcut s hs f
    (mem_union_left _ (mem_biUnion.2 ⟨τ, hτ, mem_powerset.2 hf⟩))⟩,
    fun l => hparts _ (fun t ht => mem_whiteTriangles.2 ⟨l, ht⟩) (S₂.isDisc_white l).toIsSurface,
    fun k j hj => ⟨Tr₂.rim_ne hj, fun z hz => ?_, fun s hs W hW hz v hv => ?_⟩⟩
  · have hzl : z ∈ S₁.linkSet := hlink ▸ Tr₂.convexHull_subset_linkSet (Tr₂.step_mem hj)
      (by rwa [coe_pair, convexHull_pair])
    rw [← h.boundary_space] at hzl
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzl
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    exact hR.subset_space t ht (convexHull_mono (coe_subset.2 het) hze)
  · rw [← convexHull_pair, ← coe_pair] at hz ⊢
    exact hcut s hs _ (mem_union_right _ ((Tr₂.mem_boundary _).2 ⟨k, Tr₂.step_mem hj⟩)) W hW hz v hv

namespace IsCut

variable (h : S₁.IsCut S₂.whiteTriangles R)

include h in
/-- The steps of a trace of the cut surface are made of its boundary. -/
theorem isCutRim (Tr₁ : S₁.Trace S₂.whiteTriangles M₁) : IsCutRim R Tr₁ :=
  ⟨h.refinement.isEmbedded, h.refinement.isSurface, h.isTransverse.isEmbedded,
    h.isTransverse.isSurface, fun _ _ hi => h.isCutSegment Tr₁ hi,
    fun _ _ hi _ hd => h.mem_boundary_of_subedges Tr₁ hi hd⟩

include h in
/-- So are those of a trace of the other white surface. -/
theorem isCutRim_other (hlink : S₂.linkSet = S₁.linkSet)
    (Tr₂ : S₂.Trace S₁.whiteTriangles M₂)
    (hU : ∀ k j, j < Tr₂.rimLength k → IsCutSegment R (Tr₂.rim k j) (Tr₂.rim k (j + 1))) :
    IsCutRim R Tr₂ := by
  refine ⟨h.refinement.isEmbedded, h.refinement.isSurface, isEmbedded_whiteTriangles,
    isSurface_whiteTriangles, hU, fun k i hi g hg => ?_⟩
  by_contra hb
  obtain ⟨hgE, hgseg⟩ := mem_subedges.1 hg
  obtain ⟨m, hm⟩ := openFace_nonempty (s := g)
    (card_pos.1 (by rw [(mem_edges.1 hgE).1]; norm_num))
  refine h.notMem_linkSet hgE hb hm (hlink ▸ Tr₂.convexHull_subset_linkSet (Tr₂.step_mem hi) ?_)
  rw [coe_pair, convexHull_pair]
  exact convexHull_min hgseg (convex_segment _ _) (openFace_subset_convexHull _ hm)

end IsCut

/-- **The endpoints are common.** An endpoint of one trace is an endpoint of the other, as a white
face of the second frame runs off from it into one of the first. -/
theorem Trace.exists_end_eq (hT : S₁.IsTransverse S₂.whiteTriangles)
    (hlink : S₂.linkSet = S₁.linkSet) (Tr₁ : S₁.Trace S₂.whiteTriangles M₁)
    (Tr₂ : S₂.Trace S₁.whiteTriangles M₂) (p : M₁.Endpoint) :
    ∃ q : M₂.Endpoint, Tr₂.rim q.1 (Tr₂.endPlace q) = Tr₁.rim p.1 (Tr₁.endPlace p) := by
  classical
  by_contra! hq
  set x := Tr₁.rim p.1 (Tr₁.endPlace p) with hx
  have hxl : x ∈ S₁.linkSet := Tr₁.rim_mem_linkSet (Tr₁.endPlace_mem p).2.le
  obtain ⟨u, hray, -⟩ := Tr₁.end_ray p
  -- near the point a hull of cells that is met holds it
  have hnear : ∀ᶠ y in 𝓝 x, ∀ f ∈ S₂.triangles.biUnion Finset.powerset ∪
      S₁.triangles.biUnion Finset.powerset,
      y ∈ convexHull ℝ (f : Set E) → x ∈ convexHull ℝ (f : Set E) := by
    refine (Finset.eventually_all _).2 fun f _ => ?_
    by_cases hxf : x ∈ convexHull ℝ (f : Set E)
    · exact .of_forall fun _ _ => hxf
    · filter_upwards [(f.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds hxf]
        with y hy hyf using absurd hyf hy
  by_cases hlet : ∃ l : M₂.Letter, Tr₂.rim l.1 (Tr₂.letterPlace l) = x
  swap
  · obtain ⟨ε, ⟨hoff, ⟨t, ht, hyt⟩, τ, hτ, hyτ⟩, hplain⟩ := (hray.and (eventually_nhdsGT_add_smul
      (Tr₂.plain x (hlink ▸ hxl) hq (fun l hl => hlet ⟨l, hl⟩)) u)).exists
    obtain ⟨l, hl⟩ := mem_whiteTriangles.1 ht
    exact hoff (hlink ▸ hplain τ (mem_whiteTriangles.2 ⟨_, hτ⟩) hyτ
      (Set.mem_biUnion ((S₂.mem_triangles t).2 (.inl ⟨l, hl⟩)) hyt))
  obtain ⟨l, hl⟩ := hlet
  obtain ⟨u', hray', honly⟩ := Tr₂.letter_ray l
  rw [hl] at hray' honly
  have hu' : u' ≠ 0 := by
    rintro rfl
    obtain ⟨ε, h, -⟩ := hray'.exists
    exact h (by simpa using hlink ▸ hxl)
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hray'
  have hball : ∀ᶠ y in 𝓝 x, ‖y - x‖ < δ * ‖u'‖ :=
    (show Continuous fun y : E => ‖y - x‖ by fun_prop).continuousAt.eventually_lt continuousAt_const
      (by simpa using mul_pos (Set.mem_Ioi.1 hδ) (norm_pos_iff.2 hu'))
  obtain ⟨ε, ⟨hoff, ⟨t, ht, hyt⟩, τ, hτ, hyτ⟩, hnear, hball, honly⟩ := (hray.and
    (eventually_nhdsGT_add_smul (hnear.and (hball.and honly)) u)).exists
  set y := x + ε • u with hy
  obtain ⟨k, hk⟩ := mem_whiteTriangles.1 ht
  have htS : t ∈ S₂.triangles := (S₂.mem_triangles t).2 (.inl ⟨k, hk⟩)
  obtain ⟨ε', hε', hyε'⟩ := (honly τ (mem_whiteTriangles.2 ⟨_, hτ⟩) hyτ
    (Set.mem_biUnion htS hyt)).resolve_left (hlink ▸ hoff)
  obtain ⟨-, -, b, hb, hyb⟩ := hsmall (show ε' ∈ Set.Ioo 0 δ from ⟨hε', by
    rw [hyε', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε'.le] at hball
    exact lt_of_mul_lt_mul_right hball (norm_nonneg _)⟩)
  rw [← hyε'] at hyb
  -- the point lies on a common face of a white and a black cell
  obtain ⟨g, hgt, -, hyg⟩ := exists_mem_openFace hyt
  have hbS : b ∈ S₂.triangles := (S₂.mem_triangles b).2 (.inr ⟨_, hb⟩)
  have hgb : g ⊆ b := S₂.isEmbedded.subset_of_mem_openFace htS hbS hgt subset_rfl hyg hyb
  have hτS : τ ∈ S₁.triangles := (S₁.mem_triangles τ).2 (.inl ⟨_, hτ⟩)
  obtain ⟨f, hfτ, -, hyf⟩ := exists_mem_openFace hyτ
  obtain ⟨h5, htop⟩ := hT.transversal t ht τ hτS g hgt f hfτ y hyg hyf hoff
  have hg3 : g.card < 3 := by
    by_contra! hg3
    have h1 : g = t := eq_of_subset_of_card_le hgt (by rw [S₂.isEmbedded.card_eq t htS]; omega)
    have h2 : g = b := eq_of_subset_of_card_le hgb (by rw [S₂.isEmbedded.card_eq b hbS]; omega)
    exact disjoint_left.1 (S₂.disjoint_white_black k l.1) hk (h1.symm.trans h2 ▸ hb)
  have hf3 : f.card ≤ 3 := (card_le_card hfτ).trans (S₁.isEmbedded.card_eq τ hτS).le
  have hg := openFace_subset_convexHull _ hyg
  have hf := openFace_subset_convexHull _ hyf
  have hxg := hnear g (mem_union_left _ (mem_biUnion.2 ⟨t, htS, mem_powerset.2 hgt⟩)) hg
  have hxf := hnear f (mem_union_right _ (mem_biUnion.2 ⟨τ, hτS, mem_powerset.2 hfτ⟩)) hf
  exact hoff (eq_of_five (show g.card + f.card = 5 by omega) hg hf htop hg hxg hf hxf ▸ hxl)

end Canon.Flyping.FrameCells

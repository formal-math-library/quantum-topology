/-
A bubble at a link edge commutes with growing beside it.
-/
import Canon.Lemmas.SpineCalculus.Moves.AdjustedStep
import Canon.Lemmas.SpineCalculus.Moves.Flip.BubbleCommute
import Canon.Lemmas.SpineCalculus.Moves.RerouteBubble

/-!
# A bubble and growing beside it

A growing 2–3 move whose near tetrahedron is not at the face of a bubble can be made before or
after the bubble: the two linked triangulations so obtained differ by an isotopy inside the patch,
which fixes every free vertex and every point of the link.

## Main definitions

* `SpineCalculus.Flip.Patch.bubbleFlipEquiv`: the tetrahedra of the two results.

## Main results

* `SpineCalculus.LinkedTriangulation.BubbleSite.exists_flip`: the bubble after growing.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M]

namespace Flip.Patch

variable {T : GluedTetrahedra M} (X : Patch T poles) (f : T.Face) (hT : T.IsQuasiRegular)
  (h : ∀ b, bubbleBase f b ≠ X.tet nearPole) (e : Bool ≃ Bool)

/-- The tetrahedra of a flip after a bubble as those of a bubble after the flip. -/
def bubbleFlipEquiv : (X.bubbled f hT h).NewTet ≃ X.NewTet ⊕ Bool where
  toFun
    | .inl ⟨.inl t, ht⟩ => .inl (.inl ⟨t, fun ⟨p, hp⟩ => ht ⟨p, congrArg Sum.inl hp⟩⟩)
    | .inl ⟨.inr b, _⟩ => .inr (e b)
    | .inr q => .inl (.inr q)
  invFun
    | .inl (.inl t) => .inl ⟨.inl t.1, fun ⟨p, hp⟩ => t.2 ⟨p, Sum.inl_injective hp⟩⟩
    | .inl (.inr q) => .inr q
    | .inr c => .inl ⟨.inr (e.symm c), fun ⟨_, hp⟩ => Sum.inl_ne_inr hp⟩
  left_inv := by
    rintro (⟨t | b, ht⟩ | q)
    · rfl
    · exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inr (e.symm_apply_apply b)))
    · rfl
  right_inv := by
    rintro ((t | q) | c)
    · rfl
    · rfl
    · exact congrArg Sum.inr (e.apply_symm_apply c)

end Flip.Patch

namespace LinkedTriangulation.BubbleSite

variable {X : LinkedTriangulation M} (s : X.BubbleSite)

/-- The link after a bubble: the other edges of the link and the two spokes. -/
theorem carrier_result : s.result.carrier =
    ⋃₀ (X.tri.edgeSet '' (X.linkEdges \ {s.linkEdge})) ∪
      ((X.freeBubble s.face).tri.edgeSet s.touch.fstEdge ∪
        (X.freeBubble s.face).tri.edgeSet s.touch.sndEdge) := by
  refine s.touch.carrier_reroute.trans ((Set.union_assoc _ _ _).symm.trans ?_)
  rw [Set.union_comm, Set.sUnion_image]
  congr 1
  rw [show (X.freeBubble s.face).linkEdges \ {s.touch.oldEdge} =
    bubbleEdge X.quasiRegular s.face '' (X.linkEdges \ {s.linkEdge}) by
      rw [Set.image_sdiff (bubbleEdge_injective X.quasiRegular s.face), Set.image_singleton,
        s.oldEdge_touch]
      rfl, Set.biUnion_image]
  exact Set.iUnion₂_congr fun e _ => edgeSet_bubbleEdge X.quasiRegular s.face e

/-- The names on either side of the face: the same link edge and the same spokes. -/
theorem exists_names (b : Bool) : ∃ ν : Perm (Fin 4), ν 3 = bubbleApex s.face b ∧
    edgeOf X.tri (bubbleBase s.face b) (ν 1) (ν 2) = s.linkEdge ∧
    ∀ i, i ≠ 0 → i ≠ 3 → edgeOf (X.freeBubble s.face).tri (.inr b) (bubbleApex s.face b) (ν i) =
      bubbleSpoke X.quasiRegular s.face (s.name i) := by
  cases b
  · exact ⟨s.name, s.name_apex, rfl, fun _ _ _ => rfl⟩
  refine ⟨X.tri.perm s.face * s.name, ?_, edgeOf_perm s.face (s.name.injective.ne (by decide))
    (s.name_ne_apex (by decide)) (s.name_ne_apex (by decide)), fun i hi hi' => ?_⟩
  · rw [Perm.mul_apply, s.name_apex]
    exact X.tri.perm_apex _
  · have := edgeOf_perm (T := bubbleTri X.quasiRegular s.face)
      (.inr (.inr ⟨s.name 0, s.name_ne_apex (by decide)⟩)) (a := bubbleApex s.face false)
      (b := s.name i) (s.name_ne_apex hi').symm (s.name_ne_apex (by decide : (0 : Fin 4) ≠ 3)).symm
      (s.name.injective.ne hi)
    have ha : X.tri.perm s.face (bubbleApex s.face false) = bubbleApex s.face true :=
      X.tri.perm_apex _
    exact (congrArg (fun o => edgeOf (X.freeBubble s.face).tri (.inr true) o
      (X.tri.perm s.face (s.name i))) ha).symm.trans this

/-- **A bubble and a growing move beside it commute up to an isotopy that fixes the free
vertices.** -/
theorem exists_flip (S : X.FlipSite poles) (ord : ↥polesᶜ → Perm (Fin 4)) {v : M}
    (hS : IsGrowPatch X.quasiRegular v S.toPatch)
    (h : ∀ b, bubbleBase s.face b ≠ S.tet nearPole) :
    ∃ (hS' : IsGrowPatch s.result.quasiRegular v (S.toPatch.bubbled s.face X.quasiRegular h))
      (s' : (S.flip ord).BubbleSite),
      IsIsotopicFixingFree ((growSite hS').flip ord) s'.result := by
  classical
  have hS' : IsGrowPatch s.result.quasiRegular v (S.toPatch.bubbled s.face X.quasiRegular h) := by
    constructor
    · obtain ⟨a, ha⟩ := mem_vertexStar.1 hS.1
      exact mem_vertexStar.2 ⟨a, (cornerPoint_bubble_inl X.quasiRegular s.face _ a).trans ha⟩
    · intro hm
      obtain ⟨a, ha⟩ := mem_vertexStar.1 hm
      exact hS.cornerPoint_ne a ((cornerPoint_bubble_inl X.quasiRegular s.face _ a).symm.trans ha)
  obtain ⟨g, e, φ, hg⟩ := S.toPatch.exists_faceImage (f := s.face) ord h X.quasiRegular.1
    S.nonempty S.nonempty_compl
  obtain ⟨H, hH, hH0, hfix, hnew, htent⟩ := S.exists_isotopy_bubble_flip ord h hg
  set Q := S.flip ord
  -- outside the patch nothing moves
  have hout : ∀ (t : X.tri.Tet), t ∉ Set.range S.tet → ∀ r y,
      H r (tetMap X.quasiRegular t y) = tetMap X.quasiRegular t y := fun t ht r y =>
    hfix r _ fun z hz he => ht (S.mem_range_of_tetMap_eq_patchPoint hz he.symm)
  have hedge : ∀ (d : X.tri.Edge) r, ∀ m ∈ X.tri.edgeSet d, H r m = m := fun d r m hm =>
    hfix r m fun z hz he => S.notMem_edgeSet_patchPoint hz d (he ▸ hm)
  -- a new tetrahedron of the bubble
  have htent' : ∀ b x, H 1 (tetMap (X.freeBubble s.face).quasiRegular (.inr b) x) =
      tetMap (Q.freeBubble g).quasiRegular (.inr (e b)) (renamePoint (φ b) x) := by
    intro b x
    by_cases hb : bubbleBase s.face b ∈ Set.range S.tet
    · exact htent b hb x
    · obtain ⟨hy, hφ⟩ := S.side_faceImage_keep ord hg hb
      refine (hout _ hb 1 _).trans ?_
      rw [hφ, renamePoint_one]
      exact (tetMap_bubble_inr (S.isQuasiRegular_flipTri ord) hy x).symm
  -- a kept tetrahedron
  have hkept : ∀ (t : X.tri.Tet) (ht : t ∉ Set.range S.tet),
      bubbleCoord g (.inl (.inl ⟨t, ht⟩)) = bubbleCoord s.face (.inl t) := by
    intro t ht
    by_cases hb : ∃ b, bubbleBase s.face b = t
    · obtain ⟨b, rfl⟩ := hb
      exact (bubbleCoord_of_side Q.quasiRegular (S.side_faceImage_keep ord hg ht).1).trans
        (bubbleCoord_base X.quasiRegular s.face b).symm
    · push Not at hb
      rw [bubbleCoord_other _ hb, bubbleCoord_other g fun c hc => ?_]
      obtain ⟨b, rfl⟩ := e.surjective c
      refine hb b ?_
      have hk := Patch.Corresp.keep (X := S.toPatch) (ord := ord) ⟨t, ht⟩
        ((S.flipTri ord).side (g, e b)).2
      exact congrArg Prod.fst (((hg b).left_unique (show S.Corresp ord _
        ((S.flipTri ord).side (g, e b)) 1 from
          (show ((Sum.inl ⟨t, ht⟩ : S.toPatch.NewTet), ((S.flipTri ord).side (g, e b)).2) =
            (S.flipTri ord).side (g, e b) from Prod.ext hc.symm rfl) ▸ hk)).1)
  -- the names on the first side after the flip
  obtain ⟨ν, hν3, hνlink, hνspoke⟩ := s.exists_names (e.symm false)
  set b₀ := e.symm false with hb₀
  have hb₀' : e b₀ = false := e.apply_symm_apply _
  have hg₀ := hg b₀
  rw [hb₀'] at hg₀
  have hνne : ∀ i, i ≠ 3 → ν i ≠ bubbleApex s.face b₀ := fun i hi he =>
    hi (ν.injective (he.trans hν3.symm))
  have hold : Q.tri.edgeSet (edgeOf Q.tri (bubbleBase g false) (φ b₀ (ν 1)) (φ b₀ (ν 2))) =
      X.tri.edgeSet s.linkEdge := by
    rw [← hνlink]
    exact S.toPatch.edgeSet_corresp ord X.quasiRegular.1 S.nonempty S.nonempty_compl hg₀
      (ν.injective.ne (by decide)) (hνne 1 (by decide)) (hνne 2 (by decide))
  let s' : Q.BubbleSite :=
    { face := g, name := φ b₀ * ν
      name_apex := by rw [Perm.mul_apply, hν3]; exact hg₀.apex
      mem := (S.mem_linkEdges_flip_iff ord hold).2 s.mem }
  refine ⟨hS', s', H, hH, hH0, ⟨Carrying.ofImageCarrier (X := (growSite hS').flip ord)
    (Y := s'.result) (S.toPatch.bubbleFlipEquiv s.face X.quasiRegular h e)
    (fun | .inl ⟨.inr b, _⟩ => φ b | _ => 1) (fun u x => ?_) ?_⟩, fun p hp => ?_⟩
  · rcases u with ⟨t | b, hu⟩ | q
    · have ht : t ∉ Set.range S.tet := fun ⟨p, hp⟩ => hu ⟨p, congrArg Sum.inl hp⟩
      refine (hout t ht 1 ⟨_, bubbleCoord_mem s.face x.2 (.inl t)⟩).trans ?_
      exact congrArg (tetMap X.quasiRegular t) (Subtype.ext (congrFun (hkept t ht) x.1).symm)
    · exact htent' b x
    · exact hnew q x
  · have hspoke : ∀ i, i ≠ 0 → i ≠ 3 →
        H 1 '' (X.freeBubble s.face).tri.edgeSet
            (bubbleSpoke X.quasiRegular s.face (s.name i)) =
          (Q.freeBubble g).tri.edgeSet (bubbleSpoke Q.quasiRegular g (s'.name i)) := by
      intro i hi hi'
      have hφne : φ b₀ (bubbleApex s.face b₀) ≠ φ b₀ (ν i) := (φ b₀).injective.ne (hνne i hi').symm
      rw [← hνspoke i hi hi', bubbleSpoke]
      have ha : bubbleApex g false = φ b₀ (bubbleApex s.face b₀) := hg₀.apex.symm
      rw [ha, edgeSet_edgeOf (X.freeBubble s.face).quasiRegular.1 (hνne i hi').symm]
      erw [edgeSet_edgeOf (Q.freeBubble g).quasiRegular.1 hφne]
      rw [Set.image_image]
      ext m
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨renamePoint (φ b₀) x, fun c hc hc' => ?_, ?_⟩
        · refine hx _ (fun he => hc ?_) (fun he => hc' ?_) <;>
            rw [← (φ b₀).apply_symm_apply c, he]
        · exact ((hb₀' ▸ htent' b₀ x :)).symm
      · rintro ⟨y, hy, rfl⟩
        refine ⟨renamePoint (φ b₀)⁻¹ y, fun c hc hc' => ?_, ?_⟩
        · exact hy (φ b₀ c) ((φ b₀).injective.ne hc) ((φ b₀).injective.ne hc')
        · refine ((hb₀' ▸ htent' b₀ (renamePoint (φ b₀)⁻¹ y) :)).trans ?_
          rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
          rfl
    have hlink : Q.tri.edgeSet '' (Q.linkEdges \ {s'.linkEdge}) =
        X.tri.edgeSet '' (X.linkEdges \ {s.linkEdge}) := by
      rw [Set.image_sdiff (edgeSet_injective Q.quasiRegular.1),
        Set.image_sdiff (edgeSet_injective X.quasiRegular.1), Set.image_singleton,
        Set.image_singleton]
      congr 1
      · refine Set.Subset.antisymm (fun _ ⟨_, hd, hde⟩ => hde ▸ hd) ?_
        rintro _ ⟨d, hd, rfl⟩
        obtain ⟨d', hd'⟩ := S.exists_edgeSet_eq ord (S.notMem d hd)
        exact ⟨d', ⟨d, hd, hd'.symm⟩, hd'⟩
      · exact congrArg _ hold
    rw [FlipSite.carrier_flip, carrier_result, carrier_result, hlink, Set.image_union,
      Set.image_union, s.fstEdge_touch, s'.fstEdge_touch, hspoke 1 (by decide) (by decide)]
    refine congrArg₂ _ ?_ (congrArg _ (hspoke 2 (by decide) (by decide)))
    refine (Set.image_congr ?_).trans (Set.image_id _)
    rintro m ⟨_, ⟨d, -, rfl⟩, hm⟩
    exact hedge d 1 m hm
  · have hX : X.IsFree p :=
      s.isFree_result_iff.1 (((growSite hS').isFree_flip_iff ord (by decide) (by decide) p).1 hp)
    obtain ⟨⟨t, a, rfl⟩, -⟩ := hX
    obtain ⟨c, hc⟩ := exists_ne a
    refine hedge (edgeOf X.tri t a c) 1 _ ?_
    rw [cornerPoint_mem_edgeSet_iff, edgeEnds_edgeOf _ hc.symm]
    exact Sym2.mem_mk_left _ _

end LinkedTriangulation.BubbleSite

end SpineCalculus

end

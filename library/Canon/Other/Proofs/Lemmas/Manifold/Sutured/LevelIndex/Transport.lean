import Mathlib.Data.Set.Card.Arithmetic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutCount

/-!
# The index of a level under homeomorphisms and disjoint unions

A homeomorphism of the sides of two patterns that carries edge, sutures, filled sutures and level
to those of the other carries curves, faces, trivial curves and moves, so keeps the index. The
index of finitely many disjoint patterns together is the sum of theirs.

## Main definitions

* `Canon.Sutured.Pattern.IsTransport`

## Main results

* `Canon.Sutured.Pattern.IsTransport.index_eq`
* `Canon.Sutured.Pattern.index_iUnion`
-/

noncomputable section

open Set Metric Function
open scoped unitInterval

namespace Canon.Sutured.Pattern

variable {N : Type*} [TopologicalSpace N] {p q : Pattern N} {L L' : Set N} {f g : N → N}
  {c S : Set N}

/-- `f` carries the side of `p` homeomorphically, with inverse `g`, to that of `q`, and the edge,
sutures, filled sutures and level to those of `q`. -/
structure IsTransport (p q : Pattern N) (L L' : Set N) (f g : N → N) : Prop where
  edge_subset : p.edge ⊆ p.side
  edge_subset' : q.edge ⊆ q.side
  continuousOn : ContinuousOn f p.side
  continuousOn_inv : ContinuousOn g q.side
  mapsTo : MapsTo f p.side q.side
  mapsTo_inv : MapsTo g q.side p.side
  leftInvOn : LeftInvOn g f p.side
  rightInvOn : RightInvOn g f q.side
  mem_edge : ∀ x ∈ p.side, f x ∈ q.edge ↔ x ∈ p.edge
  mem_sutures : ∀ x ∈ p.edge, f x ∈ q.sutures ↔ x ∈ p.sutures
  mem_filled : ∀ x ∈ p.edge, f x ∈ q.filled ↔ x ∈ p.filled
  mem_level : ∀ x ∈ p.side, f x ∈ L' ↔ x ∈ L

namespace IsTransport

variable (h : IsTransport p q L L' f g)
include h

/-- The inverse carries the other way. -/
theorem symm : IsTransport q p L' L g f where
  edge_subset := h.edge_subset'
  edge_subset' := h.edge_subset
  continuousOn := h.continuousOn_inv
  continuousOn_inv := h.continuousOn
  mapsTo := h.mapsTo_inv
  mapsTo_inv := h.mapsTo
  leftInvOn := h.rightInvOn
  rightInvOn := h.leftInvOn
  mem_edge x hx := by rw [← h.mem_edge _ (h.mapsTo_inv hx), h.rightInvOn hx]
  mem_sutures x hx := by
    have hg : g x ∈ p.edge := by
      rw [← h.mem_edge _ (h.mapsTo_inv (h.edge_subset' hx)), h.rightInvOn (h.edge_subset' hx)]
      exact hx
    rw [← h.mem_sutures _ hg, h.rightInvOn (h.edge_subset' hx)]
  mem_filled x hx := by
    have hg : g x ∈ p.edge := by
      rw [← h.mem_edge _ (h.mapsTo_inv (h.edge_subset' hx)), h.rightInvOn (h.edge_subset' hx)]
      exact hx
    rw [← h.mem_filled _ hg, h.rightInvOn (h.edge_subset' hx)]
  mem_level x hx := by rw [← h.mem_level _ (h.mapsTo_inv hx), h.rightInvOn hx]

/-- The edge on the level goes onto the edge on the level. -/
theorem image_edge : f '' (p.edge ∩ L) = q.edge ∩ L' := by
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(h.mem_edge x (h.edge_subset hx.1)).2 hx.1,
      (h.mem_level x (h.edge_subset hx.1)).2 hx.2⟩
  · have hys := h.edge_subset' hy.1
    exact ⟨g y, ⟨(h.symm.mem_edge y hys).2 hy.1, (h.symm.mem_level y hys).2 hy.2⟩,
      h.rightInvOn hys⟩

/-- The side on the level goes onto the side on the level. -/
theorem image_side : f '' (p.side ∩ L) = q.side ∩ L' := by
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨h.mapsTo hx.1, (h.mem_level x hx.1).2 hx.2⟩
  · exact ⟨g y, ⟨h.mapsTo_inv hy.1, (h.symm.mem_level y hy.1).2 hy.2⟩, h.rightInvOn hy.1⟩

/-- Images are injective on the parts of the side. -/
theorem image_injOn : InjOn (image f) {c | c ⊆ p.side} := fun c hc d hd hcd => by
  rw [← h.leftInvOn.image_image' hc, ← h.leftInvOn.image_image' hd, hcd]

/-- Components go to components. -/
theorem image_connectedComponentIn (hS : S ⊆ p.side) {x : N} (hx : x ∈ S) :
    f '' connectedComponentIn S x = connectedComponentIn (f '' S) (f x) := by
  refine ((h.continuousOn.mono hS).image_connectedComponentIn_subset hx).antisymm ?_
  have hsub : f '' S ⊆ q.side := (h.mapsTo.mono_left hS).image_subset
  have := (h.continuousOn_inv.mono hsub).image_connectedComponentIn_subset
    (mem_image_of_mem f hx)
  rw [h.leftInvOn.image_image' hS, h.leftInvOn (hS hx)] at this
  intro y hy
  exact ⟨g y, this (mem_image_of_mem g hy),
    h.rightInvOn (hsub (connectedComponentIn_subset _ _ hy))⟩

/-- The curves go to the curves. -/
theorem curves_eq : q.curves L' = image f '' p.curves L := by
  rw [curves, curves, ← h.image_edge, image_image, image_image]
  exact image_congr fun x hx =>
    (h.image_connectedComponentIn (inter_subset_left.trans h.edge_subset) hx).symm

/-- The faces go to the faces. -/
theorem faces_eq : q.faces L' = image f '' p.faces L := by
  rw [faces, faces, ← h.image_side, image_image, image_image]
  exact image_congr fun x hx => (h.image_connectedComponentIn inter_subset_left hx).symm

/-- Trivial curves go to trivial curves. -/
theorem isTrivial_image (hc : p.IsTrivial c) : q.IsTrivial (f '' c) := by
  obtain ⟨d, hd, hm, rfl⟩ := hc
  have hside : MapsTo d (closedBall 0 1) p.side := fun w hw => h.edge_subset (hm hw).1
  refine ⟨f ∘ d, ⟨h.continuousOn.comp hd.continuousOn hside,
    h.leftInvOn.injOn.comp hd.injOn hside⟩, fun w hw => ⟨?_, ?_⟩, by rw [image_comp]⟩
  · exact (h.mem_edge _ (hside hw)).2 (hm hw).1
  · exact fun hf => (hm hw).2 ((h.mem_filled _ (hm hw).1).1 hf)

/-- A curve is trivial with its image. -/
theorem isTrivial_image_iff (hc : c ⊆ p.side) : q.IsTrivial (f '' c) ↔ p.IsTrivial c :=
  ⟨fun hq => by simpa [h.leftInvOn.image_image' hc] using h.symm.isTrivial_image hq,
    h.isTrivial_image⟩

/-- A move goes to a move with as many crossings. -/
theorem exists_isMoved_image {γ : C(Circle, N)} (hγ : p.IsMoved c γ) :
    ∃ δ, q.IsMoved (f '' c) δ ∧ δ ⁻¹' q.sutures = γ ⁻¹' p.sutures := by
  obtain ⟨H, hi, hc, h1, hH⟩ := hγ
  have hside : ∀ x : I × Circle, H x ∈ p.side := fun x => h.edge_subset (hH x.1 x.2).1
  let G : C(I × Circle, N) :=
    ⟨f ∘ H, h.continuousOn.comp_continuous H.continuous hside⟩
  refine ⟨G.comp ((ContinuousMap.const Circle (1 : I)).prodMk (ContinuousMap.id Circle)),
    ⟨G, fun a b hab => hi (h.leftInvOn.injOn (hside _) (hside _) hab), ?_, fun θ => rfl,
      fun t θ => ⟨(h.mem_edge _ (hside _)).2 (hH t θ).1, ?_, fun hf => ?_⟩⟩, ?_⟩
  · show range (f ∘ fun θ => H (0, θ)) = f '' c
    rw [range_comp, hc]
  · show f (H (t, θ)) ∈ q.filled ↔ f (H (0, θ)) ∈ q.filled
    rw [h.mem_filled _ (hH t θ).1, h.mem_filled _ (hH 0 θ).1]
    exact (hH t θ).2.1
  · show f (H (t, θ)) = f (H (0, θ))
    rw [(hH t θ).2.2 ((h.mem_filled _ (hH 0 θ).1).1 hf)]
  · ext θ
    show f (H (1, θ)) ∈ q.sutures ↔ γ θ ∈ p.sutures
    rw [h.mem_sutures _ (hH 1 θ).1, h1]

/-- The least crossings stay. -/
theorem minCrossing_eq (hc : c ⊆ p.side) : q.minCrossing (f '' c) = p.minCrossing c := by
  refine congrArg sInf (Set.ext fun n => ⟨?_, ?_⟩)
  · rintro ⟨γ, hγ, hfin, rfl⟩
    obtain ⟨δ, hδ, he⟩ := h.symm.exists_isMoved_image hγ
    rw [h.leftInvOn.image_image' hc] at hδ
    exact ⟨δ, hδ, he ▸ hfin, by rw [he]⟩
  · rintro ⟨γ, hγ, hfin, rfl⟩
    obtain ⟨δ, hδ, he⟩ := h.exists_isMoved_image hγ
    exact ⟨δ, hδ, he ▸ hfin, by rw [he]⟩

/-- A curve lies in the side. -/
theorem subset_side_of_mem_curves (hc : c ∈ p.curves L) : c ⊆ p.side :=
  fun _ hx => h.edge_subset (subset_of_mem_curves L hc hx).1

/-- The essential curves go to the essential curves. -/
theorem essential_eq : q.essential L' = image f '' p.essential L := by
  rw [essential, essential, h.curves_eq]
  ext d
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hd⟩
    exact ⟨c, ⟨hc, fun ht => hd (h.isTrivial_image ht)⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hd⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, fun ht =>
      hd ((h.isTrivial_image_iff (h.subset_side_of_mem_curves hc)).1 ht)⟩

/-- The kept faces go to the kept faces. -/
theorem kept_eq : q.kept L' = image f '' p.kept L := by
  rw [kept, kept, h.faces_eq, h.essential_eq]
  ext G
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, _, ⟨c, hc, rfl⟩, hsub⟩
    refine ⟨F, ⟨hF, c, hc, fun x hx => ?_⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsub (mem_image_of_mem f hx)
    obtain ⟨a, -, rfl⟩ := hF
    have hys : y ∈ p.side := (connectedComponentIn_subset _ _ hy).1
    rwa [← h.leftInvOn.injOn hys (h.subset_side_of_mem_curves hc.1 hx) hyx]
  · rintro ⟨F, ⟨hF, c, hc, hsub⟩, rfl⟩
    exact ⟨⟨F, hF, rfl⟩, _, ⟨c, hc, rfl⟩, image_mono hsub⟩

/-- **The index is kept.** -/
theorem index_eq : q.index L' = p.index L := by
  have hE : p.essential L ⊆ {c | c ⊆ p.side} := fun c hc => h.subset_side_of_mem_curves hc.1
  have hK : p.kept L ⊆ {c | c ⊆ p.side} := by
    rintro _ ⟨⟨a, -, rfl⟩, -⟩
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  rw [index, index, h.essential_eq, h.kept_eq, finsum_mem_image (h.image_injOn.mono hE),
    (h.image_injOn.mono hK).ncard_image]
  exact congrArg₂ _ (finsum_mem_congr rfl fun c hc => by rw [h.minCrossing_eq (hE hc)]) rfl

end IsTransport

/-- `p` is the disjoint union of the patterns `r i`, whose sides are closed. -/
structure IsSum {ι : Type*} (p : Pattern N) (r : ι → Pattern N) : Prop where
  isClosed_side : ∀ i, IsClosed (r i).side
  disjoint : Pairwise (Disjoint on fun i => (r i).side)
  side_eq : p.side = ⋃ i, (r i).side
  edge_eq : ∀ i, (r i).edge = p.edge ∩ (r i).side
  edge_subset : p.edge ⊆ p.side
  mem_sutures : ∀ i, ∀ x ∈ (r i).edge, x ∈ (r i).sutures ↔ x ∈ p.sutures
  mem_filled : ∀ i, ∀ x ∈ (r i).edge, x ∈ (r i).filled ↔ x ∈ p.filled

namespace IsSum

variable {ι : Type*} [Finite ι] {r : ι → Pattern N} (h : IsSum p r)
include h

/-- A connected part of the side lies in one of the sides. -/
theorem exists_subset (hS : IsPreconnected S) (hSp : S ⊆ p.side) (hne : S.Nonempty) :
    ∃ i, S ⊆ (r i).side := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.side_eq ▸ hSp hx)
  refine ⟨i, ?_⟩
  have hrest : IsClosed (⋃ j ∈ {j | j ≠ i}, (r j).side) :=
    (toFinite _).isClosed_biUnion fun j _ => h.isClosed_side j
  have hd : Disjoint (r i).side (⋃ j ∈ {j | j ≠ i}, (r j).side) :=
    disjoint_iUnion₂_right.2 fun j hj => h.disjoint (Ne.symm hj)
  refine fun y hy => ?_
  by_contra hyi
  have hy' : y ∈ ⋃ j ∈ {j | j ≠ i}, (r j).side := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.side_eq ▸ hSp hy)
    exact mem_biUnion (fun hji : j = i => hyi (hji ▸ hj)) hj
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hS _ _ (h.isClosed_side i) hrest
    (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h.side_eq ▸ hSp hz)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_biUnion hji hj))
    ⟨x, hx, hi⟩ ⟨y, hy, hy'⟩
  exact disjoint_left.1 hd hz1 hz2

omit [Finite ι] in
/-- Two sides with a common point are one. -/
theorem eq_of_mem {i j : ι} {x : N} (hi : x ∈ (r i).side) (hj : x ∈ (r j).side) : i = j := by
  by_contra hne
  exact disjoint_left.1 (h.disjoint hne) hi hj

/-- The component in a part of the side is that in its trace on one of the sides. -/
theorem connectedComponentIn_inter (hS : S ⊆ p.side) {i : ι} {x : N} (hx : x ∈ S)
    (hxi : x ∈ (r i).side) :
    connectedComponentIn (S ∩ (r i).side) x = connectedComponentIn S x := by
  refine (connectedComponentIn_mono x inter_subset_left).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
  obtain ⟨j, hj⟩ := h.exists_subset isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset S x).trans hS) ⟨x, mem_connectedComponentIn hx⟩
  exact h.eq_of_mem hxi (hj (mem_connectedComponentIn hx)) ▸ hj hy

/-- The curves are those of the parts. -/
theorem curves_eq : p.curves L = ⋃ i, (r i).curves L := by
  ext c
  simp only [curves, mem_iUnion, h.edge_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h.side_eq ▸ h.edge_subset hx.1)
    refine ⟨i, x, ⟨⟨hx.1, hi⟩, hx.2⟩, ?_⟩
    rw [inter_right_comm]
    exact h.connectedComponentIn_inter (inter_subset_left.trans h.edge_subset) hx hi
  · rintro ⟨i, x, ⟨⟨hxe, hxi⟩, hxL⟩, rfl⟩
    refine ⟨x, ⟨hxe, hxL⟩, ?_⟩
    rw [inter_right_comm]
    exact (h.connectedComponentIn_inter (inter_subset_left.trans h.edge_subset)
      ⟨hxe, hxL⟩ hxi).symm

/-- The faces are those of the parts. -/
theorem faces_eq : p.faces L = ⋃ i, (r i).faces L := by
  have hi : ∀ i, (r i).side ∩ L = p.side ∩ L ∩ (r i).side := fun i => by
    ext x
    exact ⟨fun hx => ⟨⟨h.side_eq ▸ mem_iUnion.2 ⟨i, hx.1⟩, hx.2⟩, hx.1⟩,
      fun hx => ⟨hx.2, hx.1.2⟩⟩
  ext c
  simp only [faces, mem_iUnion, hi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (h.side_eq ▸ hx.1)
    exact ⟨i, x, ⟨hx, hxi⟩, h.connectedComponentIn_inter inter_subset_left hx hxi⟩
  · rintro ⟨i, x, ⟨hx, hxi⟩, rfl⟩
    exact ⟨x, hx, (h.connectedComponentIn_inter inter_subset_left hx hxi).symm⟩

omit [Finite ι] in
/-- A curve of a part lies in its side and has a point. -/
theorem subset_of_mem_curves {i : ι} (hc : c ∈ (r i).curves L) :
    c ⊆ (r i).side ∧ c.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hc
  exact ⟨fun y hy => (h.edge_eq i ▸ (connectedComponentIn_subset _ _ hy).1).2,
    x, mem_connectedComponentIn hx⟩

omit [Finite ι] in
/-- A subset of the edge in one of the sides lies in the edge there. -/
theorem mem_edge {i : ι} {x : N} (hx : x ∈ p.edge) (hxi : x ∈ (r i).side) : x ∈ (r i).edge :=
  h.edge_eq i ▸ ⟨hx, hxi⟩

/-- A curve is trivial in its part exactly when it is in the union. -/
theorem isTrivial_iff {i : ι} (hc : c ⊆ (r i).side) (hne : c.Nonempty) :
    p.IsTrivial c ↔ (r i).IsTrivial c := by
  constructor
  · rintro ⟨d, hd, hm, rfl⟩
    obtain ⟨j, hj⟩ := h.exists_subset hd.isPreconnected_image
      (fun y hy => by obtain ⟨w, hw, rfl⟩ := hy; exact h.edge_subset (hm hw).1)
      (hne.mono (image_mono sphere_subset_closedBall))
    obtain ⟨y, hy⟩ := hne
    obtain rfl := h.eq_of_mem (hc hy) (hj (image_mono sphere_subset_closedBall hy))
    refine ⟨d, hd, fun w hw => ?_, rfl⟩
    have he := h.mem_edge (hm hw).1 (hj (mem_image_of_mem d hw))
    exact ⟨he, fun hf => (hm hw).2 ((h.mem_filled i _ he).1 hf)⟩
  · rintro ⟨d, hd, hm, rfl⟩
    exact ⟨d, hd, fun w hw => ⟨(h.edge_eq i ▸ (hm hw).1).1,
      fun hf => (hm hw).2 ((h.mem_filled i _ (hm hw).1).2 hf)⟩, rfl⟩

/-- The least crossings of a curve are those in its part. -/
theorem minCrossing_eq {i : ι} (hc : c ⊆ (r i).side) :
    p.minCrossing c = (r i).minCrossing c := by
  refine congrArg sInf (Set.ext fun n => exists_congr fun γ => ?_)
  constructor
  · rintro ⟨⟨H, hi, hrange, h1, hH⟩, hfin, hn⟩
    have hall : ∀ x : I × Circle, H x ∈ (r i).edge := fun x => by
      obtain ⟨j, hj⟩ := h.exists_subset (S := range H) (isPreconnected_range H.continuous)
        (range_subset_iff.2 fun x => h.edge_subset (hH x.1 x.2).1) (range_nonempty _)
      obtain rfl := h.eq_of_mem (hc (hrange ▸ mem_range_self (1 : Circle))) (hj ⟨(0, 1), rfl⟩)
      exact h.mem_edge (hH x.1 x.2).1 (hj (mem_range_self x))
    have he : γ ⁻¹' (r i).sutures = γ ⁻¹' p.sutures := by
      ext θ
      exact h.mem_sutures i _ (h1 θ ▸ hall (1, θ))
    exact ⟨⟨H, hi, hrange, h1, fun t θ => ⟨hall (t, θ),
      (h.mem_filled i _ (hall _)).trans ((hH t θ).2.1.trans (h.mem_filled i _ (hall _)).symm),
      fun hf => (hH t θ).2.2 ((h.mem_filled i _ (hall _)).1 hf)⟩⟩, he ▸ hfin, by rw [he, hn]⟩
  · rintro ⟨⟨H, hi, hrange, h1, hH⟩, hfin, hn⟩
    have he : γ ⁻¹' p.sutures = γ ⁻¹' (r i).sutures := by
      ext θ
      exact (h.mem_sutures i _ (h1 θ ▸ (hH 1 θ).1)).symm
    exact ⟨⟨H, hi, hrange, h1, fun t θ => ⟨(h.edge_eq i ▸ (hH t θ).1).1,
      (h.mem_filled i _ (hH t θ).1).symm.trans
        ((hH t θ).2.1.trans (h.mem_filled i _ (hH 0 θ).1)),
      fun hf => (hH t θ).2.2 ((h.mem_filled i _ (hH 0 θ).1).2 hf)⟩⟩, he ▸ hfin, by rw [he, hn]⟩

/-- The essential curves are those of the parts. -/
theorem essential_eq : p.essential L = ⋃ i, (r i).essential L := by
  ext c
  simp only [essential, h.curves_eq, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, hc⟩, ht⟩
    obtain ⟨hci, hne⟩ := h.subset_of_mem_curves hc
    exact ⟨i, hc, fun h' => ht ((h.isTrivial_iff hci hne).2 h')⟩
  · rintro ⟨i, hc, ht⟩
    obtain ⟨hci, hne⟩ := h.subset_of_mem_curves hc
    exact ⟨⟨i, hc⟩, fun h' => ht ((h.isTrivial_iff hci hne).1 h')⟩

/-- The kept faces are those of the parts. -/
theorem kept_eq : p.kept L = ⋃ i, (r i).kept L := by
  ext F
  simp only [kept, h.faces_eq, h.essential_eq, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, hF⟩, c, ⟨j, hc⟩, hsub⟩
    obtain ⟨hcj, y, hy⟩ := h.subset_of_mem_curves hc.1
    have hFi : F ⊆ (r i).side := by
      obtain ⟨x, -, rfl⟩ := hF
      exact (connectedComponentIn_subset _ _).trans inter_subset_left
    obtain rfl := h.eq_of_mem (hFi (hsub hy)) (hcj hy)
    exact ⟨i, hF, c, hc, hsub⟩
  · rintro ⟨i, hF, c, hc, hsub⟩
    exact ⟨⟨i, hF⟩, c, ⟨i, hc⟩, hsub⟩

end IsSum

/-- **The index of a disjoint union is the sum of the indices.** -/
theorem index_iUnion {ι : Type*} [Fintype ι] {r : ι → Pattern N} (h : IsSum p r)
    (hE : ∀ i, ((r i).essential L).Finite) (hK : ∀ i, ((r i).kept L).Finite) :
    p.index L = ∑ i, (r i).index L := by
  have hsep : ∀ {A : ι → Set (Set N)},
      (∀ i, ∀ c ∈ A i, c ⊆ (r i).side ∧ c.Nonempty) → Pairwise (Disjoint on A) :=
    fun {A} hA i j hij => disjoint_left.2 fun c hci hcj => by
      obtain ⟨x, hx⟩ := (hA i c hci).2
      exact hij (h.eq_of_mem ((hA i c hci).1 hx) ((hA j c hcj).1 hx))
  have hd : Pairwise (Disjoint on fun i => (r i).essential L) :=
    hsep fun i c hc => h.subset_of_mem_curves hc.1
  have hdk : Pairwise (Disjoint on fun i => (r i).kept L) := hsep fun i F hF => by
    obtain ⟨⟨x, hx, rfl⟩, -⟩ := hF
    exact ⟨(connectedComponentIn_subset _ _).trans inter_subset_left, x,
      mem_connectedComponentIn hx⟩
  rw [index, h.essential_eq, h.kept_eq, finsum_mem_iUnion hd hE, finsum_eq_sum_of_fintype,
    ncard_iUnion_of_finite hK hdk, finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [index]
  exact congrArg₂ _ (finsum_mem_congr rfl fun c hc => by
    rw [h.minCrossing_eq (h.subset_of_mem_curves hc.1).1]) rfl

end Canon.Sutured.Pattern

end

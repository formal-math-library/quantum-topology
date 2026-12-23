/-
A component of a product part over a disc with few marks as a group to be collapsed.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafChain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Part
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafNodes

/-!
# Leaf components are collapsible groups

With the frontier unglued a component of a product part whose base is a disc with fewer than four
marked verticals, and which reaches the frontier, is a leaf product: its sides on the frontier make
one outer chain. Its cells with this chain are a group that passes the test of a collapse, and it
is collapsed into darts outside the product part.

## Main definitions

* `PatternedComplex.CapRecord.IsLeafGroup`: a leaf component as a group.

## Main results

* `IsProductSet.exists_isLeafGroup`, `CapRecord.IsLeafGroup.isCollapsible`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

namespace IsProductSet

variable (hV : C.IsProductSet V)
include hV

/-- A vertical in the cells of some of the verticals is one of them. -/
theorem mem_of_mem_productDarts {s : Finset (Fin C.size)} (hs : s ⊆ V) {d : Fin C.size}
    (hd : d ∈ V) (hds : d ∈ C.productDarts s) : d ∈ s := by
  have key : ∀ a ∈ V, C.rot a ∉ V := fun a ha e => by
    rw [← C.next_flip a] at e
    exact hV.next_not_mem _ (hV.flip_mem a ha) e
  simp only [productDarts, mem_union, mem_image] at hds
  rcases hds with (h | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · exact h
  · exact absurd hd (key a (hs ha))
  · refine absurd (show C.rot (C.rot (C.rot a)) ∈ V from ?_) (key _ hd)
    rw [C.rot_rot_rot]
    exact hs ha

/-- The cells of a part glued to itself are glued among themselves. -/
theorem glue_mem_productDarts (hglue : ∀ d ∈ V, C.glue d ∈ V) {d : Fin C.size}
    (hd : d ∈ C.productDarts V) : C.glue d ∈ C.productDarts V := by
  simp only [productDarts, mem_union, mem_image] at hd
  rcases hd with (hd | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact mem_union_left _ (mem_union_left _ (hglue d hd))
  · rw [← C.next_flip v]
    have hw := hV.flip_mem v hv
    by_cases hk : C.kind (C.next (C.flip v)) = .glued
    · rw [← hV.next_mem_productDarts_iff,
        show C.next (C.glue (C.next (C.flip v))) = C.glue (C.flip v) from
          C.next_glue_next _ ((C.kind_next (C.flip v)).symm.trans hk)]
      exact mem_union_left _ (mem_union_left _ (hglue _ hw))
    · rw [C.glue_eq_self hk, hV.next_mem_productDarts_iff]
      exact mem_union_left _ (mem_union_left _ hw)
  · have hu : C.next (C.next v) ∈ V := hV.next_next_mem v hv
    have e : C.rot (C.rot v) = C.flip (C.next (C.next (C.next v))) := by
      have h4 : C.rot (C.flip (C.next (C.next (C.next v)))) = v := hV.rim v hv
      conv_lhs => rw [← h4, C.rot_rot_rot]
    have hlake : C.kind (C.rot (C.rot v)) = .lake := by
      rw [e]
      exact hV.kind_end _ hu
    rw [C.glue_eq_self (by simp [hlake])]
    exact mem_union_right _ (mem_image.2 ⟨v, hv, rfl⟩)

end IsProductSet

/-- The gluing off two sets agrees on a closed set of darts in which they agree, and so do the
marks. -/
theorem mark_unglue_congr {W Q : Finset (Fin C.size)} (hW : C.IsUngluable W)
    (hQ : C.IsUngluable Q) {N : Finset (Fin C.size)} (hflip : ∀ d, C.flip d ∈ N ↔ d ∈ N)
    (hglue : ∀ d ∈ N, hW.keptGlue d ∈ N) (hWQ : ∀ d ∈ N, d ∈ W ↔ d ∈ Q) {d : Fin C.size}
    (hd : d ∈ N) : (C.unglue hW).mark d = (C.unglue hQ).mark d := by
  have hagree : ∀ x ∈ N, hW.keptGlue x = hQ.keptGlue x := fun x hx => by
    simp only [IsUngluable.keptGlue_apply, hWQ x hx]
  have key : ∀ {g g' : Perm (Fin C.size)}, (∀ x, g (g x) = x) → (∀ x ∈ N, g x ∈ N) →
      (∀ x ∈ N, g x = g' x) → ∀ x, circleSetoid C.flip g d x →
        x ∈ N ∧ circleSetoid C.flip g' d x := by
    intro g g' hg hgN hgg x hx
    suffices ∀ a b, circleSetoid C.flip g a b →
        (a ∈ N ↔ b ∈ N) ∧ (a ∈ N → circleSetoid C.flip g' a b) from
      ⟨(this d x hx).1.1 hd, (this d x hx).2 hd⟩
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact ⟨(hflip a).symm, fun _ => circleSetoid_left _ _ _⟩
      · exact ⟨⟨hgN a, fun e => hg a ▸ hgN _ e⟩,
          fun ha => hgg a ha ▸ circleSetoid_right _ _ _⟩
    | refl a => exact ⟨Iff.rfl, fun _ => Setoid.refl' _ a⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb => Setoid.symm' _ (ih.2 (ih.1.2 hb))⟩
    | trans a b c _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun ha => Setoid.trans' _ (ih.2 ha) (ih'.2 (ih.1.1 ha))⟩
  have hglue' : ∀ x ∈ N, hQ.keptGlue x ∈ N := fun x hx => hagree x hx ▸ hglue x hx
  refine Bool.eq_iff_iff.2 ?_
  rw [mark_unglue, mark_unglue]
  refine or_congr_right ⟨?_, ?_⟩ <;> rintro ⟨x, y, hx, hy, hxm, hym, hk⟩
  · obtain ⟨hxN, hx'⟩ := key hW.keptGlue_keptGlue hglue hagree x hx
    obtain ⟨hyN, hy'⟩ := key hW.keptGlue_keptGlue hglue hagree y hy
    exact ⟨x, y, hx', hy', (hWQ x hxN).1 hxm, mt (hWQ y hyN).2 hym, hk⟩
  · obtain ⟨hxN, hx'⟩ := key hQ.keptGlue_keptGlue hglue' (fun z hz => (hagree z hz).symm) x hx
    obtain ⟨hyN, hy'⟩ := key hQ.keptGlue_keptGlue hglue' (fun z hz => (hagree z hz).symm) y hy
    exact ⟨x, y, hx', hy', (hWQ x hxN).2 hxm, mt (hWQ y hyN).1 hym, hk⟩

/-- Without plates the plated complex is the part of the kept darts. -/
theorem PlateData.exists_isPartMap_nil {X : PatternedComplex} (D : X.PlateData)
    {S : Finset (Fin X.size)} (hD : D.IsPlateOf S []) :
    ∃ f : Fin (X.plated D).size → Fin X.size, IsPartMap f ∧ (∀ u, f u ∈ S) ∧
      (∀ u, ∃ d : D.kept, D.dartNumber (.old d) = u) ∧
      ∀ d : D.kept, f (D.dartNumber (.old d)) = d.1 := by
  classical
  have hkept : D.kept = S := hD.kept_eq
  subst hkept
  have hnone : ∀ u, ∃ d, D.dartNumber.symm u = .old d := fun u => hD.exists_old _
  choose old hold using hnone
  have hf : ∀ d : D.kept, old (D.dartNumber (.old d)) = d := fun d => by
    have e := hold (D.dartNumber (.old d))
    rw [Equiv.symm_apply_apply] at e
    exact (PlateData.PlateDart.old.inj e).symm
  have hsurj : ∀ u, ∃ d : D.kept, D.dartNumber (.old d) = u := fun u =>
    ⟨old u, by rw [← hold, Equiv.apply_symm_apply]⟩
  have hno : ∀ d : Fin X.size, ¬ ∃ x, D.IsCorner x d := by
    rintro d ⟨⟨i, j⟩, -⟩
    exact absurd i.2 (by simp [hD.sides_eq_zero])
  refine ⟨fun u => (old u).1, ⟨fun a b e => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_,
    fun u => ?_⟩, fun u => (old u).2, hsurj, fun d => congrArg Subtype.val (hf d)⟩
  · obtain ⟨d, rfl⟩ := hsurj a
    obtain ⟨d', rfl⟩ := hsurj b
    rw [Subtype.ext ((congrArg Subtype.val (hf d)).symm.trans
      (e.trans (congrArg Subtype.val (hf d'))))]
  all_goals obtain ⟨⟨d, hd⟩, rfl⟩ := hsurj u
  · simp only [PlateData.plated_rot_apply, PlateData.plateFlip, PlateData.plateNext, hf]
    exact (next_flip (C := X) d).symm
  · simp only [PlateData.plated_flip_apply, PlateData.plateFlip, hf]
  · simp only [PlateData.plated_glue_apply, D.plateGlue_old hd (hno d), hf]
  · simp only [PlateData.plated_kind_apply, hf]
    rfl
  · simp only [PlateData.plated_mark_apply, hf]
    rfl

/-- Cells without plates that lie in another complex are a leaf product if their image is one. -/
theorem PlateData.exists_leafProduct {X U : PatternedComplex} (D : X.PlateData)
    {S : Finset (Fin X.size)} (hD : D.IsPlateOf S []) (g : Fin X.size → Fin U.size)
    (hinj : Function.Injective g) (hrot : ∀ d ∈ S, U.rot (g d) = g (X.rot d))
    (hflip : ∀ d ∈ S, U.flip (g d) = g (X.flip d))
    (hglue : ∀ d ∈ S, U.glue (g d) = g (X.glue d))
    (hkind : ∀ d ∈ S, U.kind (g d) = X.kind d) (hmark : ∀ d ∈ S, U.mark (g d) = X.mark d)
    {V P : Finset (Fin X.size)} {c : Finset (Fin U.size)}
    (hV : ∀ d ∈ S, d ∈ V ↔ g d ∈ c) (hsub : ∀ x ∈ c, ∃ d ∈ S, g d = x)
    (hcP : U.IsProductSet c) (hall : ∀ d ∈ S, g d ∈ U.productDarts c)
    {out : List (Fin X.size)} (hout : ∀ o ∈ out, o ∈ S) {closed : Bool}
    (hchain : U.IsOuterChain (out.map g) closed) (hconn : U.IsBaseConnected c)
    (hfull : U.HasFullEnds c) {marks : ℕ} (heuler : baseEuler hcP = 1)
    (hmarks : U.verticalMarks c = marks) :
    ∃ out' : List (Fin (X.plated D).size),
      List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) out out' ∧
      ∃ h : (X.plated D).IsProductSet ((D.verticals V P).map D.dartNumber.toEmbedding),
        (∀ u, u ∈ (X.plated D).productDarts
          ((D.verticals V P).map D.dartNumber.toEmbedding)) ∧
        (X.plated D).IsOuterChain out' closed ∧
        (X.plated D).IsBaseConnected ((D.verticals V P).map D.dartNumber.toEmbedding) ∧
        (X.plated D).HasFullEnds ((D.verticals V P).map D.dartNumber.toEmbedding) ∧
        baseEuler h = 1 ∧
        (X.plated D).verticalMarks ((D.verticals V P).map D.dartNumber.toEmbedding) = marks := by
  classical
  obtain ⟨f₀, h₀, hS, hsurj, hold⟩ := D.exists_isPartMap_nil hD
  have hkept : D.kept = S := hD.kept_eq
  subst hkept
  set f : Fin (X.plated D).size → Fin U.size := fun u => g (f₀ u) with hfdef
  have hf' : ∀ d : D.kept, f (D.dartNumber (.old d)) = g d.1 := fun d => by simp [hfdef, hold]
  have hpart : IsPartMap f :=
    { injective := hinj.comp h₀.injective
      rot := fun u => by rw [hfdef, hrot _ (hS u), h₀.rot]
      flip := fun u => by rw [hfdef, hflip _ (hS u), h₀.flip]
      glue := fun u => by rw [hfdef, hglue _ (hS u), h₀.glue]
      kind := fun u => by rw [hfdef, hkind _ (hS u), h₀.kind]
      mark := fun u => by rw [hfdef, hmark _ (hS u), h₀.mark] }
  have hV' : ∀ u, u ∈ (D.verticals V P).map D.dartNumber.toEmbedding ↔ f u ∈ c := fun u => by
    obtain ⟨⟨d, hd⟩, rfl⟩ := hsurj u
    rw [hf', ← hV d hd, ← D.mem_verticals_old V P ⟨d, hd⟩]
    exact mem_map' _
  have hsub' : ∀ x ∈ c, x ∈ Set.range f := fun x hx => by
    obtain ⟨d, hd, rfl⟩ := hsub x hx
    exact ⟨_, hf' ⟨d, hd⟩⟩
  refine ⟨out.attach.map fun o => D.dartNumber (.old ⟨o.1, hout o.1 o.2⟩), ?_,
    hpart.isProductSet hV' hcP, fun u => ?_, ?_, hpart.isBaseConnected hV' hsub' hconn,
    hpart.hasFullEnds hV' hfull, ?_, ?_⟩
  · refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ⟨hout _ (List.get_mem _ ⟨i, h₁⟩), ?_⟩⟩
    simp
  · rw [hpart.mem_productDarts_iff hV']
    obtain ⟨⟨d, hd⟩, rfl⟩ := hsurj u
    rw [hf']
    exact hall d hd
  · refine hpart.isOuterChain ?_
    rw [List.map_map, List.map_congr_left (g := fun o : {o // o ∈ out} => g o.1)
      fun o _ => hf' _]
    simpa [List.map_attach_eq_pmap] using hchain
  · rw [hpart.baseEuler_eq hV' hsub' _ hcP]
    exact heuler
  · rw [hpart.verticalMarks_eq hV' hsub']
    exact hmarks

/-- The four edges of a region named by one of them. -/
abbrev regionQuad (o : Fin C.size) : List (Fin C.size) :=
  [o, C.next o, C.next (C.next o), C.next (C.next (C.next o))]

/-- **A leaf component as a group**: with the frontier unglued, the cells over a component of the
base that is a disc with fewer than four marked verticals, and the chain of its sides on the
frontier. -/
structure CapRecord.IsLeafGroup (hV : C.IsProductSet V) (v : Fin C.size) (r : C.CapRecord) :
    Prop where
  /-- The node is made of the cells over the component. -/
  node : r.node = C.productDarts
    (baseComponent (C := C.unglue hV.isUngluable_frontier) V v)
  /-- The base is a disc. -/
  euler : baseEuler (IsProductSet.isProductSet_baseComponent hV.isProductSet_unglue
    hV.glue_unglue_mem v) = 1
  /-- Its marks number as on the plate. -/
  marks : (C.unglue hV.isUngluable_frontier).verticalMarks
    (baseComponent (C := C.unglue hV.isUngluable_frontier) V v) =
      (![0, 4, 6] : Fin 3 → ℕ) r.lakes
  /-- The chain is the outer chain. -/
  chain : (C.unglue hV.isUngluable_frontier).IsOuterChain r.out (decide (r.lakes = 0))
  /-- The regions of the chain are those of the frontier at the node. -/
  mem_chain : ∀ d, (∃ o ∈ r.out, d ∈ regionQuad o) ↔ d ∈ r.node ∧ d ∈ C.frontier V
  /-- The named edge of a region of the chain is the one after a vertical. -/
  out_next : ∀ o ∈ r.out, ∃ a ∈ V, o = C.next a

namespace CapRecord.IsLeafGroup

variable {hV : C.IsProductSet V} {v : Fin C.size} {r : C.CapRecord} (h : r.IsLeafGroup hV v)
include h

omit h in
/-- The component lies in the verticals. -/
theorem component_subset :
    baseComponent (C := C.unglue hV.isUngluable_frontier) V v ⊆ V :=
  fun _ hx => (IsProductSet.mem_baseComponent.1 hx).1

/-- The node lies in the product part. -/
theorem node_subset : r.node ⊆ C.productDarts V := by
  intro d hd
  rw [h.node] at hd
  exact productDarts_mono (component_subset (hV := hV) (v := v)) hd

/-- A vertical of the part in the node is in the component. -/
theorem mem_component {d : Fin C.size} (hd : d ∈ V) (hn : d ∈ r.node) :
    d ∈ baseComponent (C := C.unglue hV.isUngluable_frontier) V v :=
  hV.mem_of_mem_productDarts (component_subset (hV := hV) (v := v)) hd (h.node ▸ hn)

/-- The node holds whole tails. -/
theorem rot_mem_node (d : Fin C.size) : C.rot d ∈ r.node ↔ d ∈ r.node := by
  rw [h.node]
  exact IsProductSet.rot_mem_productDarts_iff (C := C.unglue hV.isUngluable_frontier)
    (V := baseComponent (C := C.unglue hV.isUngluable_frontier) V v) d

/-- The node holds whole edges. -/
theorem flip_mem_node (d : Fin C.size) : C.flip d ∈ r.node ↔ d ∈ r.node := by
  rw [h.node]
  exact (IsProductSet.isProductSet_baseComponent hV.isProductSet_unglue hV.glue_unglue_mem
    v).flip_mem_productDarts_iff d

/-- Off the frontier the node is glued to itself. -/
theorem keptGlue_mem_node {d : Fin C.size} (hd : d ∈ r.node) :
    hV.isUngluable_frontier.keptGlue d ∈ r.node := by
  rw [h.node] at hd ⊢
  exact (IsProductSet.isProductSet_baseComponent hV.isProductSet_unglue hV.glue_unglue_mem
    v).glue_mem_productDarts
      (fun x hx => IsProductSet.glue_mem_baseComponent hV.glue_unglue_mem hx) hd

/-- The named edge of a region of the chain is no vertical. -/
theorem not_mem_of_mem_out {o : Fin C.size} (ho : o ∈ r.out) : o ∉ V := by
  obtain ⟨a, ha, rfl⟩ := h.out_next o ho
  exact hV.next_not_mem a ha

/-- A region of the chain is glued to one outside the product part. -/
theorem glue_not_mem {o : Fin C.size} (ho : o ∈ r.out) :
    o ∈ r.node ∧ C.glue o ∉ C.productDarts V := by
  obtain ⟨hn, hW⟩ := (h.mem_chain o).1 ⟨o, ho, List.mem_cons_self⟩
  exact ⟨hn, fun e => (mem_frontier.1 hW).2 (iff_of_true (h.node_subset hn) e)⟩

/-- The chain consists of the frontier at the node with the partners. -/
theorem mem_chainDarts (d : Fin C.size) : d ∈ C.chainDarts r.out ↔
    d ∈ C.frontier V ∧ (d ∈ r.node ∨ C.glue d ∈ r.node) := by
  simp only [chainDarts, mem_union, mem_image, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro (hd | ⟨x, hx, rfl⟩)
    · exact ⟨((h.mem_chain d).1 hd).2, .inl ((h.mem_chain d).1 hd).1⟩
    · obtain ⟨hn, hW⟩ := (h.mem_chain x).1 hx
      exact ⟨hV.isUngluable_frontier.glue_mem x hW, .inr (by rwa [C.glue_glue])⟩
  · rintro ⟨hW, hn | hn⟩
    · exact .inl ((h.mem_chain d).2 ⟨hn, hW⟩)
    · exact .inr ⟨_, (h.mem_chain _).2 ⟨hn, hV.isUngluable_frontier.glue_mem d hW⟩,
        C.glue_glue d⟩

/-- The chain may be unglued. -/
theorem isUngluable_chainDarts : C.IsUngluable (C.chainDarts r.out) where
  kind d hd := hV.isUngluable_frontier.kind d ((h.mem_chainDarts d).1 hd).1
  next_mem d hd := by
    obtain ⟨hW, hn⟩ := (h.mem_chainDarts d).1 hd
    have hnext : ∀ x, C.next x ∈ r.node ↔ x ∈ r.node := fun x => by
      rw [next_apply, h.rot_mem_node, h.flip_mem_node]
    refine (h.mem_chainDarts _).2 ⟨hV.isUngluable_frontier.next_mem d hW, hn.imp (hnext d).2 ?_⟩
    intro hg
    rw [← hnext, show C.next (C.glue (C.next d)) = C.glue d from
      C.next_glue_next d (hV.isUngluable_frontier.kind d hW)]
    exact hg
  glue_mem d hd := by
    obtain ⟨hW, hn⟩ := (h.mem_chainDarts d).1 hd
    exact (h.mem_chainDarts _).2
      ⟨hV.isUngluable_frontier.glue_mem d hW, hn.symm.imp_right fun x => by rwa [C.glue_glue]⟩

/-- On the node the chain and the frontier agree. -/
theorem mem_frontier_iff {d : Fin C.size} (hd : d ∈ r.node) :
    d ∈ C.frontier V ↔ d ∈ C.chainDarts r.out :=
  ⟨fun hW => (h.mem_chainDarts d).2 ⟨hW, .inl hd⟩, fun hQ => ((h.mem_chainDarts d).1 hQ).1⟩

/-- **A leaf group is a product over a disc of the shape of its plate.** -/
theorem exists_product (hfull : C.HasFullEnds V) (hcap : ∀ d ∈ V, C.kind d ≠ .cap) :
    ∃ (hQ : C.IsUngluable (C.chainDarts r.out)) (D : (C.unglue hQ).PlateData) (out : List _),
      D.IsPlateOf r.node [] ∧
      List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) r.out out ∧
      ∃ h : ((C.unglue hQ).plated D).IsProductSet
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding),
        (∀ u, u ∈ ((C.unglue hQ).plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)) ∧
        ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) ∧
        ((C.unglue hQ).plated D).IsBaseConnected
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ∧
        ((C.unglue hQ).plated D).HasFullEnds
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ∧
        baseEuler h = 1 ∧
        ((C.unglue hQ).plated D).verticalMarks
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) =
            (![0, 4, 6] : Fin 3 → ℕ) r.lakes := by
  classical
  have hW := hV.isUngluable_frontier
  have hQ := h.isUngluable_chainDarts
  have hWQ := fun x => h.mem_frontier_iff (d := x)
  set c := baseComponent (C := C.unglue hW) V v with hc
  have hcP := IsProductSet.isProductSet_baseComponent hV.isProductSet_unglue hV.glue_unglue_mem v
  have hkg : ∀ d ∈ r.node, hQ.keptGlue d = hW.keptGlue d := fun d hd => by
    simp only [IsUngluable.keptGlue_apply, hWQ d hd]
  obtain ⟨D, hD⟩ := exists_plateData_nil (C := C.unglue hQ) (S := r.node)
    (fun d hd => (h.rot_mem_node d).2 hd) (fun d hd => (h.flip_mem_node d).2 hd)
    fun d hd => by
      change hQ.keptGlue d ∈ r.node
      rw [hkg d hd]
      exact h.keptGlue_mem_node hd
  obtain ⟨out, hout, hprod⟩ := D.exists_leafProduct hD (U := C.unglue hW) id Function.injective_id
    (fun d _ => rfl) (fun d _ => rfl) (fun d hd => (hkg d hd).symm)
    (fun d hd => by
      show C.unglueKind _ d = C.unglueKind _ d
      unfold unglueKind
      simp only [hWQ d hd]
      convert rfl)
    (fun d hd =>
      mark_unglue_congr hW hQ h.flip_mem_node (fun x hx => h.keptGlue_mem_node hx) hWQ hd)
    (fun d hd => ⟨fun e => h.mem_component e hd,
      fun e => component_subset (hV := hV) (v := v) e⟩)
    (fun x hx => ⟨x, h.node ▸ mem_union_left _ (mem_union_left _ hx), rfl⟩) hcP
    (fun d hd => h.node ▸ hd) (fun o ho => (h.glue_not_mem ho).1) (closed := decide (r.lakes = 0))
    ((List.map_id (α := Fin C.size) r.out).symm ▸ h.chain)
    (isBaseConnected_baseComponent (C := C.unglue _) _ v)
    (IsProductSet.hasFullEnds_baseComponent (hV.hasFullEnds_unglue hfull hcap) v) h.euler h.marks
  exact ⟨hQ, D, out, hD, hout, hprod⟩

/-- **A leaf group passes the test of a collapse.** -/
theorem isCollapsible (hfull : C.HasFullEnds V) (hcap : ∀ d ∈ V, C.kind d ≠ .cap) :
    C.IsCollapsible V r := by
  obtain ⟨hQ, D, out, hD, hout, hP, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.exists_product hfull hcap
  exact ⟨hQ, D, out, hD, hout, .inr ⟨hP, h₁, h₂, h₃, h₄, h₅, h₆, fun o ho =>
    h.not_mem_of_mem_out ho⟩⟩

end CapRecord.IsLeafGroup

open scoped Classical in
/-- **A component that is a disc with few marks and reaches the frontier is a leaf group.** -/
theorem IsProductSet.exists_isLeafGroup (hV : C.IsProductSet V) (hfull : C.HasFullEnds V)
    (hcap : ∀ d ∈ V, C.kind d ≠ .cap)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) {v : Fin C.size}
    (hχ : baseEuler (IsProductSet.isProductSet_baseComponent hV.isProductSet_unglue
      hV.glue_unglue_mem v) = 1)
    (hm : (C.unglue hV.isUngluable_frontier).verticalMarks
      (baseComponent (C := C.unglue hV.isUngluable_frontier) V v) < 8)
    (hreach : ∃ w ∈ baseComponent (C := C.unglue hV.isUngluable_frontier) V v, w ∈ C.frontier V) :
    ∃ r : C.CapRecord, r.IsLeafGroup hV v := by
  have hW := hV.isUngluable_frontier
  set W := C.frontier V with hWdef
  set c := baseComponent (C := C.unglue hW) V v with hc
  have hcP := IsProductSet.isProductSet_baseComponent hV.isProductSet_unglue hV.glue_unglue_mem v
  have hgl : ∀ d ∈ c, (C.unglue hW).glue d ∈ c :=
    fun d hd => IsProductSet.glue_mem_baseComponent hV.glue_unglue_mem hd
  have hmem : ∀ {d}, d ∈ c → d ∈ V := fun hd => (IsProductSet.mem_baseComponent.1 hd).1
  have hkind : ∀ d ∈ c, d ∉ W → (C.unglue hW).kind d ≠ .glued → C.kind d = .lake := by
    intro d hd hdW hk
    rw [kind_unglue_of_not_mem hW hdW] at hk
    cases hkd : C.kind d with
    | glued => exact absurd hkd hk
    | cap => exact absurd hkd (hcap d (hmem hd))
    | lake => rfl
  have hlake : ∀ d ∈ c, (C.unglue hW).kind d ≠ .glued → (C.unglue hW).kind d = .lake := by
    intro d hd hk
    by_cases hdW : d ∈ W
    · exact kind_unglue_of_mem hW hdW
    · rw [kind_unglue_of_not_mem hW hdW]
      exact hkind d hd hdW hk
  have hside : ∀ d ∈ c, (C.unglue hW).kind d ≠ .glued →
      ((fun x => x ∈ W) ((C.unglue hW).next ((C.unglue hW).next d)) ↔ (fun x => x ∈ W) d) :=
    fun d _ _ => (hW.next_mem_iff (C.next d)).trans (hW.next_mem_iff d)
  have hend : ∀ a b : Fin C.size, a ∈ c → b ∈ c → (C.unglue hW).kind a ≠ .glued →
      (C.unglue hW).kind b ≠ .glued → hW.splitEdgeSetoid a b → a ≠ b → a ∈ W →
        ((C.unglue hW).mark a = true ↔ ¬ b ∈ W) := by
    intro a b hac hbc ha hb hsplit hne haW
    refine Iff.trans (mark_unglue hW a) ⟨fun hma hbW => ?_, fun hbW =>
      .inr ⟨a, b, Setoid.refl' _ _, hsplit, haW, hbW, hkind b hbc hbW hb⟩⟩
    rcases hma with hma | ⟨x, y, -, hy, -, hyW, hyk⟩
    · have := hseam _ hma
      rw [hW.kind _ haW] at this
      cases this
    · have hfa : hW.keptGlue a = a := (hW.keptGlue_eq_self_iff _).2 (.inl haW)
      have hfb : hW.keptGlue b = b := (hW.keptGlue_eq_self_iff _).2 (.inl hbW)
      have hfy : hW.keptGlue y = y := (hW.keptGlue_eq_self_iff _).2 (.inr (by simp [hyk]))
      have hb' := (eq_or_eq_chainEnd C.flip_flip C.flip_ne hW.keptGlue_keptGlue hfa hfb
        hsplit).resolve_left fun e => hne e.symm
      rcases eq_or_eq_chainEnd C.flip_flip C.flip_ne hW.keptGlue_keptGlue hfa hfy hy with e | e
      · exact hyW (e ▸ haW)
      · exact hyW (e ▸ hb' ▸ hbW)
  have hmark : ∀ a b : c, (C.unglue hW).kind a ≠ .glued → (C.unglue hW).kind b ≠ .glued →
      circleSetoid hcP.endPerm hcP.gluePerm a b → a ≠ b → (fun x => x ∈ W) a.1 →
        ((C.unglue hW).mark a = true ↔ ¬ (fun x => x ∈ W) b.1) := by
    intro a b ha hb hab hne haW
    refine hend a.1 b.1 a.2 b.2 ha hb ?_ (fun e => hne (Subtype.ext e)) haW
    refine circleSetoid_le (r := Setoid.comap Subtype.val hW.splitEdgeSetoid)
      (fun x => ?_) (fun x => ?_) hab
    · exact circleSetoid_left C.flip hW.keptGlue x.1
    · exact (congrArg (fun z : Fin C.size => hW.splitEdgeSetoid x.1 z)
        (IsProductSet.coe_gluePerm (h := hcP) hgl x)).mpr
          (circleSetoid_right C.flip hW.keptGlue x.1)
  obtain ⟨w, hwc, hwW⟩ := hreach
  have hex : ∃ d ∈ c, (C.unglue hW).kind d ≠ .glued ∧ (fun x => x ∈ W) d :=
    ⟨w, hwc, by rw [kind_unglue_of_mem hW hwW]; decide, hwW⟩
  obtain ⟨out, lakes, hchain, hmarks, hsub, hcov⟩ := IsProductSet.exists_leafChain (h := hcP) hgl
    (isBaseConnected_baseComponent (C := C.unglue _) _ v)
    (IsProductSet.hasFullEnds_baseComponent (hV.hasFullEnds_unglue hfull hcap) v) hlake hχ hm
    hside hmark hex
  refine ⟨⟨C.productDarts c, out, lakes⟩, rfl, hχ, hmarks, hchain, fun d => ?_, fun o ho => by
    obtain ⟨a, ha, -, -, rfl⟩ := hsub o ho
    exact ⟨a, hmem ha, rfl⟩⟩
  have hnext : ∀ x, C.next x ∈ C.productDarts c ↔ x ∈ C.productDarts c :=
    hcP.next_mem_productDarts_iff
  have hsub' : ∀ o : Fin C.size, o ∈ out → ∃ a : Fin C.size, a ∈ c ∧ a ∈ W ∧ o = C.next a :=
    fun o ho => by
      obtain ⟨a, ha, -, haW, rfl⟩ := hsub o ho
      exact ⟨a, ha, haW, rfl⟩
  have hcov' : ∀ a : Fin C.size, a ∈ c → a ∈ W →
      C.next a ∈ out ∨ C.next (C.next (C.next a)) ∈ out := fun a ha haW =>
    hcov a ha (by rw [kind_unglue_of_mem hW haW]; decide) haW
  have hrim' : ∀ a : Fin C.size, a ∈ c → C.next (C.next (C.next (C.next a))) = a := fun a ha =>
    hcP.rim a ha
  have hd' : ∀ (s : Finset (Fin C.size)), d ∈ C.productDarts s →
      (d ∈ s ∨ ∃ a ∈ s, C.rot a = d) ∨ ∃ a ∈ s, C.rot (C.rot a) = d := fun s h => by
    simpa [productDarts, mem_union, mem_image, or_assoc] using h
  constructor
  · rintro ⟨o, ho, hd⟩
    obtain ⟨a, ha, haW, rfl⟩ := hsub' o ho
    have haP : a ∈ C.productDarts c := mem_union_left _ (mem_union_left _ ha)
    simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      exact ⟨by simpa only [hnext] using haP, by
        simpa only [hW.next_mem_iff, ← hWdef] using haW⟩
  · rintro ⟨hd, hdW⟩
    have hclosed : ∀ o : Fin C.size, o ∈ out → ∀ x ∈ regionQuad o, C.next x ∈ regionQuad o := by
      intro o ho x hx
      have hrim : C.next (C.next (C.next (C.next o))) = o := hchain.rim o ho
      simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [regionQuad, hrim, -next_apply]
    have key : ∀ a : Fin C.size, a ∈ c → a ∈ W →
        ∃ o : Fin C.size, o ∈ out ∧ a ∈ regionQuad o := fun a ha haW => by
      rcases hcov' a ha haW with e | e <;> refine ⟨_, e, ?_⟩ <;>
        simp [regionQuad, hrim' a ha, -next_apply]
    rcases hd' c hd with (hd | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact key d hd hdW
    · rw [← C.next_flip a] at hdW ⊢
      obtain ⟨o, ho, hx⟩ := key _ (hcP.flip_mem a ha) ((hW.next_mem_iff _).1 hdW)
      exact ⟨o, ho, hclosed o ho _ hx⟩
    · exfalso
      have hu : C.next (C.next a) ∈ c := hcP.next_next_mem a ha
      have hk := hV.kind_end _ (hmem hu)
      have e : C.flip (C.next (C.next (C.next a))) = C.rot (C.rot a) := by
        have h4 : C.rot (C.flip (C.next (C.next (C.next a)))) = a := hcP.rim a ha
        conv_rhs => rw [← h4, C.rot_rot_rot]
      rw [e, hW.kind _ hdW] at hk
      cases hk

end NormalSurfaces.Knottedness.PatternedComplex

/-
The group over a top layer.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Inward
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RecordCases

/-!
# The group over a top layer

Outside a band disc let the surface run parallel above, and let the frontier gaps on the side of
the disc not be parallel. A group that holds the cells on the upper side of the disc and is
collapsed through the quads over the frontier is then glued only to the cells above the rest of the
surface. With these it makes up the component of the cut complex, so what is glued to the bundle
from outside is in the group, and each class above the rest receives it and is outside it. The
classes inside lie above the disc only and get no marks when the chain is unglued, so the group is
that of a layer when these are leaves.

## Main definitions

* `Pattern.IsRimRecord`: groups behind the frontier quads of a band disc.

## Main results

* `IsRimRecord.isBundleClosed_above`, `IsRimRecord.seg_upperGap_notMem`,
  `IsRimRecord.exists_receiver`.
* `IsRimRecord.isLayerRecord`: the group is that of a layer.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Finset StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- A group behind the frontier quads of a band disc that holds the cells on the upper side of
the disc. -/
structure IsRimRecord (P : C.Pattern) (s : Point P.count → Bool) (A : Point P.count → Prop)
    (r : (C.cut P).CapRecord) : Prop where
  /-- The band disc. -/
  disc : P.IsBandDisc s A
  /-- The surface is two-sided. -/
  coorient : P.IsCoorientation s
  /-- The group is a cap or a product over a disc. -/
  collapsible : (C.cut P).IsCollapsible ∅ r
  /-- It holds the upper side of the disc. -/
  upper_mem : ∀ p, A p → cutEquiv P (.seg (P.upperGap s p)) ∈ r.node
  /-- Its chain are the quads over the frontier, seen from the disc. -/
  mem_out : ∀ o, o ∈ r.out ↔
    ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p)
  /-- The receivers are outside it. -/
  glue_notMem : ∀ o ∈ r.out, (C.cut P).glue o ∉ r.node

namespace IsRimRecord

variable {s : Point P.count → Bool} {A : Point P.count → Prop} {r : (C.cut P).CapRecord}
  (h : P.IsRimRecord s A r) (hlayer : ∀ q, ¬ A q → P.IsParallelGap (P.upperGap s q))
  (hrim : ∀ p, P.IsFrontier A p → ¬ P.IsParallelGap (P.upperGap s p))
include h

/-- The chain is in the group. -/
theorem out_mem {o : Fin (C.cut P).size} (ho : o ∈ r.out) : o ∈ r.node := by
  obtain ⟨p, hp, hd, rfl⟩ := (h.mem_out o).1 ho
  have h' := h.collapsible.next_mem (h.upper_mem p hp.1)
  rwa [cut_next, upperGap_of_down hd, P.cutNext_seg_eq_along rfl rfl] at h'

/-- The chain is not empty. -/
theorem out_ne_nil : r.out ≠ [] := by
  obtain ⟨f, hf⟩ := h.disc.exists_frontier
  suffices ∃ o, o ∈ r.out by
    obtain ⟨o, ho⟩ := this
    exact List.ne_nil_of_mem ho
  cases hd : s f
  · exact ⟨_, (h.mem_out _).2 ⟨f, hf, hd, rfl⟩⟩
  · refine ⟨_, (h.mem_out _).2 ⟨P.arc f, ⟨(h.disc.arc f).2 hf.1, fun e => hf.2 ?_⟩, ?_, rfl⟩⟩
    · exact (h.disc.arc _).1 (by rwa [P.arc_gluePoint])
    · rw [h.coorient.arc, hd]
      rfl

/-- The region glued to one of the chain is the region of its receiver. -/
theorem glue_mem_regionQuad {o d : Fin (C.cut P).size} (ho : o ∈ r.out) (hdo : d ∈ regionQuad o) :
    (C.cut P).glue d ∈ regionQuad ((C.cut P).glue o) := by
  have hk : (C.cut P).kind o = .glued := by
    obtain ⟨p, hp, -, rfl⟩ := (h.mem_out o).1 ho
    rw [cut_kind]
    exact hp.kind_eq
  exact (perm_regionQuad_glue hk (h.collapsible.nodup_chain.2 o ho)).mem_iff.1
    (List.mem_map_of_mem hdo)

/-- A dart before one of the group is in it. -/
theorem mem_of_next_mem {d : Fin (C.cut P).size} (hd : (C.cut P).next d ∈ r.node) :
    d ∈ r.node := by
  have h' := h.collapsible.closed.2 _
    (h.collapsible.closed.1 _ (h.collapsible.closed.1 _ hd))
  rwa [next_apply, rot_rot_rot, flip_flip] at h'

include hrim in
/-- The quads over the frontier are not parallel. -/
theorem out_notMem_productDarts {o : Fin (C.cut P).size} (ho : o ∈ r.out) :
    o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  obtain ⟨p, hp, hd, rfl⟩ := (h.mem_out o).1 ho
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply, mem_parallelGaps]
  show ¬ P.IsParallelGap (P.arc p).place
  rw [← upperGap_of_up (s := s) (by rw [h.coorient.arc, hd]; rfl)]
  exact hrim _ ⟨(h.disc.arc p).2 hp.1, fun e => hp.2
    ((h.disc.arc _).1 (by rwa [P.arc_gluePoint]))⟩

/-- A receiver is on the side of a sheet outside the disc, at the gap above it. -/
theorem glue_out {o : Fin (C.cut P).size} (ho : o ∈ r.out) :
    ∃ q, ¬ A q ∧ (C.cut P).glue o = cutEquiv P (.along q) ∧
      (P.arc q).place = P.upperGap s (P.arc q) := by
  obtain ⟨p, hp, hd, rfl⟩ := (h.mem_out o).1 ho
  refine ⟨P.gluePoint (P.arc p), fun e => hp.2 ((h.disc.arc _).1 (by rwa [P.arc_gluePoint])), ?_,
    (upperGap_of_up ?_).symm⟩
  · rw [cut_glue, cutGlue, if_pos hp.kind_eq]
  · rw [h.coorient.arc, h.coorient.glue _ (by rw [P.kind_arc]; exact hp.kind_eq),
      h.coorient.arc, hd]
    rfl

include hlayer hrim in
open scoped Classical in
/-- The gaps above the rest of the surface are closed in the bundle. -/
theorem isBundleClosed_above :
    P.IsBundleClosed (univ.filter fun x => ∃ q, ¬ A q ∧ P.upperGap s q = x) := by
  refine ⟨fun x hx => ?_, fun x hx y hxy => ?_⟩ <;> obtain ⟨q, hq, rfl⟩ := (mem_filter.1 hx).2
  · exact hlayer q hq
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    obtain ⟨-, hy, rfl | rfl | ⟨hk, rfl⟩⟩ := hxy
    · exact ⟨P.flipPoint q, fun e => hq ((h.disc.flip q).1 e), upperGap_flipPoint h.coorient q⟩
    · exact ⟨P.arc q, fun e => hq ((h.disc.arc q).1 e),
        upperGap_arc h.coorient (hlayer q hq).isStrip⟩
    · rw [kind_upperGap] at hk
      rw [← upperGap_gluePoint h.coorient hk] at hy ⊢
      exact ⟨_, fun e => hrim _ ⟨e, by rwa [P.gluePoint_gluePoint]⟩ hy, rfl⟩

include hlayer hrim in
open scoped Classical in
/-- The group and the cells above the rest of the surface make a part of the cut closed under
rotation, flip and gluing. -/
theorem rot_flip_glue_mem
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    let U := fun d => d ∈ r.node ∨ d ∈ (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun x => ∃ q, ¬ A q ∧ P.upperGap s q = x))
    ∀ d, U d → U ((C.cut P).rot d) ∧ U ((C.cut P).flip d) ∧ U ((C.cut P).glue d) := by
  intro U
  set S := univ.filter fun x => ∃ q, ¬ A q ∧ P.upperGap s q = x
  have hS : P.IsBundleClosed S := h.isBundleClosed_above hlayer hrim
  have hX := hS.isProductSet hedge
  have hc := h.collapsible
  have hnext : ∀ d, U d → U ((C.cut P).next d) := fun d hd =>
    hd.imp hc.next_mem (hX.next_mem_productDarts_iff d).2
  have hseg : ∀ y, y ∈ S → U ((C.cut P).glue (cutEquiv P (.seg y))) := fun y hy => by
    obtain ⟨-, q, hq, rfl⟩ := mem_filter.1 hy
    rw [cut_glue, cutGlue]
    split_ifs with hk
    · rw [kind_upperGap] at hk
      show U (cutEquiv P (.seg (P.glueGap (P.upperGap s q))))
      rw [← upperGap_gluePoint h.coorient hk]
      by_cases hg : A (P.gluePoint q)
      · exact .inl (h.upper_mem _ hg)
      · refine .inr ((hS.mem_productDarts_iff _).2 ?_)
        rw [Equiv.symm_apply_apply]
        exact mem_filter.2 ⟨mem_univ _, _, hg, rfl⟩
    · refine .inr ((hS.mem_productDarts_iff _).2 ?_)
      rwa [Equiv.symm_apply_apply]
  rintro d (hd | hd)
  · refine ⟨.inl (hc.closed.1 d hd), .inl (hc.closed.2 d hd), ?_⟩
    rcases hc.glue_mem_or (fun o ho => h.out_mem ho) hd with hg | ⟨o, ho, hdo⟩
    · exact .inl hg
    obtain ⟨q, hq, hgo, hup⟩ := h.glue_out ho
    have hgo' : (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals S) := by
      rw [hgo, hS.mem_productDarts_iff, Equiv.symm_apply_apply]
      exact mem_filter.2
        ⟨mem_univ _, P.arc q, fun e => hq ((h.disc.arc q).1 e), hup.symm⟩
    refine .inr ?_
    have hgd := h.glue_mem_regionQuad ho hdo
    generalize (C.cut P).glue d = e at hgd
    simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hgd
    rcases hgd with rfl | rfl | rfl | rfl
    exacts [hgo', (hX.next_mem_productDarts_iff _).2 hgo',
      (hX.next_mem_productDarts_iff _).2 ((hX.next_mem_productDarts_iff _).2 hgo'),
      (hX.next_mem_productDarts_iff _).2 ((hX.next_mem_productDarts_iff _).2
        ((hX.next_mem_productDarts_iff _).2 hgo'))]
  · refine ⟨.inr (rot_mem_productDarts hd), .inr ((hX.flip_mem_productDarts_iff d).2 hd), ?_⟩
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have hgap := (hS.mem_productDarts_iff _).1 hd
    rw [Equiv.symm_apply_apply] at hgap
    rcases u with y | p | p
    · exact hseg y hgap
    · by_cases hk : (C.cut P).kind (cutEquiv P (.along p)) = .glued
      · have he : (C.cut P).next (cutEquiv P (.along p)) = cutEquiv P (.seg (P.arc p).place) :=
          cut_next P _
        have hs' := hnext _ (hseg (P.arc p).place hgap)
        rwa [← he, show (C.cut P).next ((C.cut P).glue ((C.cut P).next (cutEquiv P (.along p)))) =
          (C.cut P).glue (cutEquiv P (.along p)) from (C.cut P).next_glue_next _ hk] at hs'
      · rw [(C.cut P).glue_eq_self hk]
        exact .inr hd
    · rw [(C.cut P).glue_eq_self (by simp [cut_kind, cutKind])]
      exact .inr hd

include hrim in
/-- Glued within the bundle the group stays its own. -/
theorem glue_mem (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps))
    {d : Fin (C.cut P).size} (hd : d ∈ r.node)
    (hp : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (C.cut P).glue d ∈ r.node := by
  refine (h.collapsible.glue_mem_or (fun o ho => h.out_mem ho) hd).resolve_right ?_
  rintro ⟨o, ho, hdo⟩
  refine h.out_notMem_productDarts hrim ho ?_
  simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hdo
  rcases hdo with rfl | rfl | rfl | rfl <;> simpa only [hV.next_mem_productDarts_iff] using hp

include hrim in
/-- **The cells of the bundle in the group get no marks when the chain is unglued.** -/
theorem mark_unglue_eq_false (hG : C.IsGoodStage)
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hW : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)) {d : Fin (C.cut P).size}
    (hd : d ∈ r.node) (hp : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hg : (C.cut P).glue d ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    ((C.cut P).unglue hW).mark d = false := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  have hk : (C.cut P).kind d = .glued := by
    by_contra hk
    rw [(C.cut P).glue_eq_self hk] at hg
    exact hg hp
  refine Bool.eq_false_iff.2 fun hm => ?_
  rw [mark_unglue, hW.isUnglueMarked_iff (hG.steady.cut P)] at hm
  rcases hm with hm | ⟨hm, -⟩ | ⟨-, hm⟩
  · rw [(marksOnSeams_cut hG.marksOnSeams P d hm).1] at hk
    cases hk
  swap
  · rw [hk] at hm
    cases hm
  simp only [chainDarts, mem_union, List.mem_toFinset, List.mem_flatMap, mem_image] at hm
  rcases hm with ⟨o, ho, hdo⟩ | ⟨z, ⟨o, ho, hzo⟩, rfl⟩
  · refine h.out_notMem_productDarts hrim ho ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdo
    rcases hdo with rfl | rfl | rfl | rfl <;> simpa only [hV.next_mem_productDarts_iff] using hp
  have hgz := h.glue_mem_regionQuad ho hzo
  refine h.glue_notMem o ho ?_
  generalize (C.cut P).glue z = e at hgz hd
  simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hgz
  rcases hgz with rfl | rfl | rfl | rfl
  exacts [hd, h.mem_of_next_mem hd, h.mem_of_next_mem (h.mem_of_next_mem hd),
    h.mem_of_next_mem (h.mem_of_next_mem (h.mem_of_next_mem hd))]

include hlayer in
/-- **A class above the rest of the surface receives the group.** -/
theorem exists_receiver (hP : P.IsConnected) {q : Point P.count} (hq : ¬ A q) :
    ∃ o ∈ r.out, ∃ g, (C.cut P).glue o = cutEquiv P (.along g) ∧
      P.bundleSetoid (P.upperGap s q) (P.arc g).place := by
  by_contra hno
  let T := fun u => ¬ A u ∧ P.bundleSetoid (P.upperGap s q) (P.upperGap s u)
  have step : ∀ u v, (v = P.arc u ∨ v = P.flipPoint u ∨ v = P.gluePoint u) → T u → T v := by
    rintro u v huv ⟨hu, hb⟩
    have hpar := hlayer u hu
    rcases huv with rfl | rfl | rfl
    · have hu' : ¬ A (P.arc u) := fun e => hu ((h.disc.arc u).1 e)
      refine ⟨hu', P.bundleSetoid.trans' hb (.rel _ _ ⟨hpar, hlayer _ hu', ?_⟩)⟩
      exact .inr (.inl (upperGap_arc h.coorient hpar.isStrip))
    · have hu' : ¬ A (P.flipPoint u) := fun e => hu ((h.disc.flip u).1 e)
      refine ⟨hu', P.bundleSetoid.trans' hb (.rel _ _ ⟨hpar, hlayer _ hu', ?_⟩)⟩
      exact .inl (upperGap_flipPoint h.coorient u)
    · by_cases hk : C.kind u.1 = .glued
      swap
      · rw [P.gluePoint_eq_self hk]
        exact ⟨hu, hb⟩
      by_cases hg : A (P.gluePoint u)
      · have hf : P.IsFrontier A (P.gluePoint u) := ⟨hg, by rwa [P.gluePoint_gluePoint]⟩
        refine absurd ?_ hno
        cases hd : s (P.gluePoint u)
        · obtain ⟨g, hgo⟩ : ∃ g, g = P.gluePoint (P.arc (P.gluePoint u)) := ⟨_, rfl⟩
          have hgu : P.arc g = u := by
            rw [hgo, P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint]
          refine ⟨_, (h.mem_out _).2 ⟨_, hf, hd, rfl⟩, g, ?_, ?_⟩
          · rw [cut_glue, cutGlue, if_pos hf.kind_eq, hgo]
          · rw [hgu, ← upperGap_of_up (s := s) (p := u)]
            · exact hb
            · rw [h.coorient.glue u hk] at hd
              simpa using hd
        · have hf' : P.IsFrontier A (P.arc (P.gluePoint u)) :=
            ⟨(h.disc.arc _).2 hg, fun e => hu ((h.disc.arc u).1
              (by rwa [← P.arc_gluePoint, P.gluePoint_gluePoint] at e))⟩
          refine ⟨_, (h.mem_out _).2 ⟨_, hf', by rw [h.coorient.arc, hd]; rfl, rfl⟩, u, ?_, ?_⟩
          · rw [cut_glue, cutGlue, if_pos hf'.kind_eq, P.arc_arc, P.gluePoint_gluePoint]
          · have hu' : ¬ A (P.arc u) := fun e => hu ((h.disc.arc u).1 e)
            rw [← upperGap_of_up (s := s) (p := P.arc u)]
            · exact P.bundleSetoid.trans' hb (.rel _ _ ⟨hpar, hlayer _ hu',
                .inr (.inl (upperGap_arc h.coorient hpar.isStrip))⟩)
            · rw [h.coorient.glue u hk] at hd
              rw [h.coorient.arc]
              simpa using hd
      · refine ⟨hg, P.bundleSetoid.trans' hb (.rel _ _ ⟨hpar, hlayer _ hg, ?_⟩)⟩
        exact .inr (.inr ⟨by rwa [kind_upperGap], upperGap_gluePoint h.coorient hk⟩)
  obtain ⟨f, hf⟩ := h.disc.exists_frontier
  suffices key : ∀ u v, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) u v → (T u ↔ T v) from
    ((key q f (hP q f)).1 ⟨hq, P.bundleSetoid.refl' _⟩).1 hf.1
  intro u v huv
  induction huv with
  | rel u v huv =>
    refine ⟨step u v huv, step v u ?_⟩
    rcases huv with rfl | rfl | rfl
    exacts [.inl (P.arc_arc u).symm, .inr (.inl (P.flipPoint_flipPoint u).symm),
      .inr (.inr (P.gluePoint_gluePoint u).symm)]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hlayer hrim in
/-- **The classes above the rest of the surface are outside the group.** -/
theorem seg_upperGap_notMem
    (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hP : P.IsConnected) {q : Point P.count} (hq : ¬ A q) :
    cutEquiv P (.seg (P.upperGap s q)) ∉ r.node := fun hmem => by
  have hB := isBundleClosed_parallelGaps (P := P)
  have hc := h.collapsible
  have hfwd : ∀ y z, P.IsBundleStep y z →
      cutEquiv P (.seg y) ∈ r.node → cutEquiv P (.seg z) ∈ r.node := by
    rintro y z ⟨hy, -, rfl | rfl | ⟨hk, rfl⟩⟩ hm
    · rw [← cut_flip_seg]
      exact hc.closed.2 _ hm
    · rw [← hB.next_next_seg (mem_parallelGaps.2 hy)]
      exact hc.next_mem (hc.next_mem hm)
    · have hg := h.glue_mem hrim (hB.isProductSet hedge) hm (by
        rwa [hB.mem_productDarts_iff, Equiv.symm_apply_apply, mem_parallelGaps])
      rwa [cut_glue, cutGlue, if_pos hk] at hg
  have key : ∀ y z, P.bundleSetoid y z →
      (cutEquiv P (.seg y) ∈ r.node ↔ cutEquiv P (.seg z) ∈ r.node) := by
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      refine ⟨hfwd y z hyz, hfwd z y ?_⟩
      obtain ⟨hy, hz, rfl | rfl | ⟨hk, rfl⟩⟩ := hyz
      · exact ⟨hz, hy, .inl (P.flipGap_flipGap y).symm⟩
      · exact ⟨hz, hy, .inr (.inl hy.isStrip.stripMate.2.symm)⟩
      · exact ⟨hz, hy, .inr (.inr ⟨by rw [fst_glueGap, C.kind_glue, hk],
          (P.glueGap_glueGap y).symm⟩)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨o, ho, g, hgo, hg⟩ := h.exists_receiver hlayer hP hq
  have hnext : (C.cut P).next ((C.cut P).glue o) = cutEquiv P (.seg (P.arc g).place) := by
    rw [hgo, cut_next]
    rfl
  exact h.glue_notMem o ho (h.mem_of_next_mem (hnext.symm ▸ (key _ _ hg).1 hmem))

include hlayer hrim

open scoped Classical in
/-- **The group is that of a layer**, when the classes that lie above the disc only are leaves.
With the chain unglued they get no marks: the quads are not parallel and their partners are
outside the group. -/
theorem isLayerRecord (hG : C.IsGoodStage) (hN : P.IsNormal) (hP : P.IsConnected)
    (hn : ¬ C.IsNull (P.signedCount s))
    (hleaf : ∀ (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)) y,
      P.IsParallelGap y → (∀ q, P.upperGap s q = y → A q) →
        P.baseEuler (univ.filter fun z => P.bundleSetoid y z) = 1 ∧
          ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
            (P.bundleVerticals (univ.filter fun z => P.bundleSetoid y z)) < 8) :
    P.IsLayerRecord r := by
  have hB := isBundleClosed_parallelGaps (P := P)
  have hc := h.collapsible
  obtain ⟨f, hf⟩ := h.disc.exists_frontier
  have hpos : 0 < P.count (P.upperGap s f).1 := by
    cases hd : s f
    · rw [upperGap_of_down hd]
      exact f.2.pos
    · rw [upperGap_of_up hd]
      exact f.2.pos
  refine ⟨hc.closed.1, hc.closed.2, h.out_ne_nil,
    fun o ho => ⟨h.out_mem ho, h.glue_notMem o ho⟩, ⟨_, hpos, h.upper_mem f hf.1⟩,
    fun o ho => h.out_notMem_productDarts hrim ho, fun o ho => ?_, fun d hd hg => ?_,
    fun hV y hy hm => hleaf hV y hy fun q hq => by_contra fun hA =>
      h.seg_upperGap_notMem hlayer hrim hN.edge_once hP hA (hq ▸ hm),
    fun hW d hd hp hg => h.mark_unglue_eq_false hrim hG hN.edge_once hW hd hp hg, hc⟩
  · obtain ⟨q, hq, hgo, hup⟩ := h.glue_out ho
    refine ⟨⟨q, hgo⟩, ?_⟩
    rw [hgo, hB.mem_productDarts_iff, Equiv.symm_apply_apply, mem_parallelGaps]
    exact Eq.mpr (congrArg P.IsParallelGap hup) (hlayer _ fun e => hq ((h.disc.arc q).1 e))
  set S := univ.filter fun x => ∃ q, ¬ A q ∧ P.upperGap s q = x
  let U := fun d => d ∈ r.node ∨ d ∈ (C.cut P).productDarts (P.bundleVerticals S)
  have hU := h.rot_flip_glue_mem hlayer hrim hN.edge_once
  have hall : U d := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have hy := (hB.mem_productDarts_iff _).1 hd
    rw [Equiv.symm_apply_apply, mem_parallelGaps] at hy
    obtain ⟨p, -, hp, -⟩ := hy.isStrip
    have hseg : U (cutEquiv P (.seg (dartGap u))) :=
      h.coorient.seg_mem_of_closed hP hn hU hpos (hp ▸ p.2.pos) (.inl (h.upper_mem f hf.1))
    have halong : ∀ p : Point P.count, U (cutEquiv P (.seg (P.arc p).place)) →
        U (cutEquiv P (.along p)) := fun p hU' => by
      have he : (C.cut P).next (cutEquiv P (.along p)) = cutEquiv P (.seg (P.arc p).place) :=
        cut_next P _
      have h' := (hU _ (hU _ (hU _ (he.symm ▸ hU')).1).1).2.1
      rwa [next_apply, rot_rot_rot, flip_flip] at h'
    rcases u with x | p | p
    · exact hseg
    · exact halong p hseg
    · have h' := (hU _ (halong p hseg)).2.1
      rwa [cut_flip] at h'
  refine (hU d hall).2.2.resolve_right fun hS => hg ?_
  exact productDarts_bundleVerticals_subset
    (h.isBundleClosed_above hlayer hrim).parallel hS

end IsRimRecord

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

/-
A purge of a cut from groups to be collapsed outside the bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundlePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CornerValue
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.BundleLeaves
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.CollapsePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.NodeTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeRest
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateBlocks
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateBoundary

/-!
# Purges exist

Given groups to be collapsed into darts outside them, each either outside the parallelity bundle or,
from outside it, along arcs into it, the list of these and of all leaves of the bundle outside
them that receive none is a collapse list, and the classes left that receive no group pass the test
of the purge. So the purge along this list exists when the classes that receive groups pass it.

## Main definitions

* `PatternedComplex.Pattern.IsLeafList`: such a list.
* `PatternedComplex.Pattern.HasUsefulReceivers`: the test of the classes that receive groups.

## Main results

* `Pattern.exists_isLeafList`, `Pattern.IsLeafList.hasBundlePlates`,
  `Pattern.IsLeafList.exists_isPurgedBy`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

/-- The cells over parallel gaps are cells of the bundle. -/
theorem productDarts_bundleVerticals_subset {s : Finset (Place P.count)}
    (hs : ∀ x ∈ s, P.IsParallelGap x) : (C.cut P).productDarts (P.bundleVerticals s) ⊆
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
  productDarts_mono (map_subset_map.2 fun x hx => mem_parallelGaps.2 (hs x hx))

open scoped Classical in
/-- The collapsed groups: given ones and all leaves of the bundle outside them. -/
structure IsLeafList (hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps))
    (es rs : List (C.cut P).CapRecord) : Prop where
  /-- The given groups are collapsed. -/
  subset : es ⊆ rs
  /-- The others are leaves of the bundle. -/
  mem : ∀ r ∈ rs, r ∈ es ∨ ∃ x, P.IsParallelGap x ∧ r.IsLeafGroup hV (cutEquiv P (.seg x)) ∧
    r.node = (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))
  /-- The list is a collapse list. -/
  collapse : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs
  /-- The receivers are outside all groups. -/
  glue_out : ∀ r ∈ rs, ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs
  /-- The receivers of a group are outside the bundle, or it is a given group with its chain
  outside the bundle and they are edges along arcs in it. -/
  receivers : ∀ r ∈ rs,
    (∀ o ∈ r.out, (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
    (r ∈ es ∧ (∀ o ∈ r.out, o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∧
      ∀ o ∈ r.out, (∃ p, (C.cut P).glue o = cutEquiv P (.along p)) ∧
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
  /-- The classes left that receive no group are no spheres and no discs with few marks. -/
  rest : ∀ x, P.IsParallelGap x → cutEquiv P (.seg x) ∈ (C.cut P).keptDarts rs →
    (∀ r ∈ rs, ∀ o ∈ r.out, (C.cut P).glue o ∉ (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) →
    P.baseEuler (univ.filter fun y => P.bundleSetoid x y) ≤ 0 ∨
      (P.baseEuler (univ.filter fun y => P.bundleSetoid x y) = 1 ∧
        8 ≤ ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)))

open scoped Classical in
/-- The classes that receive groups of `es` pass the test with the plates of `rs` glued into
them. -/
def HasUsefulReceivers (P : C.Pattern) (es rs : List (C.cut P).CapRecord) : Prop :=
  ∀ (D : (C.cut P).PlateData),
    D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs) →
    ∀ (W : Finset (Fin ((C.cut P).plated D).size)) (hW : ((C.cut P).plated D).IsUngluable W),
    (∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts
            ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
              (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ↔
          ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
            ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
              (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding))) →
    ∀ x, P.IsParallelGap x → ∀ hxk : cutEquiv P (.seg x) ∈ D.kept,
    (∃ r ∈ es, ∃ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) →
    ∃ hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
        (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩))), IsUsefulBase _ _ hK

/-- Groups received outside the bundle need no test. -/
theorem hasUsefulReceivers_of_outside {es rs : List (C.cut P).CapRecord}
    (h : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    P.HasUsefulReceivers es rs := by
  classical
  exact fun _ _ _ _ _ x hx _ ⟨r, hr, o, ho, hm⟩ =>
    absurd (productDarts_bundleVerticals_subset (fun y hy => isParallelGap_of_bundleSetoid hx
      (mem_filter.1 hy).2) hm) (h r hr o ho)

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- **A group holds a whole class of the bundle or none of it**, when its chain or the receivers of
the chain lie outside the bundle. -/
theorem _root_.NormalSurfaces.Knottedness.PatternedComplex.IsCollapsible.seg_mem_node_iff
    {V' : Finset (Fin (C.cut P).size)} {r : (C.cut P).CapRecord}
    (hc : (C.cut P).IsCollapsible V' r) (hout : ∀ o ∈ r.out, o ∈ r.node)
    (hor : (∀ o ∈ r.out,
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    {y z : Place P.count} (h : P.bundleSetoid y z) :
    cutEquiv P (.seg y) ∈ r.node ↔ cutEquiv P (.seg z) ∈ r.node := by
  set V := P.bundleVerticals P.parallelGaps with hVdef
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  have hvert : ∀ {y}, P.IsParallelGap y → cutEquiv P (.seg y) ∈ V := fun {y} hy =>
    mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩
  have hnextV : ∀ u, (C.cut P).next u ∈ (C.cut P).productDarts V ↔
      u ∈ (C.cut P).productDarts V := hV.next_mem_productDarts_iff
  have hglue : ∀ {d}, d ∈ r.node → d ∈ (C.cut P).productDarts V →
      (C.cut P).glue d ∈ (C.cut P).productDarts V → (C.cut P).glue d ∈ r.node := by
    intro d hd hdV hg
    rcases hor with hso | hsV
    · exact hc.glue_mem_of_mem_set hnextV (fun o ho => ⟨hout o ho, hso o ho⟩) hd hg
    · refine (hc.glue_mem_or hout hd).resolve_right ?_
      rintro ⟨o, ho, hdo⟩
      refine hsV o ho ?_
      simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hdo
      rcases hdo with rfl | rfl | rfl | rfl <;> simpa only [hnextV] using hdV
  induction h with
  | rel y z h =>
    obtain ⟨hy, hz, h⟩ := h
    rcases h with rfl | rfl | ⟨hk, rfl⟩
    · rw [← cut_flip_seg]
      exact ⟨hc.closed.2 _, fun h =>
        (C.cut P).flip_flip (cutEquiv P (.seg y)) ▸ hc.closed.2 _ h⟩
    · have e := (isBundleClosed_parallelGaps (P := P)).next_next_seg (mem_parallelGaps.2 hy)
      rw [← e]
      refine ⟨fun h => hc.next_mem (hc.next_mem h), fun h => ?_⟩
      exact hV.rim _ (hvert hy) ▸ hc.next_mem (hc.next_mem h)
    · have e : (C.cut P).glue (cutEquiv P (.seg y)) = cutEquiv P (.seg (P.glueGap y)) := by
        rw [cut_glue, cutGlue, if_pos hk]
        rfl
      have hP : ∀ {u}, u ∈ V → u ∈ (C.cut P).productDarts V := fun hu =>
        mem_productDarts_iff.2 (.inl hu)
      refine ⟨fun h => e ▸ hglue h (hP (hvert hy)) (e ▸ hP (hvert hz)), fun h => ?_⟩
      rw [← e] at h
      exact (C.cut P).glue_glue (cutEquiv P (.seg y)) ▸ hglue h (e.symm ▸ hP (hvert hz))
        (((C.cut P).glue_glue _).symm ▸ hP (hvert hy))
  | refl y => rfl
  | symm y z _ ih => exact ih.symm
  | trans y z w _ _ ih ih' => exact ih.trans ih'

open scoped Classical in
/-- Classes of one component of Euler number one with few marks have disjoint leaf groups, one on
each. -/
theorem exists_leafGroups
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    (el : Finset (Place P.count))
    (hel : ∀ x ∈ el, P.IsParallelGap x ∧
      (∃ y, P.bundleSetoid x y ∧
        cutEquiv P (.seg y) ∈ (C.cut P).frontier (P.bundleVerticals P.parallelGaps)) ∧
      P.baseEuler (univ.filter fun y => P.bundleSetoid x y) = 1 ∧
      ((C.cut P).unglue
        (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier).verticalMarks
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)) < 8) :
    ∃ ls : List (C.cut P).CapRecord,
      (∀ r ∈ ls, ∃ x ∈ el,
        r.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge) (cutEquiv P (.seg x)) ∧
        r.node = (C.cut P).productDarts
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) ∧
      ls.Pairwise (fun r r' => Disjoint r.node r'.node) ∧
      ∀ x ∈ el, ∃ r ∈ ls, r.node = (C.cut P).productDarts
        (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)) := by
  classical
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  let cls : Place P.count → Finset (Place P.count) := fun x =>
    univ.filter fun y => P.bundleSetoid x y
  have hcls : ∀ {x}, P.IsParallelGap x → P.IsBundleClosed (cls x) := fun {x} hx =>
    isBundleClosed_of_mem_bundleClasses (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  have hleaf : ∀ c : {c // c ∈ el.image cls}, ∃ r : (C.cut P).CapRecord, ∃ x ∈ el, cls x = c.1 ∧
      r.IsLeafGroup hV (cutEquiv P (.seg x)) ∧
        r.node = (C.cut P).productDarts (P.bundleVerticals c.1) := by
    rintro ⟨c, hc⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    obtain ⟨hxp, hreach, hχ, hm⟩ := hel x hx
    obtain ⟨r, hr, hnode⟩ := exists_isLeafGroup_seg hedge hcap hseam hxp hχ hm hreach
    exact ⟨r, x, hx, rfl, hr, hnode⟩
  choose f rep hrep hreps hfr hfn using hleaf
  have hclassOf : ∀ c : {c // c ∈ el.image cls}, ∀ y, y ∈ c.1 → cls y = c.1 := fun c y hy => by
    rw [← hreps c] at hy ⊢
    ext z
    have hy := (mem_filter.1 hy).2
    simp only [cls, mem_filter, mem_univ, true_and]
    exact ⟨fun h => Setoid.trans' _ hy h, fun h => Setoid.trans' _ (Setoid.symm' _ hy) h⟩
  refine ⟨(el.image cls).attach.toList.map f, fun r hr => ?_, ?_, fun x hx =>
    ⟨f ⟨cls x, mem_image_of_mem _ hx⟩, List.mem_map_of_mem (mem_toList.2 (mem_attach _ _)),
      hfn _⟩⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨rep c, hrep c, hfr c, by rw [hfn c, ← hreps c]⟩
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).pairwise_of_forall_ne fun c _ c' _ hne => ?_
    rw [Finset.disjoint_left]
    intro d hd hd'
    have hp : ∀ c : {c // c ∈ el.image cls}, P.IsBundleClosed c.1 := fun c =>
      hreps c ▸ hcls (hel _ (hrep c)).1
    rw [hfn c, (hp c).mem_productDarts_iff] at hd
    rw [hfn c', (hp c').mem_productDarts_iff] at hd'
    exact hne (Subtype.ext ((hclassOf c _ hd).symm.trans (hclassOf c' _ hd')))

open scoped Classical in
/-- A class of the bundle that reaches the frontier has Euler number at most one. -/
theorem baseEuler_le_one_of_reaches {x : Place P.count} (hx : P.IsParallelGap x)
    (hreach : ∃ y, P.bundleSetoid x y ∧
      cutEquiv P (.seg y) ∈ (C.cut P).frontier (P.bundleVerticals P.parallelGaps)) :
    P.baseEuler (univ.filter fun y => P.bundleSetoid x y) ≤ 1 := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨y, hy, hyW⟩ := hreach
  have e := baseComponent_unglue_frontier hedge hx
  rw [← baseEuler_unglue_frontier hedge hx]
  refine IsProductSet.baseEuler_le_one
    (fun d hd => IsProductSet.glue_mem_baseComponent hV.glue_unglue_mem hd)
    (isBaseConnected_baseComponent _ _)
    ⟨cutEquiv P (.seg y), ?_, ?_⟩
  · exact e.symm ▸ mem_bundleVerticals.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩
  · rw [kind_unglue_of_mem hV.isUngluable_frontier hyW]
    decide

open scoped Classical in
omit hedge in
/-- A group that holds whole classes only and misses a class misses its darts. -/
theorem disjoint_node_classDarts {s : Finset (Fin (C.cut P).size)}
    (hrot : ∀ d, (C.cut P).rot d ∈ s ↔ d ∈ s)
    (hsat : ∀ y z, P.bundleSetoid y z → (cutEquiv P (.seg y) ∈ s ↔ cutEquiv P (.seg z) ∈ s))
    {x : Place P.count} (hx : cutEquiv P (.seg x) ∉ s) :
    Disjoint s ((C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) := by
  rw [Finset.disjoint_right]
  intro d hd hds
  rcases mem_productDarts_iff.1 hd with h | h | h <;>
    obtain ⟨y, hy, e⟩ := mem_bundleVerticals.1 h <;>
    refine hx ((hsat _ y (mem_filter.1 hy).2).2 ?_) <;> rw [e]
  exacts [hds, (hrot _).2 hds, (hrot _).2 ((hrot _).2 hds)]

open scoped Classical in
/-- **Given groups extend to a list with all leaves that receive none**, when each class of the
bundle reaches the frontier or passes the test. -/
theorem exists_isLeafList
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    (hclass : ∀ x, P.IsParallelGap x →
      (∃ y, P.bundleSetoid x y ∧
        cutEquiv P (.seg y) ∈ (C.cut P).frontier (P.bundleVerticals P.parallelGaps)) ∨
      P.baseEuler (univ.filter fun y => P.bundleSetoid x y) ≤ 0 ∨
        (P.baseEuler (univ.filter fun y => P.bundleSetoid x y) = 1 ∧
          8 ≤ ((C.cut P).unglue
            (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier).verticalMarks
              (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))))
    {es : List (C.cut P).CapRecord}
    (hes : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) es)
    (hesout : ∀ r ∈ es, (∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts es) ∧
      ((∀ o ∈ r.out,
          (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
        ((∀ o ∈ r.out, o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∧
          ∀ o ∈ r.out, (∃ p, (C.cut P).glue o = cutEquiv P (.along p)) ∧
            (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)))) :
    ∃ rs, IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs := by
  classical
  set V := P.bundleVerticals P.parallelGaps
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  let cls : Place P.count → Finset (Place P.count) := fun x =>
    univ.filter fun y => P.bundleSetoid x y
  have hcls : ∀ {x}, P.IsParallelGap x → P.IsBundleClosed (cls x) := fun {x} hx =>
    isBundleClosed_of_mem_bundleClasses (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  have hrot : ∀ {r : (C.cut P).CapRecord}, r ∈ es → ∀ d,
      ((C.cut P).rot d ∈ r.node ↔ d ∈ r.node) := fun {r} hr d =>
    ⟨fun h => (C.cut P).rot_rot_rot d ▸
      (hes.collapsible r hr).closed.1 _ ((hes.collapsible r hr).closed.1 _ h),
      (hes.collapsible r hr).closed.1 d⟩
  -- a given group holds a whole class or none of it
  have hsat : ∀ s ∈ es, ∀ y z, P.bundleSetoid y z →
      (cutEquiv P (.seg y) ∈ s.node ↔ cutEquiv P (.seg z) ∈ s.node) := fun s hs y z h =>
    (hes.collapsible s hs).seg_mem_node_iff hedge
      (fun o ho => (hes.out_mem s hs o ho).1) ((hesout s hs).2.imp_right And.left) h
  let el : Finset (Place P.count) := univ.filter fun x => P.IsParallelGap x ∧
    P.baseEuler (cls x) = 1 ∧ ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
      (P.bundleVerticals (cls x)) < 8 ∧ (∀ s ∈ es, cutEquiv P (.seg x) ∉ s.node) ∧
    ∀ s ∈ es, ∀ o ∈ s.out, (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals (cls x))
  obtain ⟨ls, hls, hpw, hall⟩ := exists_leafGroups hedge hcap hseam el fun x hx => by
    obtain ⟨hxp, hχ, hm, -, -⟩ := (mem_filter.1 hx).2
    refine ⟨hxp, (hclass x hxp).resolve_right ?_, hχ, hm⟩
    rintro (h | ⟨-, h⟩)
    · have : P.baseEuler (cls x) ≤ 0 := h
      omega
    · exact absurd hm (not_lt.2 h)
  set rs := es ++ ls
  have hmem : ∀ {r}, r ∈ rs ↔ r ∈ es ∨ r ∈ ls := fun {r} => List.mem_append
  -- a dart of a leaf lies in no given group
  have hdisj : ∀ r ∈ ls, ∀ s ∈ es, Disjoint s.node r.node := fun r hr s hs => by
    obtain ⟨x, hx, -, e⟩ := hls r hr
    exact e ▸ disjoint_node_classDarts (hrot hs) (hsat s hs)
      ((mem_filter.1 hx).2.2.2.2.1 s hs)
  have hout := hes.glue_mem_keptDarts_append (ls := ls) (U := (C.cut P).productDarts V)
    (fun r hr => (hesout r hr).1) fun r hr => by
      obtain ⟨x, hx, hfr, hn⟩ := hls r hr
      refine ⟨fun u => ?_, hfr.node_subset, fun o ho => hfr.glue_not_mem ho, hdisj r hr,
        fun s hs o ho => hn ▸ (mem_filter.1 hx).2.2.2.2.2 s hs o ho⟩
      rw [hn]
      exact ((hcls (mem_filter.1 hx).2.1).isProductSet hedge).next_mem_productDarts_iff u
  refine ⟨rs, fun r hr => hmem.2 (.inl hr), fun r hr => ?_,
    ⟨?_, fun r hr o ho => ⟨(hout r hr o ho).1, (hout r hr o ho).2.1⟩, fun r hr => ?_,
      fun r hr => ?_⟩, fun r hr o ho => (hout r hr o ho).2.2, fun r hr => ?_,
    fun x hx hxk hxrec => ?_⟩
  · rcases hmem.1 hr with h | hl
    · exact .inl h
    · obtain ⟨x, hx, hfr, hn⟩ := hls r hl
      exact .inr ⟨x, (mem_filter.1 hx).2.1, hfr, hn⟩
  · exact List.pairwise_append.2 ⟨hes.disjoint, hpw, fun s hs r hr => hdisj r hr s hs⟩
  · refine CapRecord.isInto_of_forall (fun e => ?_) fun o ho => (hout r hr o ho).2.2
    rcases hmem.1 hr with h | hl
    · simpa [CapRecord.isInto, CapRecord.receiver, e] using hes.receiver r h
    · obtain ⟨x, -, hfr, -⟩ := hls r hl
      exact hfr.chain.ne_nil e
  · rcases hmem.1 hr with h | hl
    · exact hes.collapsible r h
    · obtain ⟨x, -, hfr, -⟩ := hls r hl
      exact hfr.isCollapsible isBundleClosed_parallelGaps.hasFullEnds hcap
  · rcases hmem.1 hr with h | hl
    · exact (hesout r h).2.imp_right fun h' => ⟨h, h'.1, h'.2⟩
    · obtain ⟨x, -, hfr, -⟩ := hls r hl
      exact .inl fun o ho => (hfr.glue_not_mem ho).2
  · simp only [keptDarts, mem_filter, mem_univ, true_and] at hxk
    have hnoel : x ∉ el := fun h => by
      obtain ⟨r, hr, hn⟩ := hall x h
      refine hxk r (hmem.2 (.inr hr)) ?_
      rw [hn]
      exact mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2
        ⟨x, mem_filter.2 ⟨mem_univ _, Setoid.refl' _ x⟩, rfl⟩))
    rcases hclass x hx with hreach | h
    · have hle : P.baseEuler (cls x) ≤ 1 := baseEuler_le_one_of_reaches hedge hx hreach
      by_cases h0 : P.baseEuler (cls x) ≤ 0
      · exact .inl h0
      have h1 : P.baseEuler (cls x) = 1 := by omega
      refine .inr ⟨h1, not_lt.1 fun hm => hnoel ?_⟩
      exact mem_filter.2 ⟨mem_univ _, hx, h1, hm, fun s hs =>
        hxk s (hmem.2 (.inl hs)), fun s hs => hxrec s (hmem.2 (.inl hs))⟩
    · exact h

open scoped Classical in
omit hedge in
/-- **The plates of such a list are glued outside the bundle or along arcs into it.** -/
theorem IsLeafList.hasBundlePlates
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (h : IsLeafList hV es rs) {D : (C.cut P).PlateData}
    {K : Finset (Fin (C.cut P).size)} (hD : D.IsPlateOf K ((C.cut P).receivedPlates rs)) :
    P.HasBundlePlates D := by
  intro i e he heV k e' hik hk
  obtain ⟨p, hp, hep, hep'⟩ := hD.exists_of_sameCycle hik he hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hep
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hep'
  rcases h.receivers r hr with hout | ⟨-, hdis, hin⟩
  · exact absurd heV (hout o ho)
  refine ⟨(hin o' ho').1, (hin o' ho').2, ?_⟩
  rw [(C.cut P).glue_glue]
  exact hdis o' ho'

open scoped Classical in
/-- In the purge along such a list each class of the bundle passes the test, when those that
receive groups do. -/
theorem IsLeafList.isUsefulBase {es rs : List (C.cut P).CapRecord}
    (h : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (htest : P.HasUsefulReceivers es rs) {D : (C.cut P).PlateData}
    (hD : D.IsPlateOf ((C.cut P).keptDarts rs) ((C.cut P).receivedPlates rs))
    {W : Finset (Fin ((C.cut P).plated D).size)} (hW : ((C.cut P).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts
            ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
              (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ↔
          ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
            ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
              (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)))
    {x : Place P.count} (hx : P.IsParallelGap x) (hxk : cutEquiv P (.seg x) ∈ D.kept) :
    ∃ hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
        (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
      (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩))),
      IsUsefulBase _ _ hK := by
  have hR := h.hasBundlePlates hD
  by_cases hinto : ∃ r ∈ rs, ∃ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))
  · obtain ⟨r, hr, o, ho, hm⟩ := hinto
    have hsub := productDarts_bundleVerticals_subset (P := P)
      (s := univ.filter fun y => P.bundleSetoid x y) (isBundleClosed_of_mem_bundleClasses
        (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)).parallel
    rcases h.receivers r hr with hout | ⟨hres, -⟩
    · exact absurd (hsub hm) (hout o ho)
    · exact htest D hD W hW hWspec x hx hxk ⟨r, hres, o, ho, hm⟩
  · simp only [not_exists, not_and] at hinto
    have hno : ∀ i, ¬ P.IsPlateInto D x i := not_isPlateInto_of_forall fun i e he hxe => by
      obtain ⟨r, hr, o, ho, rfl⟩ := hD.exists_of_side he
      refine hinto r hr o ho (((isBundleClosed_of_mem_bundleClasses (mem_image.2
        ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)).mem_productDarts_iff _).2
          (mem_filter.2 ⟨mem_univ _, hxe⟩))
    obtain ⟨hK, hfull⟩ := exists_isProductSet_restComponent hedge hR hW hWspec hx hxk
    refine ⟨hK, isBaseConnected_baseComponent _ _, hfull, ?_⟩
    rw [baseEuler_restComponent hedge hR hW hWspec hx hxk hno hK]
    exact (h.rest x hx (hD.kept_eq ▸ hxk) hinto).imp_right fun hr =>
      ⟨hr.1, hr.2.trans_eq (verticalMarks_restComponent hedge hR hW hWspec hx hxk hno).symm⟩

open scoped Classical in
/-- **The purge along such a list exists**, when each class that receives a group passes the test
with the plates glued into it. -/
theorem IsLeafList.exists_isPurgedBy {es rs : List (C.cut P).CapRecord}
    (h : IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    (hcorner : (C.cut P).IsVertexCapped)
    (htest : P.HasUsefulReceivers es rs) :
    ∃ C', (C.cut P).IsPurgedBy (P.bundleVerticals P.parallelGaps) rs C' := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨D, hD⟩ := h.collapse.exists_plateData h.glue_out hseam
  have hR := h.hasBundlePlates hD
  obtain ⟨W, hW, L, hL, hWspec, hLspec⟩ := D.exists_frontierRest hV
  have hE : ((((C.cut P).plated D).unglue hW).restrict L hL).IsTruncatable
      (openBridge ((((C.cut P).plated D).unglue hW).restrict L hL)) :=
    isTruncatable_openBridge fun (i : Fin L.length) => by
      let U := ((C.cut P).plated D).unglue hW
      change U.kind (L.get i) ≠ .glued ∨ U.kind (L.get ((U.restrict L hL).rot i)) ≠ .glued ∨
        U.kind (L.get ((U.restrict L hL).rot ((U.restrict L hL).rot i))) ≠ .glued
      rw [(get_restrict_rot hL _).trans (congrArg U.rot (get_restrict_rot hL i)),
        get_restrict_rot hL i]
      exact (PlateData.isVertexCapped_plated (D := D) hcorner).unglue hW _
  refine ⟨_, hV, h.collapse, D, W, hW, L, hL, hE, hD, hWspec, hLspec, ?_, rfl⟩
  have hold : ∀ {y}, P.IsParallelGap y → ∀ hy : cutEquiv P (.seg y) ∈ D.kept,
      D.dartNumber (.old ⟨_, hy⟩) ∈
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) := fun {y} hy hyk =>
    mem_map_of_mem _ ((D.mem_verticals_old _ _ ⟨_, hyk⟩).2
      (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩))
  have hside : ∀ {x}, P.IsParallelGap x → ∀ {i j}, P.IsPlateInto D x i → (j = 1 ∨ j = 3) →
      D.dartNumber (.side (i, j)) ∈
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) :=
    fun {x} hx {i j} hi hj =>
    mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hj, hi.exists_mem hx⟩)
  intro u hu
  obtain ⟨v, hv, rfl⟩ := mem_map.1 hu
  simp only [PlateData.verticals, mem_filter, mem_univ, true_and] at hv
  rcases v with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hv
    have hx := mem_parallelGaps.1 hx
    refine ⟨?_, h.isUsefulBase hedge htest hD hW hWspec hx hd⟩
    by_cases hc : ∃ z, D.IsCorner z (cutEquiv P (.seg x))
    · obtain ⟨⟨i, j⟩, hc⟩ := hc
      obtain ⟨-, hj, hi, e⟩ := glue_unglue_seg_of_isCorner hedge hR hW hWspec hx hd hc
      rw [Equiv.coe_toEmbedding, e]
      exact hside hx hi hj
    · obtain ⟨hk, e⟩ := glue_unglue_seg hedge hW hWspec hx hd hc
      rw [Equiv.coe_toEmbedding, e]
      exact hold (isBundleClosed_parallelGaps.parallel _
        ((isBundleClosed_parallelGaps.mem_glueIn_iff x).1 (mem_parallelGaps.2 hx))) hk
  · obtain ⟨hj, k, hik, e, he, heV⟩ := hv
    obtain ⟨⟨p, rfl⟩, -⟩ := hR.receiver he heV
    have hx : P.IsParallelGap (P.arc p).place := mem_parallelGaps.1 (by
      have := (isBundleClosed_parallelGaps.mem_productDarts_iff _).1 heV
      rwa [Equiv.symm_apply_apply] at this)
    have hi : P.IsPlateInto D (P.arc p).place i := ⟨k, hik, _, he, by
      rw [Equiv.symm_apply_apply]
      exact (P.plateSetoid D).refl' _⟩
    have hxk : cutEquiv P (.seg (P.arc p).place) ∈ D.kept := by
      have := D.next_mem (D.side_mem k _ he)
      rw [cut_next] at this
      exact this
    refine ⟨?_, ?_⟩
    · rcases glue_unglue_side hedge hR hW hWspec hx hi hj with ⟨-, e⟩ | ⟨y, hxy, hy, -, e⟩ <;>
        rw [Equiv.coe_toEmbedding, e]
      · exact hu
      · exact hold (isParallelGap_of_plateSetoid hx hxy) hy
    · have hmem := ((exists_restComponent hedge hR hW hWspec hx hxk).2
        (D.dartNumber (.side (i, j)))).2 (.inr ⟨i, j, hi, hj, rfl⟩)
      have heq : baseComponent (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.side (i, j))) = baseComponent (C := ((C.cut P).plated D).unglue hW)
            ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
            (D.dartNumber (.old ⟨_, hxk⟩)) := by
        refine filter_congr fun w _ => ?_
        have h₁ := (mem_filter.1 hmem).2
        exact ⟨fun h₂ => .trans _ _ _ h₁ h₂, fun h₂ => .trans _ _ _ (.symm _ _ h₁) h₂⟩
      exact heq ▸ h.isUsefulBase hedge htest hD hW hWspec hx hxk
  · exact hv.elim

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex

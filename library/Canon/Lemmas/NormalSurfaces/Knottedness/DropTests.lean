/-
The test of the components of the bundle that a purge leaves out.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.DropGroups

/-!
# The test of the dropped components on codes

When each plate is glued outside the bundle or into components of it, those joined by plates are,
with the plates, a product part of the plated and unglued complex. The verticals of a plate there
are glued to ports. With a port such a part is a group on codes (`DropGroups`). Without a port it
is never collapsed, nothing changes at it and its census entry has its numbers. So the test on
codes passes exactly when every component that is left may be dropped.

## Main results

* `Pattern.IsCompressedBy.isUsefulBase_iff_of_no_port`: without a port the census entry decides.
* `Pattern.IsCompressedBy.areBundleRestsDroppable_iff`: the test is that of all components.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

/-- A vertical of a component of the base has that component. -/
theorem baseComponent_eq_of_mem {C : PatternedComplex} {V : Finset (Fin C.size)} {d e : Fin C.size}
    (h : e ∈ C.baseComponent V d) : C.baseComponent V e = C.baseComponent V d := by
  classical
  have hd := (Finset.mem_filter.1 h).2
  exact Finset.filter_congr fun u _ =>
    ⟨fun hu => .trans _ _ _ hd hu, fun hu => .trans _ _ _ (.symm _ _ hd) hu⟩

namespace Pattern.IsCompressedBy

open Finset StateCircles
open CompressedPattern (bundleCode plateVertical PurgeRecord)

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- The kept darts at the verticals over a component without ports. -/
theorem seg_mem_keptDarts_of_no_port {rs : List PurgeRecord}
    (hnode : ∀ s ∈ rs, ∀ a ∈ s.node, m.inCore a = true) {x : Place P.count}
    (hx : P.IsParallelGap x) (hno : ∀ y, P.bundleSetoid x y → gapPair y ∉ m.portGaps) :
    cutEquiv P (.seg x) ∈ (C.cut P).keptDarts (P.capRecords m rs) := by
  classical
  simp only [keptDarts, capRecords, mem_filter, mem_univ, true_and, List.forall_mem_map]
  intro s hs
  rw [recordNode]
  split_ifs with hb
  · rw [(isBundleClosed_groupGaps _).mem_productDarts_iff, Equiv.symm_apply_apply]
    intro hg
    obtain ⟨y, hyx, -, j, -, hj⟩ := (mem_filter.1 hg).2
    exact hno y (P.bundleSetoid.symm' hyx) (List.mem_of_getElem? hj)
  · rw [List.mem_toFinset, mem_dartsOf]
    intro hm
    have := hnode s hs _ hm
    rw [h.inCore_cutCode_iff hedge, Equiv.symm_apply_apply] at this
    exact this hx

variable {D : (C.cut P).PlateData}
variable (hrec : P.HasBundlePlates D)
  {W : Finset (Fin ((C.cut P).plated D).size)} (hW : ((C.cut P).plated D).IsUngluable W)
  (hWspec : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
    ¬ (d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)))
include hrec hWspec

variable {rs : List PurgeRecord}
  (hrows : m.topRows rs =
    List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
include hrows

omit hrows in
open scoped Classical in
/-- **The test of a component without ports reads its census entry alone.** -/
theorem isUsefulBase_iff_of_no_port {x : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept)
    (hno : ∀ y, P.bundleSetoid x y → gapPair y ∉ m.portGaps) :
    (∃ hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
          (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.old ⟨_, hxk⟩))), IsUsefulBase _ _ hK) ↔
      (P.baseEuler (univ.filter fun y => P.bundleSetoid x y) ≤ 0 ∨
        P.baseEuler (univ.filter fun y => P.bundleSetoid x y) = 1 ∧
        8 ≤ {y ∈ univ.filter fun y => P.bundleSetoid x y |
          C.kind y.1 = .lake ∧ C.mark y.1 = true}.card) := by
  obtain ⟨hkept, hmem'⟩ := exists_restComponent hedge hrec hW hWspec hx hxk
  have hnone : ∀ i, ¬ P.IsPlateInto D x i := not_isPlateInto_of_forall fun i e he hxe =>
    hno _ hxe (List.mem_of_getElem? (h.portGaps_portAt_receiver hedge hrec he (by
      rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
      exact isParallelGap_of_bundleSetoid hx hxe)))
  simp only [plateSetoid_iff_of_not_isPlateInto hnone] at hkept hmem'
  have hmem := fun u => (hmem' u).trans (or_iff_left fun ⟨i, _, hi, _⟩ => hnone i hi)
  obtain ⟨hK, hfull⟩ := exists_isProductSet_restComponent hedge hrec hW hWspec hx hxk
  rw [← baseEuler_restComponent hedge hrec hW hWspec hx hxk hnone hK]
  refine (Iff.intro (fun ⟨_, hu⟩ => hu.disc) fun hd => ?_ :
    (∃ hK, IsUsefulBase _ _ hK) ↔ (PatternedComplex.baseEuler hK ≤ 0 ∨
      PatternedComplex.baseEuler hK = 1 ∧ 8 ≤ _)).trans ?_
  · exact ⟨hK, isBaseConnected_baseComponent _ _, hfull, hd⟩
  refine or_congr_right (and_congr_right fun _ => iff_of_eq (congrArg (8 ≤ ·) ?_))
  have hold : ∀ y, P.bundleSetoid x y → ∀ hy : cutEquiv P (.seg y) ∈ D.kept,
      ((((C.cut P).plated D).unglue hW).kind (D.dartNumber (.old ⟨_, hy⟩)) = .lake ∧
        (((C.cut P).plated D).unglue hW).mark (D.dartNumber (.old ⟨_, hy⟩)) = true) ↔
      C.kind y.1 = .lake ∧ C.mark y.1 = true := fun y hxy hy => by
    have hclosed : P.IsBundleClosed (univ.filter fun z => P.bundleSetoid x z) :=
      isBundleClosed_of_mem_bundleClasses (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
    have hys : y ∈ univ.filter fun z => P.bundleSetoid x z := mem_filter.2 ⟨mem_univ _, hxy⟩
    obtain ⟨hk, hm⟩ := h.kind_mark_unglue_seg hedge hrec hW hWspec (hclosed.parallel y hys) hy
      fun w hw => hno w (mem_filter.1 ((iff_of_eq ((circleSetoid_le (r := Setoid.ker fun u =>
        u ∈ univ.filter fun z => P.bundleSetoid x z)
        (fun u => propext (hclosed.mem_flipGap_iff u))
        (fun u => propext (hclosed.mem_glueIn_iff u))) hw)).1 hys)).2
    rw [hk, hm]
  rw [verticalMarks]
  symm
  refine card_bij
    (fun y hy => D.dartNumber (.old ⟨_, hkept y (mem_filter.1 (mem_filter.1 hy).1).2⟩))
    (fun y hy => ?_) (fun y _ z _ e => ?_) fun u hu => ?_
  · have hxy := (mem_filter.1 (mem_filter.1 hy).1).2
    exact mem_filter.2 ⟨(hmem _).2 ⟨y, hxy, hkept y hxy, rfl⟩,
      (hold y hxy _).2 (mem_filter.1 hy).2⟩
  · simpa using D.dartNumber.injective e
  · obtain ⟨y, hxy, hy, rfl⟩ := (hmem u).1 (mem_filter.1 hu).1
    exact ⟨y, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hxy⟩, (hold y hxy hy).1 (mem_filter.1 hu).2⟩,
      rfl⟩

open scoped Classical in
/-- **The tests on codes pass each component that is left.** -/
theorem isUsefulBase_seg_of_tests
    (hM : (m.topMaps rs).IsMapsOf (((C.cut P).plated D).unglue hW)
      (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)))
    (hD : D.kept = (C.cut P).keptDarts (P.capRecords m rs))
    (hnode : ∀ s ∈ rs, ∀ a ∈ s.node, m.inCore a = true)
    (hports : ∀ j < m.portGaps.length, m.isKeptPort rs j = false ∨
      m.isDroppableGroup (m.topMaps rs) (m.topRows rs) (m.joinedGroup (m.topRows rs) j) = true)
    (hentries : ∀ e ∈ m.portEntries,
      (¬ e.2.1 = 0 ∨ e.2.2.2 ≤ 0) ∨ e.2.2.2 = 1 ∧ 8 ≤ e.2.2.1)
    {x : Place P.count} (hx : P.IsParallelGap x) (hc : cutEquiv P (.seg x) ∈ D.kept) :
    ∃ hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
        (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hc⟩))), IsUsefulBase _ _ hK := by
  by_cases hp : ∃ y, P.bundleSetoid x y ∧ gapPair y ∈ m.portGaps
  · obtain ⟨y, hxy', hy⟩ := hp
    have hxy := plateSetoid_of_bundleSetoid (D := D) hxy'
    obtain ⟨j, hlt, e⟩ := List.mem_iff_getElem.1 hy
    have hj : m.portGaps[j]? = some (gapPair y) := by rw [List.getElem?_eq_getElem hlt, e]
    have hyk := (exists_restComponent hedge hrec hW hWspec hx hc).1 y hxy
    refine (h.isDroppableGroup_iff hedge hrec hW hWspec hrows hM rfl rfl hx hc hxy hj).1
      ((hports j hlt).resolve_left ?_)
    simp [(h.isKeptPort_iff hedge hD hnode hj).2 hyk]
  · push Not at hp
    refine (h.isUsefulBase_iff_of_no_port hedge hrec hW hWspec hx hc hp).2 ?_
    have hmask : ∑ y ∈ univ.filter (fun y => P.bundleSetoid x y),
        portBits m.portGaps (gapPair y) = 0 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.zero_testBit, Bool.eq_false_iff, ne_eq, testBit_sum_portBits gapPair_injective]
      rintro ⟨y, hy, e⟩
      exact hp y (mem_filter.1 hy).2 (List.mem_of_getElem? e)
    have hval := h.expandEntries_portEntries hedge
    obtain ⟨e, he, -, ev⟩ := CompressedPattern.mem_expandEntries.1 (hval ▸
      Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (mem_image.2
        ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩ :
          (univ.filter fun y => P.bundleSetoid x y) ∈ P.bundleClasses))))
    have := hentries e he
    rw [ev] at this
    simpa [hmask] using this

omit h hrows in
open scoped Classical in
/-- A side of a plate into a component is glued into the verticals and lies in that component. -/
theorem exists_gap_of_side {i : Fin D.sides} {t : Fin 4}
    (hv : (t = 1 ∨ t = 3) ∧ ∃ k, D.succ.SameCycle i k ∧ ∃ e, D.side k = some e ∧
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (((C.cut P).plated D).unglue hW).glue (D.dartNumber (.side (i, t))) ∈
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ∧
      ∃ z, P.IsParallelGap z ∧ ∃ hz : cutEquiv P (.seg z) ∈ D.kept,
        baseComponent (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.side (i, t))) =
        baseComponent (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.old ⟨_, hz⟩)) := by
  obtain ⟨ht, k, hk, e, he, hm⟩ := hv
  obtain ⟨z, hz, hze⟩ := mem_bundleVerticals.1 (hrec.next_mem he hm)
  rw [mem_parallelGaps] at hz
  have hzc : D.IsCorner (k, 1) (cutEquiv P (.seg z)) := ⟨e, he, hze.symm⟩
  have hi : P.IsPlateInto D z i := by
    have := (isPlateInto_of_isCorner hedge hzc (by rwa [Equiv.symm_apply_apply])).congr hk.symm
    rwa [Equiv.symm_apply_apply] at this
  refine ⟨?_, z, hz, hzc.mem, baseComponent_eq_of_mem
    (((exists_restComponent hedge hrec hW hWspec hz hzc.mem).2
      (D.dartNumber (.side (i, t)))).2 (.inr ⟨i, t, hi, ht, rfl⟩))⟩
  rcases glue_unglue_side hedge hrec hW hWspec hz hi ht with ⟨-, e'⟩ | ⟨y, hzy, hy, -, e'⟩ <;>
    rw [e']
  · exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ht, hi.exists_mem hz⟩)
  · exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, mem_bundleVerticals.2
      ⟨y, mem_parallelGaps.2 (isParallelGap_of_plateSetoid hz hzy), rfl⟩⟩)

set_option linter.constructorNameAsVariable false in
open scoped Classical in
/-- **The test of the dropped components on codes is the test of every component that is left**,
as a purge asks for it. -/
theorem areBundleRestsDroppable_iff
    (hM : (m.topMaps rs).IsMapsOf (((C.cut P).plated D).unglue hW)
      (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)))
    (hD : D.kept = (C.cut P).keptDarts (P.capRecords m rs))
    (hnode : ∀ s ∈ rs, ∀ a ∈ s.node, m.inCore a = true) :
    m.areBundleRestsDroppable rs = true ↔
      ∀ d ∈ (D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding,
        (((C.cut P).plated D).unglue hW).glue d ∈
            (D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
              (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding ∧
          ∃ hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
              (C := ((C.cut P).plated D).unglue hW)
              ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
                (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) d),
            IsUsefulBase _ _ hK := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  set Vt := (D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
    (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding
  have hvert : ∀ {x}, P.IsParallelGap x → ∀ hxk : cutEquiv P (.seg x) ∈ D.kept,
      D.dartNumber (.old ⟨_, hxk⟩) ∈ Vt := fun {x} hx hxk =>
    mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, mem_bundleVerticals.2
      ⟨x, mem_parallelGaps.2 hx, rfl⟩⟩)
  have hport : ∀ {y : Place P.count} {j : ℕ}, m.portGaps[j]? = some (gapPair y) →
      (m.isKeptPort rs j = true ↔ cutEquiv P (.seg y) ∈ D.kept) :=
    h.isKeptPort_iff hedge hD hnode
  rw [CompressedPattern.areBundleRestsDroppable, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true]
  simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Bool.and_eq_true]
  have hplate : ∀ {y} {i : Fin D.sides} {t : Fin 4}, P.IsParallelGap y → P.IsPlateInto D y i →
      (t = 1 ∨ t = 3) → D.dartNumber (.side (i, t)) ∈ Vt := fun hy hi ht =>
    mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ht, hi.exists_mem hy⟩)
  constructor
  · rintro ⟨hports, hentries⟩
    have hseg := fun x hx hc => h.isUsefulBase_seg_of_tests hedge hrec hW hWspec hrows hM hD hnode
      hports hentries (x := x) hx hc
    intro d hd
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hd
    simp only [PlateData.verticals, mem_filter, mem_univ, true_and] at hv
    rcases v with ⟨c, hc⟩ | ⟨i, t⟩ | ⟨i, b⟩
    · obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hv
      rw [mem_parallelGaps] at hx
      refine ⟨?_, hseg x hx hc⟩
      by_cases hcor : ∃ v, D.IsCorner v (cutEquiv P (.seg x))
      · obtain ⟨⟨i, t⟩, hcor⟩ := hcor
        obtain ⟨-, ht, hi, e⟩ := glue_unglue_seg_of_isCorner hedge hrec hW hWspec hx hc hcor
        rw [Equiv.coe_toEmbedding, e]
        exact hplate hx hi ht
      · obtain ⟨hk, e⟩ := glue_unglue_seg hedge hW hWspec hx hc hcor
        rw [Equiv.coe_toEmbedding, e]
        exact hvert (mem_parallelGaps.1 ((isBundleClosed_parallelGaps.mem_glueIn_iff x).1
          (mem_parallelGaps.2 hx))) hk
    · obtain ⟨hg, z, hz, hzk, e⟩ := exists_gap_of_side hedge hrec hW hWspec hv
      refine ⟨hg, ?_⟩
      rw [Equiv.coe_toEmbedding, e]
      exact hseg z hz hzk
    · exact hv.elim
  · intro hall
    refine ⟨fun j hlt => ?_, fun e he => ?_⟩
    · obtain ⟨y, hy, hpar⟩ := h.exists_of_mem_portGaps hedge (List.getElem_mem hlt)
      have hj : m.portGaps[j]? = some (gapPair y) := by rw [List.getElem?_eq_getElem hlt, hy]
      by_cases hk : m.isKeptPort rs j = true
      · have hyk := (hport hj).1 hk
        exact .inr ((h.isDroppableGroup_iff hedge hrec hW hWspec hrows hM rfl rfl hpar hyk
          (Setoid.refl' _ y) hj).2 (hall _ (hvert hpar hyk)).2)
      · exact .inl (by simpa using hk)
    · by_cases hmask : e.2.1 = 0
      swap
      · exact .inl (.inl hmask)
      have hv : e.2 ∈ CompressedPattern.expandEntries m.portEntries := by
        rw [CompressedPattern.mem_expandEntries]
        exact ⟨e, he, CompressedPattern.pos_of_mem_portEntries m he, rfl⟩
      rw [h.expandEntries_portEntries hedge, Multiset.mem_add, Multiset.mem_map,
        Multiset.mem_replicate] at hv
      rcases hv with ⟨c, hc, ec⟩ | ⟨-, ec⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
        rw [mem_filter] at hx
        have hp : ∀ y, P.bundleSetoid x y → gapPair y ∉ m.portGaps := fun y hxy hy => by
          obtain ⟨j, hlt, ej⟩ := List.mem_iff_getElem.1 hy
          have := (testBit_sum_portBits gapPair_injective
            (univ.filter fun z => P.bundleSetoid x z) m.portGaps j).2
              ⟨y, mem_filter.2 ⟨mem_univ _, hxy⟩, by rw [List.getElem?_eq_getElem hlt, ej]⟩
          rw [← ec] at hmask
          dsimp only at hmask
          simp [hmask] at this
        have hxk : cutEquiv P (.seg x) ∈ D.kept :=
          hD ▸ h.seg_mem_keptDarts_of_no_port hedge hnode hx.2 hp
        have := (h.isUsefulBase_iff_of_no_port hedge hrec hW hWspec hx.2 hxk hp).1
          (hall _ (hvert hx.2 hxk)).2
        rw [← ec]
        exact this.elim (fun h₁ => .inl (.inr h₁)) fun h₂ => .inr h₂
      · exact .inl (.inr (by rw [ec]))

end Pattern.IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex

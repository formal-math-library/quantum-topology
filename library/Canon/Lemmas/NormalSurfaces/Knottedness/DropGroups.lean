/-
The group on codes of a dropped component of the bundle that has a port.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupNumbers
import Canon.Lemmas.NormalSurfaces.Knottedness.JoinedGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.RestComponents

/-!
# The group on codes of a dropped component with a port

When each plate is glued outside the bundle or into components of it, those joined by plates are,
with the plates, a product part of the plated and unglued complex. The verticals of a plate there
are glued to ports. With a port such a part is a group on codes and its
numbers are those summed from the census and the touched verticals.

## Main results

* `Pattern.IsCompressedBy.isGroupPart_restComponent`: a component with a port is a group on codes.
* `Pattern.IsCompressedBy.isDroppableGroup_iff`: its test is that of the component.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

namespace Pattern.IsCompressedBy

open Finset StateCircles
open CompressedPattern (bundleCode plateVertical PurgeRecord)

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

variable {D : (C.cut P).PlateData}

/-- A gap of the bundle at a plate is a port. -/
theorem mem_portGaps_of_isCorner (hrec : P.HasBundlePlates D) {y : Place P.count}
    (hy : P.IsParallelGap y) {x : Fin D.sides × Fin 4}
    (hc : D.IsCorner x (cutEquiv P (.seg y))) : gapPair y ∈ m.portGaps := by
  have hk : C.kind y.1 = .glued := (cut_kind P (.seg y)).symm.trans hc.kind_eq
  refine (h.mem_portGaps_iff hedge y).2 ⟨hy, hk, fun hp => ?_⟩
  refine glue_notMem_of_isCorner hedge hrec hc (PatternedComplex.mem_productDarts_iff.2
    (.inl (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩))) ?_
  rw [cut_glue, cutGlue, if_pos hk]
  exact PatternedComplex.mem_productDarts_iff.2
    (.inl (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hp, rfl⟩))

open scoped Classical in
/-- **The sides of plates into a group are those of plates into its component.** -/
theorem mem_sidesInto_joinedGroup_iff (hrec : P.HasBundlePlates D) {rs : List PurgeRecord}
    (hrows : m.topRows rs =
      List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
    {x y : Place P.count} (hx : P.IsParallelGap x) (hxy : P.plateSetoid D x y) {j : ℕ}
    (hj : m.portGaps[j]? = some (gapPair y)) (i : Fin D.sides) :
    (i : ℕ) ∈ sidesInto (m.topRows rs) (m.isInGroup (m.joinedGroup (m.topRows rs) j)) ↔
      P.IsPlateInto D x i := by
  rw [D.mem_sidesInto_iff hrows]
  constructor
  · rintro ⟨k, hk, e, he, hsel⟩
    simp only [CompressedPattern.isInGroup, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hsel
    have hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
      have := hsel.1.1
      rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not] at this
      rwa [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
    obtain ⟨z, hyz, hz⟩ := (h.mem_joinedGroup_iff hedge hrec hrows hj _).1 hsel.2
    obtain rfl := gapPair_injective (Option.some.inj
      (hz.symm.trans (h.portGaps_portAt_receiver hedge hrec he hm)))
    exact ⟨k, hk, e, he, Setoid.trans' _ hxy hyz⟩
  · rintro ⟨k, hk, e, he, hxe⟩
    have hpar := isParallelGap_of_plateSetoid hx hxe
    have hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
      rwa [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
    refine ⟨k, hk, e, he, ?_⟩
    obtain ⟨p, rfl⟩ := (hrec.receiver he hm).1
    simp only [CompressedPattern.isInGroup, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine ⟨⟨?_, by rw [cutCode_cutEquiv]; rfl⟩, (h.mem_joinedGroup_iff hedge hrec hrows hj _).2
      ⟨_, Setoid.trans' _ (Setoid.symm' _ hxy) hxe, h.portGaps_portAt_receiver hedge hrec he hm⟩⟩
    rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge]
    exact not_not.2 hpar

/-- A port is kept exactly when the dart of its gap is. -/
theorem isKeptPort_iff {rs : List PurgeRecord}
    (hD : D.kept = (C.cut P).keptDarts (P.capRecords m rs))
    (hnode : ∀ s ∈ rs, ∀ a ∈ s.node, m.inCore a = true) {y : Place P.count} {j : ℕ}
    (hj : m.portGaps[j]? = some (gapPair y)) :
    m.isKeptPort rs j = true ↔ cutEquiv P (.seg y) ∈ D.kept := by
  obtain ⟨hy, hk, hout⟩ := (h.mem_portGaps_iff hedge y).1 (List.mem_of_getElem? hj)
  have hcore : m.inCore (P.cutCode (cutEquiv P (.seg y))) = false := by
    rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, Equiv.symm_apply_apply]
    exact not_not.2 hy
  rw [hD, ← h.isKeptDart_cutCode_iff hedge hnode (.inr ⟨(cut_kind P _).trans (by exact hk), ?_⟩),
    CompressedPattern.isKeptDart, hcore, CompressedPattern.portOf, cutCode_cutEquiv]
  · obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [code, Bool.false_eq_true, ↓reduceIte]
    have hnd : m.portGaps.Nodup := List.nodup_dedup _
    rw [show ((y.1 : ℕ), (y.2 : ℕ)) = m.portGaps[j] from e.symm, hnd.idxOf_getElem j hlt]
  · rw [h.glueCode_cutCode, h.inCore_cutCode_iff hedge, cut_glue, cutGlue, if_pos hk,
      Equiv.symm_apply_apply]
    exact hout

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

/-- **Round an edge without ports nothing changes**: a vertical there keeps its kind and mark. -/
theorem kind_mark_unglue_seg {x : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept)
    (hno : ∀ y, circleSetoid P.flipGap P.glueIn x y → gapPair y ∉ m.portGaps) :
    (((C.cut P).plated D).unglue hW).kind (D.dartNumber (.old ⟨_, hxk⟩)) = C.kind x.1 ∧
      (((C.cut P).plated D).unglue hW).mark (D.dartNumber (.old ⟨_, hxk⟩)) = C.mark x.1 := by
  classical
  have hparallel : ∀ y, circleSetoid P.flipGap P.glueIn x y → P.IsParallelGap y := by
    intro y hy
    have key := circleSetoid_le (r := Setoid.ker fun z => P.IsParallelGap z)
      (fun z => propext ⟨IsParallelGap.flipGap, fun hz => P.flipGap_flipGap z ▸ hz.flipGap⟩)
      (fun z => propext (by
        simpa only [mem_parallelGaps] using isBundleClosed_parallelGaps.mem_glueIn_iff z)) hy
    exact (iff_of_eq key).1 hx
  have hnotW : ∀ y, circleSetoid P.flipGap P.glueIn x y →
      ∀ hy : cutEquiv P (.seg y) ∈ D.kept, D.dartNumber (.old ⟨_, hy⟩) ∉ W := by
    intro y hxy hy hw
    have hpd : ∀ z, P.IsParallelGap z → cutEquiv P (.seg z) ∈
        (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun z hz =>
      PatternedComplex.mem_productDarts_iff.2
        (.inl (mem_bundleVerticals.2 ⟨z, mem_parallelGaps.2 hz, rfl⟩))
    obtain ⟨hk, hout, -⟩ := (PlateData.mem_iff_of_mem_productDarts
      (isBundleClosed_parallelGaps.isProductSet hedge) hWspec hy (hpd y (hparallel y hxy))).1 hw
    rw [cut_kind, cutKind] at hk
    have hg : (C.cut P).glue (cutEquiv P (.seg y)) = cutEquiv P (.seg (P.glueGap y)) := by
      rw [cut_glue, cutGlue, if_pos hk]
      rfl
    exact hno y hxy ((h.mem_portGaps_iff hedge y).2
      ⟨hparallel y hxy, hk, fun hp => hout (hg ▸ hpd _ hp)⟩)
  have hxW := hnotW x (Setoid.refl' _ x) hxk
  refine ⟨(kind_unglue_of_not_mem hW hxW).trans
    ((PlateData.plated_kind_apply _).trans (cut_kind P _)), ?_⟩
  have hold : ((C.cut P).plated D).mark (D.dartNumber (.old ⟨_, hxk⟩)) = C.mark x.1 :=
    (PlateData.plated_mark_apply _).trans (cut_mark P _)
  by_cases hm : C.mark x.1 = true
  · exact (mark_unglue_of_mark hW (hold.trans hm)).trans hm.symm
  rw [Bool.not_eq_true] at hm
  rw [hm, Bool.eq_false_iff]
  intro hmark
  rcases (mark_unglue hW _).1 hmark with e | ⟨u, v, hu, -, huW, -⟩
  · exact absurd (hold.symm.trans e) (by simp [hm])
  -- the edge of the vertical consists of the verticals over its circle of gaps
  let T : Fin ((C.cut P).plated D).size → Prop := fun u => ∃ y,
    circleSetoid P.flipGap P.glueIn x y ∧ ∃ hy, u = D.dartNumber (.old ⟨cutEquiv P (.seg y), hy⟩)
  have hTf : ∀ u, T u → T (((C.cut P).plated D).flip u) := by
    rintro _ ⟨y, hxy, hy, rfl⟩
    refine ⟨_, Setoid.trans' _ hxy (circleSetoid_left _ _ y), cut_flip_seg y ▸ D.flip_mem _ hy, ?_⟩
    exact (PlateData.plated_flip_apply _).trans
      (PlateData.dartNumber_old_congr _ _ (cut_flip_seg y))
  have hTg : ∀ u, T u → T (hW.keptGlue u) := by
    rintro _ ⟨y, hxy, hy, rfl⟩
    obtain ⟨hk, e⟩ := glue_unglue_seg hedge hW hWspec (hparallel y hxy) hy fun ⟨_, hc⟩ =>
      hno y hxy (h.mem_portGaps_of_isCorner hedge hrec (hparallel y hxy) hc)
    exact ⟨_, Setoid.trans' _ hxy (circleSetoid_right _ _ y), hk, e⟩
  have hT : T u := cast (circleSetoid_le (r := Setoid.ker T)
    (fun z => propext ⟨hTf z, fun hz => ((C.cut P).plated D).flip_flip z ▸ hTf _ hz⟩)
    (fun z => propext ⟨hTg z, fun hz => hW.keptGlue_keptGlue z ▸ hTg _ hz⟩) hu)
    ⟨x, Setoid.refl' _ x, hxk, rfl⟩
  obtain ⟨y, hxy, hy, rfl⟩ := hT
  exact hnotW y hxy hy huW

variable {rs : List PurgeRecord}
  (hrows : m.topRows rs =
    List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
  {M : CodeMaps (PlateCode CutCode)}
  (hM : M.IsMapsOf (((C.cut P).plated D).unglue hW)
    (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)))
  (hrot : M.rot = (m.cutMaps.plated (m.topRows rs)).rot)
  (hflip : M.flip = (m.cutMaps.plated (m.topRows rs)).flip)
include hrows hM hrot hflip

omit h hrows hrot hflip in
/-- A gap of the bundle is glued to its neighbour in the bundle or, at a plate, to a side of it. -/
theorem glue_bundleCode_gap {z : Place P.count} (hz : P.IsParallelGap z)
    (hzk : cutEquiv P (.seg z) ∈ D.kept) :
    ((¬ ∃ v, D.IsCorner v (cutEquiv P (.seg z))) ∧
      M.glue (bundleCode (gapPair z)) = bundleCode (gapPair (P.glueIn z))) ∨
    (P.glueIn z = z ∧ ∃ i b, P.IsPlateInto D z i ∧
      M.glue (bundleCode (gapPair z)) = plateVertical (i : ℕ) b) := by
  have hcode : ∀ w (hw : cutEquiv P (.seg w) ∈ D.kept),
      D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber (.old ⟨_, hw⟩))) =
        bundleCode (gapPair w) := fun w hw => by
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun a => (some a, 0, 0)) (cutCode_cutEquiv P _)
  have hbool : ∀ k : Fin 4, k = 1 ∨ k = 3 → ∃ b : Bool, k = bif b then 3 else 1 := by decide
  rw [← hcode z hzk]
  by_cases hc : ∃ v, D.IsCorner v (cutEquiv P (.seg z))
  · obtain ⟨⟨i, k⟩, hc⟩ := hc
    obtain ⟨hfix, hk, hi, e⟩ := glue_unglue_seg_of_isCorner hedge hrec hW hWspec hz hzk hc
    obtain ⟨b, rfl⟩ := hbool k hk
    refine .inr ⟨hfix, i, b, hi, (hM.glue _).trans
      ((congrArg (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) e).trans ?_)⟩
    show D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber _)) = _
    rw [Equiv.symm_apply_apply]
    cases b <;> rfl
  · obtain ⟨hk, e⟩ := glue_unglue_seg hedge hW hWspec hz hzk hc
    exact .inl ⟨hc, (hM.glue _).trans
      ((congrArg (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) e).trans (hcode _ hk))⟩

omit hrows hrot hflip in
open scoped Classical in
/-- Away from the ports the kind and the marks at a vertical and its rim are those of the cut. -/
theorem old_bundleCode_gap {x z : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) (hxz : P.plateSetoid D x z)
    (hno : ∀ y, P.plateSetoid D x y → circleSetoid P.flipGap P.glueIn z y →
      gapPair y ∉ m.portGaps) :
    M.kind (bundleCode (gapPair z)) = m.kindCode ((0 : Fin 3), gapPair z) ∧
      M.mark (bundleCode (gapPair z)) = m.markCode ((0 : Fin 3), gapPair z) ∧
      M.mark (M.next (bundleCode (gapPair z))) =
        m.markCode (m.cutMaps.next ((0 : Fin 3), gapPair z)) := by
  set s := univ.filter fun z => P.plateSetoid D x z
  have hmem : ∀ z, z ∈ s ↔ P.plateSetoid D x z := fun z => by simp [s]
  have hclosed : P.IsBundleClosed s := isBundleClosed_plateClass hx
  have hz := (hmem z).2 hxz
  obtain ⟨hkept, hK⟩ := exists_restComponent hedge hrec hW hWspec hx hxk
  obtain ⟨-, hfull⟩ := exists_isProductSet_restComponent hedge hrec hW hWspec hx hxk
  have hzk := hkept z hxz
  have hcode : D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber (.old ⟨_, hzk⟩))) =
      bundleCode (gapPair z) := by
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun a => (some a, 0, 0)) (cutCode_cutEquiv P _)
  have hno' : ∀ w, circleSetoid P.flipGap P.glueIn z w → gapPair w ∉ m.portGaps := fun w hw =>
    hno w ((hmem w).1 ((iff_of_eq ((circleSetoid_le (r := Setoid.ker fun u => u ∈ s)
      (fun u => propext (hclosed.mem_flipGap_iff u))
      (fun u => propext (hclosed.mem_glueIn_iff u))) hw)).1 hz)) hw
  obtain ⟨hk, hm⟩ := h.kind_mark_unglue_seg hedge hrec hW hWspec (hclosed.parallel z hz) hzk hno'
  rw [← hcode]
  refine ⟨(hM.kind _).trans ((congrArg RegionKind.code hk).trans (h.kindCode_code (.seg z)).symm),
    (hM.mark _).trans (hm.trans (h.markCode_code (.seg z)).symm),
    (congrArg M.mark (hM.next _)).trans ((hM.mark _).trans
      ((hfull _ ((hK _).2 (.inl ⟨z, hxz, hzk, rfl⟩))).trans ?_))⟩
  show _ = m.markCode (m.cutMaps.next (P.code (.seg z)))
  rw [hk, ← cutCode_cutEquiv, h.next_cutCode, h.markCode_cutCode,
    hclosed.hasFullEnds _ (mem_bundleVerticals.2 ⟨z, hz, rfl⟩), cut_kind]
  rfl

omit h hrows hrot hflip in
/-- A side of a plate into a component is glued, at a lake, to itself or else to a gap of it. -/
theorem glue_plateVertical_side {x : Place P.count} (hx : P.IsParallelGap x) {i : Fin D.sides}
    (hi : P.IsPlateInto D x i) (b : Bool) :
    (D.side i = none ∧ M.glue (plateVertical (i : ℕ) b) = plateVertical (i : ℕ) b) ∨
    (D.side i ≠ none ∧
      ∃ z, P.plateSetoid D x z ∧ M.glue (plateVertical (i : ℕ) b) = bundleCode (gapPair z)) := by
  have hside : D.plateCode P.cutCode
      (D.dartNumber.symm (D.dartNumber (.side (i, bif b then 3 else 1)))) = plateVertical i b := by
    rw [Equiv.symm_apply_apply]
    cases b <;> rfl
  rw [← hside]
  rcases glue_unglue_side hedge hrec hW hWspec hx hi
    (show (bif b then (3 : Fin 4) else 1) = 1 ∨ _ = 3 by cases b <;> simp) with
    ⟨hd, e⟩ | ⟨z, hxz, hz, hd, e⟩
  · exact .inl ⟨hd, (hM.glue _).trans
      (congrArg (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) e)⟩
  · refine .inr ⟨hd, z, hxz, (hM.glue _).trans
      ((congrArg (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) e).trans ?_)⟩
    show D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber _)) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun a => (some a, 0, 0)) (cutCode_cutEquiv P _)

open scoped Classical in
/-- **A component with a port that is left is a group on codes.** -/
theorem isGroupPart_restComponent {x y : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) (hxy : P.plateSetoid D x y) {j : ℕ}
    (hj : m.portGaps[j]? = some (gapPair y)) :
    ∃ σ, IsGroupPart P m (((C.cut P).plated D).unglue hW) M
      (fun u => D.plateCode P.cutCode (D.dartNumber.symm u)) (m.topRows rs) σ
      (m.joinedGroup (m.topRows rs) j)
      (univ.filter fun z => P.plateSetoid D x z)
      (baseComponent (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩))) := by
  set code : Fin (((C.cut P).plated D).unglue hW).size → PlateCode CutCode :=
    fun u => D.plateCode P.cutCode (D.dartNumber.symm u)
  set s := univ.filter fun z => P.plateSetoid D x z
  have hmem : ∀ z, z ∈ s ↔ P.plateSetoid D x z := fun z => by simp [s]
  have hclosed : P.IsBundleClosed s := isBundleClosed_plateClass hx
  obtain ⟨hkept, hK⟩ := exists_restComponent hedge hrec hW hWspec hx hxk
  obtain ⟨-, hfull⟩ := exists_isProductSet_restComponent hedge hrec hW hWspec hx hxk
  have hcode : ∀ z (hz : cutEquiv P (.seg z) ∈ D.kept),
      code (D.dartNumber (.old ⟨_, hz⟩)) = bundleCode (gapPair z) := fun z hz => by
    show D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber _)) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun a => (some a, 0, 0)) (cutCode_cutEquiv P _)
  have hside : ∀ (i : Fin D.sides) (b : Bool),
      code (D.dartNumber (.side (i, bif b then 3 else 1))) = plateVertical i b := fun i b => by
    show D.plateCode P.cutCode (D.dartNumber.symm (D.dartNumber _)) = _
    rw [Equiv.symm_apply_apply]
    cases b <;> rfl
  have hbool : ∀ k : Fin 4, k = 1 ∨ k = 3 → ∃ b : Bool, k = bif b then 3 else 1 := by decide
  have hlen : (m.topRows rs).length = D.sides := by simp [hrows]
  have hlt : ∀ {i}, i ∈ sidesInto (m.topRows rs)
      (m.isInGroup (m.joinedGroup (m.topRows rs) j)) → i < D.sides :=
    fun hi => hlen ▸ List.mem_range.1 (List.mem_of_mem_filter hi)
  have hinto := h.mem_sidesInto_joinedGroup_iff hedge hrec hrows hx hxy hj
  -- a side into the component is glued to a gap of it or is a lake
  have hglueSide := fun i hi b => glue_plateVertical_side hedge hrec hW hWspec hM hx
    ((hinto ⟨i, hlt hi⟩).1 hi) b
  have h_gap := fun z hz => glue_bundleCode_gap hedge hrec hW hWspec hM
    (hclosed.parallel z hz) (hkept z ((hmem z).1 hz))
  refine ⟨((finCongr hlen).symm).permCongr D.succ, ?_⟩
  refine
    { maps := hM
      rot_eq := hrot
      flip_eq := hflip
      succ_eq := fun i => ?_
      closed := hclosed
      covered := fun z hz =>
        let ⟨w, hzw, hw⟩ := h.exists_portGap_of_plateSetoid hedge hrec
          (Setoid.trans' _ (Setoid.symm' _ hxy) ((hmem z).1 hz)) (List.mem_of_getElem? hj)
        ⟨w, (hmem w).2 (Setoid.trans' _ ((hmem z).1 hz) (plateSetoid_of_bundleSetoid hzw)), hw,
          hzw⟩
      mem_group := fun k => ?_
      mem_iff := fun d => ?_
      exists_gap := fun z hz => ⟨_, hcode z (hkept z ((hmem z).1 hz))⟩
      exists_side := fun i hi b => ⟨_, hside ⟨i, hlt hi⟩ b⟩
      glue_gap := fun z hz hne => ?_
      glue_port := fun z hz hfix => ?_
      glue_side := fun i hi b =>
        (hglueSide i hi b).imp And.right fun ⟨_, z, hz, e⟩ => ⟨z, (hmem z).2 hz, e⟩
      glue_lake := fun i hi => ?_
      short := fun d _ => ?_
      old := fun z hz hno => ?_ }
  · rw [List.getElem_of_eq hrows]
    simp [List.getElem_ofFn]
    rfl
  · simp only [hmem]
    rw [h.mem_joinedGroup_iff hedge hrec hrows hj]
    exact exists_congr fun z => and_congr_left fun _ =>
      ⟨fun hz => Setoid.trans' _ hxy hz, fun hz => Setoid.trans' _ (Setoid.symm' _ hxy) hz⟩
  · rw [hK]
    constructor
    · rintro (⟨z, hxz, hz, rfl⟩ | ⟨i, k, hin, hk, rfl⟩)
      · exact .inl ⟨z, (hmem z).2 hxz, hcode z hz⟩
      · obtain ⟨b, rfl⟩ := hbool k hk
        exact .inr ⟨i, (hinto i).2 hin, b, hside i b⟩
    · rintro (⟨z, hz, e⟩ | ⟨i, hi, b, e⟩)
      · exact .inl ⟨z, (hmem z).1 hz, hkept z ((hmem z).1 hz),
          hM.injective (e.trans (hcode z (hkept z ((hmem z).1 hz))).symm)⟩
      · exact .inr ⟨⟨i, hlt hi⟩, bif b then 3 else 1, (hinto ⟨i, hlt hi⟩).1 hi,
          by cases b <;> simp, hM.injective (e.trans (hside ⟨i, hlt hi⟩ b).symm)⟩
  · exact ((h_gap z hz).resolve_right fun hfix => hne hfix.1).2
  · rcases h_gap z hz with ⟨-, e⟩ | ⟨-, i, b, hi, e⟩
    · exact .inl (by rw [e, hfix])
    · exact .inr ⟨i, (hinto i).2 (hi.mono ((hmem z).1 hz)), b, e⟩
  · have hrow : (m.topRows rs)[(i : ℕ)].1 = none ↔ D.side ⟨i, hlt hi⟩ = none := by
      rw [List.getElem_of_eq hrows]
      simp [List.getElem_ofFn]
    rw [hrow]
    rcases hglueSide i hi false with ⟨hd, e⟩ | ⟨hd, z, -, e⟩
    · exact iff_of_true e hd
    · exact iff_of_false (by rw [e]; exact CompressedPattern.bundleCode_ne_plateVertical _ _ _) hd
  · obtain ⟨L, hl, hd, hf, hg⟩ := h.exists_edgeList_topRows hrows d
    refine ⟨L, hl, hd, hf, fun u hu => ?_⟩
    by_cases huW : u ∈ W
    · exact (congrArg (· ∈ L) ((glue_unglue hW u).trans (if_pos huW))).mpr hu
    · exact (congrArg (· ∈ L) ((glue_unglue hW u).trans (if_neg huW))).mpr (hg u hu)
  · exact h.old_bundleCode_gap hedge hrec hW hWspec hM hx hxk ((hmem z).1 hz)
      fun y hy => hno y ((hmem y).2 hy)

open scoped Classical in
/-- **The test of a group with a port is that of its component.** -/
theorem isDroppableGroup_iff {x y : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) (hxy : P.plateSetoid D x y) {j : ℕ}
    (hj : m.portGaps[j]? = some (gapPair y)) :
    m.isDroppableGroup M (m.topRows rs) (m.joinedGroup (m.topRows rs) j) = true ↔
      ∃ hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
          (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.old ⟨_, hxk⟩))), IsUsefulBase _ _ hK := by
  obtain ⟨σ, hG⟩ := h.isGroupPart_restComponent hedge hrec hW hWspec hrows hM hrot hflip hx hxk
    hxy hj
  obtain ⟨hK, hfull⟩ := exists_isProductSet_restComponent hedge hrec hW hWspec hx hxk
  rw [CompressedPattern.isDroppableGroup, (hG.hasFullEnds_iff h hK).1 hfull,
    ← hG.baseEuler_eq_groupEuler h hK hedge, ← hG.verticalMarks_eq_groupMarks h hK hedge]
  simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.ofNat_le_cast]
  exact ⟨fun hd => ⟨hK, isBaseConnected_baseComponent _ _, hfull, hd⟩, fun ⟨_, hu⟩ => hu.disc⟩

end Pattern.IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex

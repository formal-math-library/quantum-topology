/-
The numbers of a group inside the parallelity bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupBase

/-!
# The numbers of a group inside the bundle

The cells and the edges of the base of a group are counted in `GroupBase`. Points change only in
the touched classes. So the numbers computed from the census and the touched verticals are the Euler
characteristic of the base and its marks, and the ends are full when they are so where touched.

## Main results

* `IsGroupPart.baseEuler_eq_groupEuler`, `IsGroupPart.verticalMarks_eq_groupMarks`,
  `IsGroupPart.hasFullEnds_iff`: the tests of a group on codes are those of its product part.
-/

namespace NormalSurfaces.Knottedness

open Function Relation StateCircles Finset
open PatternedComplex (Place cutEquiv)
open CompressedPattern (bundleCode plateVertical)

/-- Classes of two involutions on a subtype closed under them are their classes on the whole. -/
theorem circleSetoid_subtype_iff {Φ : Type*} {a b : Φ → Φ} {p : Φ → Prop}
    {a' b' : Subtype p → Subtype p} (ha' : ∀ x, (a' x : Φ) = a x) (hb' : ∀ x, (b' x : Φ) = b x)
    (ha : Involutive a) (hb : Involutive b) (x y : Subtype p) :
    circleSetoid a' b' x y ↔ circleSetoid a b (x : Φ) y := by
  refine ⟨fun h => (circleSetoid_le (r := (circleSetoid a b).comap Subtype.val)
    (fun z => show circleSetoid a b z (a' z : Φ) from ha' z ▸ circleSetoid_left a b _)
    (fun z => show circleSetoid a b z (b' z : Φ) from hb' z ▸ circleSetoid_right a b _)) h,
    fun h => ?_⟩
  suffices key : ∀ u v, circleSetoid a b u v → (p u ↔ p v) ∧
      ∀ hu hv, circleSetoid a' b' ⟨u, hu⟩ ⟨v, hv⟩ from (key _ _ h).2 x.2 y.2
  intro u v huv
  induction huv with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · refine ⟨⟨fun hu => ha' ⟨u, hu⟩ ▸ (a' ⟨u, hu⟩).2,
        fun hv => ha u ▸ ha' ⟨a u, hv⟩ ▸ (a' ⟨a u, hv⟩).2⟩, fun hu hv => ?_⟩
      rw [show (⟨a u, hv⟩ : Subtype p) = a' ⟨u, hu⟩ from Subtype.ext (ha' ⟨u, hu⟩).symm]
      exact circleSetoid_left a' b' _
    · refine ⟨⟨fun hu => hb' ⟨u, hu⟩ ▸ (b' ⟨u, hu⟩).2,
        fun hv => hb u ▸ hb' ⟨b u, hv⟩ ▸ (b' ⟨b u, hv⟩).2⟩, fun hu hv => ?_⟩
      rw [show (⟨b u, hv⟩ : Subtype p) = b' ⟨u, hu⟩ from Subtype.ext (hb' ⟨u, hu⟩).symm]
      exact circleSetoid_right a' b' _
  | refl u => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
  | symm u v _ ih => exact ⟨ih.1.symm, fun hu hv => Setoid.symm' _ (ih.2 hv hu)⟩
  | trans u v w _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hu hw =>
      Setoid.trans' _ (ih.2 hu (ih.1.1 hu)) (ih'.2 (ih.1.1 hu) hw)⟩

namespace CompressedPattern

/-- A sum over the entries with a property is the sum over the values they describe. -/
theorem sum_map_filter_expandEntries (L : List (ℕ × ℕ × ℕ × ℤ)) (q : ℕ × ℕ × ℤ → Bool)
    (f : ℕ × ℕ × ℤ → ℤ) :
    ((L.filter fun e => q e.2).map fun e => (e.1 : ℤ) * f e.2).sum =
      (((expandEntries L).filter fun v => q v = true).map f).sum := by
  induction L with
  | nil => simp [expandEntries]
  | cons e L ih =>
    simp only [expandEntries, List.map_cons, List.sum_cons, Multiset.filter_add, Multiset.map_add,
      Multiset.sum_add] at ih ⊢
    have hrep : (((Multiset.replicate e.1 e.2).filter fun v => q v = true).map f).sum =
        if q e.2 then (e.1 : ℤ) * f e.2 else 0 := by
      by_cases hq : q e.2
      · rw [Multiset.filter_eq_self.2 fun v hv => (Multiset.eq_of_mem_replicate hv).symm ▸ hq]
        simp [hq]
      · rw [Multiset.filter_eq_nil.2 fun v hv => (Multiset.eq_of_mem_replicate hv).symm ▸ hq]
        simp [hq]
    rw [← ih, hrep]
    by_cases hq : q e.2 <;> simp [hq]

end CompressedPattern

namespace IsGroupPart

open PatternedComplex.Pattern (gapPair)

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} {Q : PatternedComplex}
  {M : CodeMaps (PlateCode CutCode)} {code : Fin Q.size → PlateCode CutCode}
  {rows : List (Option CutCode × ℕ × Bool)} {σ : Equiv.Perm (Fin rows.length)} {group : List ℕ}
  {s : Finset (Place P.count)} {V : Finset (Fin Q.size)}
  (hG : IsGroupPart P m Q M code rows σ group s V)

variable (h : P.IsCompressedBy m) (hV : Q.IsProductSet V)
include hG h

/-! ### The vertices -/

include hV in
/-- The touched gaps are closed under the steps round edges. -/
theorem vertical_mem_touchedSet_iff (x : {x // x ∈ s}) :
    (hG.vertical (hG.flipStep x) ∈ hG.touchedSet ↔ hG.vertical x ∈ hG.touchedSet) ∧
      (hG.vertical (hG.glueStep x) ∈ hG.touchedSet ↔ hG.vertical x ∈ hG.touchedSet) := by
  refine ⟨?_, ?_⟩
  · rw [← show hV.endPerm (hG.vertical x) = hG.vertical (hG.flipStep x) from
      hG.endPerm_vertical h hV x]
    exact hG.endPerm_mem_touchedSet hV _
  · by_cases hx : P.glueIn x.1 = x.1
    · rw [show hG.glueStep x = x from Subtype.ext hx]
    · rw [← show hV.gluePerm (hG.vertical x) = hG.vertical (hG.glueStep x) from
        hG.gluePerm_vertical hV x hx]
      exact hG.gluePerm_mem_touchedSet hV _

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

omit hG hV in
/-- The run of a gap on codes is its class round its edge. -/
theorem mem_runList_iff (x : {x // x ∈ s}) (g : ℕ × ℕ) :
    g ∈ m.runList (gapPair x.1) ↔
      ∃ y, circleSetoid P.flipGap P.glueIn x.1 y ∧ gapPair y = g := by
  classical
  have he := h.isExclusion_bundleExclusion hedge
  obtain ⟨hf, hg, -⟩ := h.gapPair_steps he
  let succs : ℕ × ℕ → List (ℕ × ℕ) := fun u =>
    [m.flipPlace u, m.glueInCode m.bundleExclusion u]
  have hreach : ∀ u, IsReached succs [gapPair x.1] u →
      ∃ y, circleSetoid P.flipGap P.glueIn x.1 y ∧ gapPair y = u := by
    rintro u ⟨a, ha, hr⟩
    obtain rfl := List.mem_singleton.1 ha
    induction hr with
    | refl => exact ⟨_, Setoid.refl' _ _, rfl⟩
    | tail _ hs ih =>
      obtain ⟨y, hy, rfl⟩ := ih
      simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨_, Setoid.trans' _ hy (circleSetoid_left _ _ y), hf y⟩
      · exact ⟨_, Setoid.trans' _ hy (circleSetoid_right _ _ y), hg y⟩
  have hclosed : isClosedUnder succs
      (closeList succs (m.table.length + 1) [gapPair x.1]) = true := by
    refine isClosedUnder_closeList fun T hT hTr => ?_
    rw [← List.toFinset_card_of_nodup hT]
    refine le_trans (card_le_card (t := ((univ : Finset (Place P.count)).filter fun y =>
      circleSetoid P.flipGap P.glueIn x.1 y).image gapPair) fun u hu => ?_) ?_
    · obtain ⟨y, hy, e⟩ := hreach u (hTr u (List.mem_toFinset.1 hu))
      exact mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩, e⟩
    · refine card_image_le.trans ((card_le_card_of_injOn (t := univ) Sigma.fst
        (fun _ _ => mem_coe.2 (mem_univ _)) fun y hy z hz e => ?_).trans ?_)
      · exact PatternedComplex.Pattern.eq_of_circleSetoid_glueIn
          (Setoid.trans' _ (Setoid.symm' _ (mem_filter.1 (mem_coe.1 hy)).2)
            (mem_filter.1 (mem_coe.1 hz)).2) e
      · rw [card_univ, Fintype.card_fin, h.length_table_eq]
        exact Nat.le_succ _
  refine (mem_closeList_iff hclosed).trans ⟨hreach g, ?_⟩
  rintro ⟨y, hy, rfl⟩
  suffices key : ∀ u v, circleSetoid P.flipGap P.glueIn u v →
      (IsReached succs [gapPair x.1] (gapPair u) ↔ IsReached succs [gapPair x.1] (gapPair v)) from
    (key _ _ hy).1 ⟨_, List.mem_singleton_self _, .refl⟩
  intro u v huv
  induction huv with
  | rel u v huv =>
    have hstep : ∀ a b, (b = P.flipGap a ∨ b = P.glueIn a) →
        IsReached succs [gapPair x.1] (gapPair a) → IsReached succs [gapPair x.1] (gapPair b) :=
      fun a b hab ⟨c, hc, hr⟩ => ⟨c, hc, hr.tail (by
        rcases hab with rfl | rfl <;> simp [succs, hf, hg])⟩
    refine ⟨hstep u v huv, hstep v u ?_⟩
    rcases huv with rfl | rfl
    exacts [.inl (P.flipGap_flipGap u).symm, .inr (P.glueIn_glueIn u).symm]
  | refl u => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

/-- **The vertices of the base**: only the touched classes differ from those of the bundle. -/
theorem numCircles_vertices : numCircles hV.endPerm hV.gluePerm +
    classesCount m.runList ((m.touched M rows group).filterMap fun u => u.1.map Prod.snd) =
      numCircles hG.flipStep hG.glueStep +
        classesCount (M.edgeList (m.edgeBound rows)) (m.touched M rows group) := by
  classical
  have hnd : (m.touched M rows group).Nodup := nodup_closeList _
  have hmem : ∀ {u}, u ∈ m.touched M rows group →
      ∃ v : V, v ∈ hG.touchedSet ∧ code v = u := fun {u} hu => by
    obtain ⟨d, hd, rfl, -⟩ := (hG.mem_touched_iff hV).1 hu
    exact ⟨⟨d, hd⟩, hu, rfl⟩
  have hnew : classesCount (M.edgeList (m.edgeBound rows)) (m.touched M rows group) =
      Nat.card (Quotient ((circleSetoid hV.endPerm hV.gluePerm).comap
        (Subtype.val : hG.touchedSet → V))) := by
    refine classesCount_eq_card hnd (f := fun v : hG.touchedSet => code v.1)
      (fun u v e => Subtype.ext (Subtype.ext (hG.maps.injective e))) _ (fun a => ?_) fun u v => ?_
    · exact ⟨fun ha => (hmem ha).elim fun v hv => ⟨⟨v, hv.1⟩, hv.2⟩, fun ⟨v, e⟩ => e ▸ v.2⟩
    · show _ ↔ circleSetoid hV.endPerm hV.gluePerm u.1 v.1
      rw [hG.maps.mem_edgeList_iff (hG.short _ u.1.2),
        circleSetoid_subtype_iff (a := Q.flip) (b := Q.glue) (fun _ => rfl)
          (hG.gluePerm_apply hV) Q.flip_flip Q.glue_glue]
      exact ⟨fun ⟨z, hz, e⟩ => hG.maps.injective e ▸ hz, fun hz => ⟨_, hz, rfl⟩⟩
  have hold : classesCount m.runList
      ((m.touched M rows group).filterMap fun u => u.1.map Prod.snd) =
      Nat.card (Quotient ((circleSetoid hG.flipStep hG.glueStep).comap
        (Subtype.val : {x // hG.vertical x ∈ hG.touchedSet} → {x // x ∈ s}))) := by
    have hsnd : ∀ u ∈ m.touched M rows group, ∀ g, u.1.map Prod.snd = some g →
        ∃ x : {x // x ∈ s}, hG.vertical x ∈ hG.touchedSet ∧ gapPair x.1 = g ∧
          u = bundleCode g := fun u hu g hg => by
      obtain ⟨v, hvT, rfl⟩ := hmem hu
      by_cases hv : v ∈ Set.range hG.vertical
      · obtain ⟨x, rfl⟩ := hv
        rw [hG.code_vertical] at hg ⊢
        obtain rfl : gapPair x.1 = g := by simpa [bundleCode] using hg
        exact ⟨x, hvT, rfl, rfl⟩
      · obtain ⟨-, b, e⟩ := hG.sideOf_spec hv
        simp [e, plateVertical] at hg
    refine classesCount_eq_card ?_
      (f := fun x : {x // hG.vertical x ∈ hG.touchedSet} => gapPair x.1.1)
      (fun x y e => Subtype.ext (Subtype.ext (PatternedComplex.Pattern.gapPair_injective e))) _
      (fun a => ?_) fun x y => ?_
    · refine List.pairwise_filterMap.2 (hnd.imp_of_mem fun {u u'} hu hu' hne g hg g' hg' e => ?_)
      obtain ⟨-, -, -, e₁⟩ := hsnd u hu g hg
      obtain ⟨-, -, -, e₂⟩ := hsnd u' hu' g' hg'
      exact hne (e₁.trans (e ▸ e₂.symm))
    · constructor
      · intro ha
        obtain ⟨u, hu, hg⟩ := List.mem_filterMap.1 ha
        obtain ⟨x, hx, e, -⟩ := hsnd u hu a hg
        exact ⟨⟨x, hx⟩, e⟩
      · rintro ⟨x, rfl⟩
        exact List.mem_filterMap.2 ⟨_, x.2, by simp [hG.code_vertical, bundleCode]⟩
    · show _ ↔ circleSetoid hG.flipStep hG.glueStep x.1 y.1
      rw [mem_runList_iff h hedge,
        circleSetoid_subtype_iff (a := P.flipGap) (b := P.glueIn) (fun _ => rfl) (fun _ => rfl)
          P.flipGap_flipGap P.glueIn_glueIn]
      exact ⟨fun ⟨z, hz, e⟩ => PatternedComplex.Pattern.gapPair_injective e ▸ hz,
        fun hz => ⟨_, hz, rfl⟩⟩
  rw [hnew, hold]
  refine numCircles_add_eq_of_agree_off (a := hG.flipStep) (b := hG.glueStep)
    hG.vertical_injective (hG.endPerm_mem_touchedSet hV) (hG.gluePerm_mem_touchedSet hV)
    (fun x => (hG.vertical_mem_touchedSet_iff h hV x).1)
    (fun x => (hG.vertical_mem_touchedSet_iff h hV x).2)
    (fun v hv => not_not.1 fun hr => hv (hG.mem_touchedSet_of_off hV hr))
    (fun x _ => hG.endPerm_vertical h hV x) fun x hx => ?_
  by_cases hfix : P.glueIn x.1 = x.1
  · rw [show hG.glueStep x = x from Subtype.ext hfix]
    refine hG.eq_vertical ?_
    rcases hG.glue_port x.1 x.2 hfix with e | ⟨i, -, b, e⟩
    · rw [hG.code_gluePerm hV, hG.code_vertical, e]
    · refine absurd ((hG.gluePerm_mem_touchedSet hV _).1 (hG.mem_touchedSet_of_off hV
        (hG.off_of_code (i := i) (b := b) ?_))) hx
      rw [hG.code_gluePerm hV, hG.code_vertical, e]
  · exact hG.gluePerm_vertical hV x hfix

omit hV in
/-- **The entries of the group sum a weight over its gaps.** -/
theorem sum_groupEntries (f : ℕ × ℕ × ℤ → ℤ) (w : Place P.count → ℤ)
    (hf : ∀ c ∈ P.bundleClasses, f (∑ x ∈ c, portBits m.portGaps (gapPair x),
      {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card, P.baseEuler c) = ∑ x ∈ c, w x) :
    ((m.groupEntries group).map fun e => (e.1 : ℤ) * f e.2).sum = ∑ x ∈ s, w x := by
  classical
  let q : ℕ × ℕ × ℤ → Bool := fun v =>
    ((List.range m.portGaps.length).filter fun j => v.1.testBit j).any
      fun j => decide (j ∈ group)
  have hq : ∀ c ∈ P.bundleClasses,
      (q (∑ x ∈ c, portBits m.portGaps (gapPair x),
        {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card, P.baseEuler c) = true ↔ c ⊆ s) := by
    intro c hc
    simp only [q, List.any_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq,
      testBit_sum_portBits PatternedComplex.Pattern.gapPair_injective]
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hc
    constructor
    · rintro ⟨j, ⟨-, x, hx, hj⟩, hjg⟩
      obtain ⟨y, hy, e⟩ := (hG.mem_group j).1 hjg
      obtain rfl : x = y :=
        PatternedComplex.Pattern.gapPair_injective (Option.some.inj (hj.symm.trans e))
      intro z hz
      exact (hG.closed.mem_iff_of_bundleSetoid (P.bundleSetoid.trans'
        (P.bundleSetoid.symm' (mem_filter.1 hx).2) (mem_filter.1 hz).2)).1 hy
    · intro hcs
      have hx₀c : x₀ ∈ univ.filter fun y => P.bundleSetoid x₀ y :=
        mem_filter.2 ⟨mem_univ _, P.bundleSetoid.refl' x₀⟩
      obtain ⟨y, hy, hyp, hxy⟩ := hG.covered x₀ (hcs hx₀c)
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hyp
      have hje : m.portGaps[j]? = some (gapPair y) := by rw [List.getElem?_eq_getElem hj, e]
      exact ⟨j, ⟨hj, y, mem_filter.2 ⟨mem_univ _, hxy⟩, hje⟩, (hG.mem_group j).2 ⟨y, hy, hje⟩⟩
  have hz : ∀ n,
      (Multiset.replicate n ((0, 0, 0) : ℕ × ℕ × ℤ)).filter (fun v => q v = true) = 0 :=
    fun n => Multiset.filter_eq_nil.2 fun v hv => by
      rw [Multiset.eq_of_mem_replicate hv]
      simp [q]
  rw [show m.groupEntries group = m.portEntries.filter fun e => q e.2 from rfl,
    CompressedPattern.sum_map_filter_expandEntries, h.expandEntries_portEntries hedge,
    Multiset.filter_add, Multiset.filter_map, hz, add_zero, Multiset.map_map]
  change ∑ c ∈ P.bundleClasses.filter _, _ = _
  rw [show s = (P.bundleClasses.filter fun c => c ⊆ s).biUnion id from ?_, sum_biUnion ?_]
  · refine sum_congr (filter_congr fun c hc => hq c hc) fun c hc => hf c (mem_filter.1 hc).1
  · intro c hc c' hc' hne
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_filter.1 (mem_coe.1 hc)).1
    obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_filter.1 (mem_coe.1 hc')).1
    refine disjoint_left.2 fun z hz hz' => hne (ext fun u => ?_)
    simp only [id, mem_filter, mem_univ, true_and] at hz hz' ⊢
    have hxx := P.bundleSetoid.trans' hz (P.bundleSetoid.symm' hz')
    exact ⟨fun hu => P.bundleSetoid.trans' (P.bundleSetoid.symm' hxx) hu,
      fun hu => P.bundleSetoid.trans' hxx hu⟩
  · ext x
    simp only [mem_biUnion, mem_filter, id]
    refine ⟨fun hx => ?_, fun ⟨c, ⟨_, hcs⟩, hx⟩ => hcs hx⟩
    have hxc : x ∈ univ.filter fun y => P.bundleSetoid x y :=
      mem_filter.2 ⟨mem_univ _, P.bundleSetoid.refl' x⟩
    have hc : (univ.filter fun y => P.bundleSetoid x y) ∈ P.bundleClasses :=
      mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hG.closed.parallel x hx⟩, rfl⟩
    refine ⟨_, ⟨hc, (hq _ hc).1 ?_⟩, hxc⟩
    obtain ⟨y, hy, hyp, hxy⟩ := hG.covered x hx
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hyp
    have hje : m.portGaps[j]? = some (gapPair y) := by rw [List.getElem?_eq_getElem hj, e]
    simp only [q, List.any_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq,
      testBit_sum_portBits PatternedComplex.Pattern.gapPair_injective]
    exact ⟨j, ⟨hj, y, mem_filter.2 ⟨mem_univ _, hxy⟩, hje⟩, (hG.mem_group j).2 ⟨y, hy, hje⟩⟩

include hV

/-- **The Euler characteristic of the base of a group is that computed on codes.** -/
theorem baseEuler_eq_groupEuler :
    PatternedComplex.baseEuler hV = m.groupEuler M rows group := by
  have hsum : ((m.groupEntries group).map fun e => (e.1 : ℤ) * e.2.2.2).sum = P.baseEuler s := by
    rw [← hG.closed.sum_chiWeight hedge]
    exact hG.sum_groupEntries h hedge (fun v => v.2.2) _ fun c hc =>
      (PatternedComplex.Pattern.sum_chiWeight hedge hc).symm
  have hV' := hG.numCircles_vertices h hV hedge
  rw [CompressedPattern.groupEuler, hsum, hG.baseEuler_gaps, PatternedComplex.baseEuler,
    hG.numCircles_cells h hV, hG.numCircles_edges h hV]
  push_cast
  omega

omit hedge in
/-- A gap off the touched ones has no port round its edge and is as in the cut. -/
theorem old_of_not_touched {x : {x // x ∈ s}} (hx : hG.vertical x ∉ hG.touchedSet) :
    (M.kind (bundleCode (gapPair x.1)) = 1 ↔ C.kind x.1.1 = .lake) ∧
      M.mark (bundleCode (gapPair x.1)) = C.mark x.1.1 ∧
      M.mark (M.next (bundleCode (gapPair x.1))) = decide (C.kind x.1.1 = .lake) := by
  obtain ⟨h₁, h₂, h₃⟩ := hG.old x.1 x.2 fun y hy hxy hp => by
    have hsat : (hG.vertical x ∈ hG.touchedSet ↔ hG.vertical ⟨y, hy⟩ ∈ hG.touchedSet) :=
      ((circleSetoid_le (r := Setoid.ker fun z => hG.vertical z ∈ hG.touchedSet)
        (fun z => propext (hG.vertical_mem_touchedSet_iff h hV z).1.symm)
        (fun z => propext (hG.vertical_mem_touchedSet_iff h hV z).2.symm))
        ((circleSetoid_subtype_iff (a := P.flipGap) (b := P.glueIn) (a' := hG.flipStep)
          (b' := hG.glueStep) (fun _ => rfl) (fun _ => rfl) P.flipGap_flipGap P.glueIn_glueIn
          x ⟨y, hy⟩).2 hxy)).to_iff
    exact hx (hsat.2 (hG.mem_touchedSet_of_port hV ⟨y, hy⟩ hp))
  have hcode : ((0 : Fin 3), gapPair x.1) = P.code (.seg x.1) := rfl
  rw [h₁, h₂, h₃, hcode]
  refine ⟨?_, ?_, ?_⟩
  · rw [h.kindCode_code]
    show (C.kind x.1.1).code = 1 ↔ _
    cases C.kind x.1.1 <;> decide
  · rw [h.markCode_code]
    rfl
  · rw [← P.cutCode_cutEquiv, h.next_cutCode, h.markCode_cutCode,
      hG.closed.hasFullEnds _ (PatternedComplex.Pattern.mem_bundleVerticals.2 ⟨x.1, x.2, rfl⟩),
      PatternedComplex.cut_kind]
    rfl

/-- **The marks of a group are those counted on codes.** -/
theorem verticalMarks_eq_groupMarks :
    (Q.verticalMarks V : ℤ) = m.groupMarks M rows group := by
  classical
  let old : Place P.count → Prop := fun x => C.kind x.1 = .lake ∧ C.mark x.1 = true
  let new : V → Prop := fun v => Q.kind v = .lake ∧ Q.mark v = true
  have hkc : ∀ k : RegionKind, k.code = 1 ↔ k = .lake := fun k => by cases k <;> decide
  have hnew : ∀ v : V, (decide (M.kind (code v) = 1) && M.mark (code v)) = decide (new v) := by
    intro v
    rw [hG.maps.kind, hG.maps.mark, Bool.eq_iff_iff]
    simp [new, hkc]
  have hnd : (m.touched M rows group).Nodup := nodup_closeList _
  have hcount : ∀ (p : PlateCode CutCode → Bool) (r : V → Prop) [DecidablePred r],
      (∀ v : V, v ∈ hG.touchedSet → p (code v) = decide (r v)) →
      ((m.touched M rows group).filter p).length =
        (univ.filter fun v : V => v ∈ hG.touchedSet ∧ r v).card := by
    intro p r _ hp
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    rw [← card_map ⟨fun v : V => code v, fun u v e => Subtype.ext (hG.maps.injective e)⟩]
    congr 1
    ext u
    simp only [List.mem_toFinset, List.mem_filter, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hpu⟩
      obtain ⟨d, hd, rfl, -⟩ := (hG.mem_touched_iff hV).1 hu
      exact ⟨⟨d, hd⟩, ⟨hu, of_decide_eq_true ((hp ⟨d, hd⟩ hu).symm.trans hpu)⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hr⟩, rfl⟩
      exact ⟨hv, (hp v hv).trans (decide_eq_true hr)⟩
  have hall : Q.verticalMarks V = (univ.filter fun v : V => new v).card := by
    rw [PatternedComplex.verticalMarks, ← card_map (Embedding.subtype fun d => d ∈ V)]
    congr 1
    ext d
    simp [new]
    tauto
  have hsum : ((m.groupEntries group).map fun e => ((e.1 * e.2.2.1 : ℕ) : ℤ)).sum =
      ((s.filter old).card : ℤ) := by
    simp only [Nat.cast_mul]
    rw [hG.sum_groupEntries h hedge (fun v => (v.2.1 : ℤ)) (fun x => if old x then 1 else 0)
      fun c _ => by rw [Finset.sum_boole], Finset.sum_boole]
  let oldV : V → Prop := fun v => ∃ x : {x // x ∈ s}, hG.vertical x = v ∧ old x.1
  have holdV : ∀ v : V, ((code v).1.elim false fun a =>
      decide (m.kindCode a = 1) && m.markCode a) = decide (oldV v) := by
    intro v
    by_cases hv : v ∈ Set.range hG.vertical
    · obtain ⟨x, rfl⟩ := hv
      have e : oldV (hG.vertical x) ↔ old x.1 := ⟨fun ⟨y, hy, ho⟩ =>
        hG.vertical_injective hy ▸ ho, fun ho => ⟨x, rfl, ho⟩⟩
      rw [hG.code_vertical, show decide (oldV (hG.vertical x)) = decide (old x.1) from
        decide_eq_decide.2 e]
      show (decide (m.kindCode (P.code (.seg x.1)) = 1) &&
        m.markCode (P.code (.seg x.1))) = _
      rw [h.kindCode_code, h.markCode_code, Bool.eq_iff_iff]
      simp [old, hkc, PatternedComplex.Pattern.cutKind, PatternedComplex.Pattern.cutMark]
    · obtain ⟨-, b, e⟩ := hG.sideOf_spec hv
      rw [e]
      symm
      rw [show (plateVertical (hG.sideOf hv : ℕ) b).1 = none from rfl, Option.elim_none,
        decide_eq_false_iff_not]
      rintro ⟨x, hx, -⟩
      exact hv ⟨x, hx⟩
  have hrest : univ.filter (fun v : V => new v ∧ v ∉ hG.touchedSet) =
      univ.filter (fun v : V => oldV v ∧ v ∉ hG.touchedSet) := by
    refine filter_congr fun v _ => and_congr_left fun hv => ?_
    obtain ⟨x, rfl⟩ : v ∈ Set.range hG.vertical :=
      not_not.1 fun hr => hv (hG.mem_touchedSet_of_off hV hr)
    obtain ⟨hk, hm, -⟩ := hG.old_of_not_touched h hV hv
    have e := hnew (hG.vertical x)
    rw [hG.code_vertical] at e
    constructor
    · intro hn
      rw [decide_eq_true hn, Bool.and_eq_true, decide_eq_true_eq] at e
      exact ⟨x, rfl, hk.1 e.1, hm ▸ e.2⟩
    · rintro ⟨y, hy, ho⟩
      obtain rfl := hG.vertical_injective hy
      rw [decide_eq_true (hk.2 ho.1), hm, ho.2, Bool.true_and] at e
      exact of_decide_eq_true e.symm
  have hcard : (s.filter old).card = (univ.filter oldV).card := by
    refine card_bij (fun x hx => hG.vertical ⟨x, (mem_filter.1 hx).1⟩)
      (fun x hx => mem_filter.2 ⟨mem_univ _, ⟨x, _⟩, rfl, (mem_filter.1 hx).2⟩)
      (fun x hx y hy e => congrArg Subtype.val (hG.vertical_injective e))
      fun v hv => ?_
    obtain ⟨x, rfl, ho⟩ := (mem_filter.1 hv).2
    exact ⟨x.1, mem_filter.2 ⟨x.2, ho⟩, rfl⟩
  have split : ∀ r : V → Prop, ∀ [DecidablePred r], (univ.filter r).card =
      (univ.filter fun v : V => v ∈ hG.touchedSet ∧ r v).card +
        (univ.filter fun v : V => r v ∧ v ∉ hG.touchedSet).card := fun r _ => by
    rw [← card_filter_add_card_filter_not (s := univ.filter r) (fun v => v ∈ hG.touchedSet),
      filter_filter, filter_filter]
    simp only [and_comm]
  rw [CompressedPattern.groupMarks, hsum, hcount _ new fun v _ => hnew v,
    hcount _ oldV fun v _ => holdV v, hall, split new, hrest, hcard, split oldV]
  push_cast
  omega

omit hedge in
/-- **The ends of a group are full** exactly when they are so at the touched verticals. -/
theorem hasFullEnds_iff : Q.HasFullEnds V ↔ m.hasFullGroupEnds M rows group = true := by
  classical
  have hcode : ∀ d, (M.mark (M.next (code d)) == decide (M.kind (code d) = 1)) = true ↔
      Q.mark (Q.next d) = decide (Q.kind d = .lake) := by
    intro d
    rw [hG.maps.next, hG.maps.mark, hG.maps.kind, beq_iff_eq]
    cases Q.kind d <;> simp [RegionKind.code]
  simp only [CompressedPattern.hasFullGroupEnds, List.all_eq_true]
  constructor
  · intro hfull u hu
    obtain ⟨d, hd, rfl, -⟩ := (hG.mem_touched_iff hV).1 hu
    exact (hcode d).2 (hfull d hd)
  · intro hall d hd
    by_cases hT : (⟨d, hd⟩ : V) ∈ hG.touchedSet
    · exact (hcode d).1 (hall _ hT)
    · obtain ⟨x, hx⟩ : (⟨d, hd⟩ : V) ∈ Set.range hG.vertical :=
        not_not.1 fun hr => hT (hG.mem_touchedSet_of_off hV hr)
      obtain ⟨hk, -, hm⟩ := hG.old_of_not_touched h hV (hx ▸ hT)
      have e : code d = bundleCode (gapPair x.1) := by
        rw [← hG.code_vertical x, hx]
      refine (hcode d).1 ?_
      rw [e, beq_iff_eq, hm, decide_eq_decide]
      exact hk.symm

end IsGroupPart

end NormalSurfaces.Knottedness

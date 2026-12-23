/-
The records of collapsible groups pass the tests on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafBundle

/-!
# Records of collapsible groups

A component of the parallelity bundle that passes the product test is written down as a record by
its chain alone. The record stands for the same group and passes the test on codes.

## Main results

* `Pattern.IsCompressedBy.isBundledLeaf_record`: a component of the bundle passes as a leaf.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset CompressedPattern StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

/-- Darts are found again from their codes. -/
theorem dartsOf_map_cutCode (l : List (Fin (C.cut P).size)) :
    P.dartsOf (l.map P.cutCode) = l :=
  List.map_injective_iff.2 P.cutCode_injective
    (map_cutCode_dartsOf P fun a ha => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
      exact ⟨d, rfl⟩)

variable {r : (C.cut P).CapRecord} {hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)}
  {D : ((C.cut P).unglue hQ).PlateData}
  {out : List (Fin (((C.cut P).unglue hQ).plated D).size)}
  (hfor : List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) r.out out)
include hfor

/-- The regions named in an outer chain of a group are glued and four-sided. -/
theorem quad_of_isOuterChain {closed : Bool}
    (hoc : (((C.cut P).unglue hQ).plated D).IsOuterChain out closed) {o : Fin (C.cut P).size}
    (ho : o ∈ r.out) : (C.cut P).kind o = .glued ∧
      (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next o))) = o := by
  refine ⟨hQ.kind o (mem_union_left _ (List.mem_toFinset.2 (List.mem_flatMap.2
    ⟨o, ho, List.mem_cons_self⟩))), ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
  obtain ⟨ho', e⟩ := hfor.get hi (hfor.length_eq ▸ hi)
  simp only [List.get_eq_getElem] at e
  have := hoc.rim _ (List.getElem_mem (hfor.length_eq ▸ hi))
  rw [e, PlateData.plated_next_apply, PlateData.plateNext, PlateData.plated_next_apply,
    PlateData.plateNext, PlateData.plated_next_apply, PlateData.plateNext,
    PlateData.plated_next_apply, PlateData.plateNext, D.dartNumber.apply_eq_iff_eq,
    PlateData.PlateDart.old.injEq, Subtype.mk.injEq] at this
  exact this

/-- The darts named in the chain of a group have the codes of the named darts. -/
theorem map_plateCode_out {α : Type*} (code : Fin (C.cut P).size → α) :
    out.map (fun u => D.plateCode code (D.dartNumber.symm u)) =
      r.out.map fun o => ((some (code o), 0, 0) : PlateCode α) := by
  suffices key : ∀ (l : List (Fin (C.cut P).size)) (l' : List (Fin
      (((C.cut P).unglue hQ).plated D).size)),
      List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) l l' →
      l'.map (fun u => D.plateCode code (D.dartNumber.symm u)) =
        l.map fun o => ((some (code o), 0, 0) : PlateCode α) from key _ _ hfor
  intro l l' hl
  induction hl with
  | nil => rfl
  | cons hd _ ih =>
    obtain ⟨_, rfl⟩ := hd
    rw [List.map_cons, List.map_cons, ih]
    exact congrArg (List.cons · _) (congrArg (D.plateCode code) (D.dartNumber.symm_apply_apply _))

omit hfor in
/-- In one component the verticals of the bundle are those of the component. -/
theorem mem_verticals_record {V : Finset (Fin (((C.cut P).unglue hQ).plated D).size)}
    (hV : V = (D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
      (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
    {s : Finset (Place P.count)} (hclosed : P.IsBundleClosed s)
    (hD' : D.IsPlateOf ((C.cut P).productDarts (P.bundleVerticals s)) []) (d : D.kept) :
    D.dartNumber (.old d) ∈ V ↔ d.1 ∈ P.bundleVerticals s := by
  subst hV
  refine (Finset.mem_map' _).trans ((PlateData.mem_verticals_old _ _ d).trans ?_)
  suffices key : ∀ e : Fin (C.cut P).size,
      e ∈ (C.cut P).productDarts (P.bundleVerticals s) →
      (e ∈ P.bundleVerticals P.parallelGaps ↔ e ∈ P.bundleVerticals s) from
    key _ ((IsGroupChain.mem_kept_iff hD' _).1 d.2)
  intro e he
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_bundleVerticals.1 hm
    rw [hclosed.mem_productDarts_iff, Equiv.symm_apply_apply] at he
    exact mem_bundleVerticals.2 ⟨y, he, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := mem_bundleVerticals.1 hm
    exact mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 (hclosed.parallel y hy), rfl⟩

end Pattern

namespace Pattern.IsCompressedBy

variable {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
  {r : (C.cut P).CapRecord} (hmem : ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut P).glue o ∉ r.node)
  {hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts r.out)}
  {D : ((C.cut P).unglue hQ).PlateData}
  {out : List (Fin (((C.cut P).unglue hQ).plated D).size)}
  (hD : D.IsPlateOf r.node [])
  (hfor : List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) r.out out)
include h hedge hmem hD hfor

/-- The chain of a component is a chain of its group along the sheets. -/
theorem isGroupChain_record {s : Finset (Place P.count)} (hclosed : P.IsBundleClosed s)
    (hnode : r.node = (C.cut P).productDarts (P.bundleVerticals s))
    (hcore : ∀ o ∈ r.out, (C.cut P).glue o ∉
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hside : ∀ o ∈ r.out, o ∉ P.bundleVerticals P.parallelGaps) {closed : Bool}
    (hoc : (((C.cut P).unglue hQ).plated D).IsOuterChain out closed) :
    (∀ o ∈ r.out, (P.cutCode o).1 = 1) ∧ P.IsGroupChain m s r.out := by
  have hD' : D.IsPlateOf ((C.cut P).productDarts (P.bundleVerticals s)) [] := hnode ▸ hD
  have hseg : ∀ y ∈ s, cutEquiv P (.seg y) ∈ r.node := fun y hy => by
    rw [hnode, hclosed.mem_productDarts_iff, Equiv.symm_apply_apply]
    exact hy
  have hoGap : ∀ o ∈ r.out, dartGap ((cutEquiv P).symm o) ∈ s := fun o ho => by
    rw [← hclosed.mem_productDarts_iff, ← hnode]
    exact (hmem o ho).1
  have hquad := fun o (ho : o ∈ r.out) => quad_of_isOuterChain hfor hoc ho
  have hout : ∀ o ∈ r.out, m.inCore (P.cutCode o) = false := fun o ho => by
    rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not]
    exact hclosed.parallel _ (hoGap o ho)
  have hinto : ∀ o ∈ r.out, m.inCore (P.cutCode ((C.cut P).glue o)) = true := fun o ho => by
    rw [h.inCore_cutCode_iff hedge]
    have := hcore o ho
    rwa [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps] at this
  have halong : ∀ o ∈ r.out, (P.cutCode o).1 = 1 := by
    intro o ho
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective o
    rcases u with y | p | p
    · refine absurd (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 ?_, rfl⟩) (hside _ ho)
      simpa [dartGap] using hclosed.parallel _ (hoGap _ ho)
    · rw [cutCode_cutEquiv]
      rfl
    · exact absurd ((cut_kind P _).symm.trans (hquad _ ho).1) (by simp [cutKind])
  refine ⟨halong, ?_⟩
  refine ⟨hquad, hout, hinto, hclosed, fun y hy hp => by_contra fun hn => ?_⟩
  obtain ⟨-, hk, hg⟩ := (h.mem_portGaps_iff hedge y).1 hp
  have hy' : cutEquiv P (.seg y) ∈ D.kept := hD.kept_eq ▸ hseg y hy
  have := D.glue_mem _ hy' fun i => absurd i.2 (by simp [hD.sides_eq_zero])
  have e : ((C.cut P).unglue hQ).glue (cutEquiv P (.seg y)) =
      (C.cut P).glue (cutEquiv P (.seg y)) := (glue_unglue hQ _).trans (if_neg hn)
  have hm : (C.cut P).glue (cutEquiv P (.seg y)) ∈
      (C.cut P).productDarts (P.bundleVerticals s) := hD'.kept_eq ▸ e ▸ this
  rw [hclosed.mem_productDarts_iff, cut_glue, cutGlue, if_pos hk, Equiv.symm_apply_apply] at hm
  exact hg (hclosed.parallel _ hm)

open scoped Classical in
/-- **A component of the bundle that passes the product test is recorded by its chain** and
passes as a leaf. -/
theorem isBundledLeaf_record {x : Place P.count} (hx : P.IsParallelGap x)
    (hnode : r.node = (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)))
    (hcore : ∀ o ∈ r.out, (C.cut P).glue o ∉
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hside : ∀ o ∈ r.out, o ∉ P.bundleVerticals P.parallelGaps)
    (hV : (((C.cut P).unglue hQ).plated D).IsProductSet
      ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding))
    (hoc : (((C.cut P).unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)))
    (hfull : (((C.cut P).unglue hQ).plated D).HasFullEnds
      ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding))
    (heul : PatternedComplex.baseEuler hV = 1)
    (hmarks : (((C.cut P).unglue hQ).plated D).verticalMarks
      ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) =
        (![0, 4, 6] : Fin 3 → ℕ) r.lakes) :
    m.isBundledLeaf ([], r.out.map P.cutCode, r.lakes) = true ∧
      P.recordNode m ([], r.out.map P.cutCode, r.lakes) = r.node ∧
      ∀ j ∈ m.recordGroup ([], r.out.map P.cutCode, r.lakes), ∃ y,
        m.portGaps[j]? = some (gapPair y) ∧ cutEquiv P (.seg y) ∈ r.node := by
  set s := univ.filter fun y => P.bundleSetoid x y
  have hs : ∀ y, y ∈ s ↔ P.bundleSetoid x y := fun y => by simp [s]
  have hclosed : P.IsBundleClosed s := isBundleClosed_of_mem_bundleClasses
    (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  have hD' : D.IsPlateOf ((C.cut P).productDarts (P.bundleVerticals s)) [] := hnode ▸ hD
  have hseg : ∀ y ∈ s, cutEquiv P (.seg y) ∈ r.node := fun y hy => by
    rw [hnode, hclosed.mem_productDarts_iff, Equiv.symm_apply_apply]
    exact hy
  -- the chain
  have hoGap : ∀ o ∈ r.out, dartGap ((cutEquiv P).symm o) ∈ s := fun o ho => by
    rw [← hclosed.mem_productDarts_iff, ← hnode]
    exact (hmem o ho).1
  obtain ⟨halong, hc⟩ := h.isGroupChain_record hedge hmem hD hfor hclosed hnode hcore hside hoc
  obtain ⟨hquad, hout, hinto, -⟩ := id hc
  -- the ports
  have hne : r.out.map P.cutCode ≠ [] := fun e => hoc.ne_nil (List.length_eq_zero_iff.1
    (hfor.length_eq.symm.trans (List.length_eq_zero_iff.2 (List.map_eq_nil_iff.1 e))))
  set seeds := (r.out.map P.cutCode).map m.portAt
  have hport : ∀ o ∈ r.out,
      m.portGaps[m.portAt (P.cutCode o)]? = some (gapPair (dartGap ((cutEquiv P).symm o))) :=
    fun o ho => by
    have := h.exists_port hedge (hquad o ho).1 (hout o ho)
      (by rw [h.glueCode_cutCode]; exact hinto o ho)
    rwa [CompressedPattern.portOf, if_neg (by rw [halong o ho]; decide)] at this
  have hseeds : ∀ j ∈ seeds, ∃ y, P.bundleSetoid x y ∧ m.portGaps[j]? = some (gapPair y) := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    exact ⟨_, (hs _).1 (hoGap o ho), hport o ho⟩
  have hne' : seeds ≠ [] := fun e => hne (List.map_eq_nil_iff.1 e)
  have hgroup := h.mem_portGroup_iff hedge hne' hseeds
  have hgaps : P.groupGaps m (m.portGroup seeds) = s :=
    h.groupGaps_portGroup hedge hne' hseeds hs
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · -- the part on codes
    set V := (D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
      (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding
    have hV' := fun d : D.kept => mem_verticals_record (V := V) rfl hclosed hD' d
    have hM := IsGroupChain.isMapsOf hD' h (r := r.out.map P.cutCode) rfl
    have hG := IsGroupChain.isGroupPart hD' h hedge hV' hc (r := r.out.map P.cutCode) rfl
      (group := m.portGroup seeds) (fun j => by simp only [hgroup, hs]) fun y hy => by
        obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
        exact ⟨_, hoGap o ho', List.mem_of_getElem? (hport o ho'),
          P.bundleSetoid.trans' (P.bundleSetoid.symm' ((hs y).1 hy)) ((hs _).1 (hoGap o ho'))⟩
    have hchain := (hM.isChain_iff (IsGroupChain.exists_edgeList hD' h)).2 hoc
    rw [map_plateCode_out hfor] at hchain
    have hm := hG.verticalMarks_eq_groupMarks h hV hedge
    rw [hmarks] at hm
    simp only [CompressedPattern.isBundledLeaf, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨?_, fun j hj => ?_⟩, ?_⟩, (hG.hasFullEnds_iff h hV).1 hfull⟩,
      (hG.baseEuler_eq_groupEuler h hV hedge).symm.trans heul⟩, hm.symm.trans ?_⟩
    · intro a ha
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
      simp only [CompressedPattern.isInGroup, hout o ho, halong o ho, Bool.not_false,
        Bool.true_and, decide_true, decide_eq_true_eq, h.glueCode_cutCode, hinto o ho,
        (C.cut P).glue_glue, and_true]
      refine ⟨⟨subset_iterate_growList _ _ (List.mem_map_of_mem (List.mem_map_of_mem ho)), ?_⟩, ?_⟩
      · exact (h.kindCode_cutCode_eq_zero_iff o).2 (hquad o ho).1
      · exact (h.isQuad_cutCode_iff o).2 (hquad o ho).2
    · obtain ⟨y, hy, hjy⟩ := (hgroup j).1 hj
      rw [hjy, Option.elim_some, show ((0 : Fin 3), gapPair y) = P.code (.seg y) from rfl,
        ← P.cutCode_cutEquiv]
      show m.inChain (r.out.map P.cutCode) _ = true
      rw [h.inChain_cutCode, decide_eq_true_eq]
      exact hc.port y ((hs y).2 hy) (List.mem_of_getElem? hjy)
    · show CodeMaps.isChain _ _ ((r.out.map P.cutCode).map _) _ = true
      rw [List.map_map]
      exact hchain
    · show _ = (![0, 4, 6] : Fin 3 → ℤ) r.lakes
      generalize r.lakes = k
      fin_cases k <;> rfl
  · rw [recordNode, if_pos (show CompressedPattern.PurgeRecord.isBundled
      ([], r.out.map P.cutCode, r.lakes) = true from rfl), hnode]
    exact congrArg (fun t => (C.cut P).productDarts (P.bundleVerticals t)) hgaps
  · obtain ⟨y, hy, hjy⟩ := (hgroup j).1 hj
    exact ⟨y, hjy, hseg y ((hs y).2 hy)⟩

end Pattern.IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex

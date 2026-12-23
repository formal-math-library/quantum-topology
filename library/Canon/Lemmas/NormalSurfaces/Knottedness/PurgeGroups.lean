/-
The groups of a purge given on codes, as sets of darts of the cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PortEntries
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTable

/-!
# The groups of a purge from codes

A record of a group outside the parallelity bundle lists its darts. One inside stands for the cells
over the components of the bundle at its ports. So the records describe collapsed groups of the cut,
and whether a dart of the core or a glued dart at a port is outside all of them is read from codes.

## Main definitions

* `PatternedComplex.Pattern.dartsOf`: the darts with listed codes.
* `PatternedComplex.Pattern.groupGaps`: the gaps of the components at listed ports.
* `PatternedComplex.Pattern.capRecords`: the groups of the records.

## Main results

* `IsCompressedBy.mem_groupGaps_portGroup_iff`: a component is in a group by any of its ports.
* `IsCompressedBy.exists_port`: the port at a glued dart beside the core.
* `IsCompressedBy.isKeptDart_cutCode_iff`: the kept darts on codes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Finset CompressedPattern

variable {C : PatternedComplex} (P : C.Pattern)

open scoped Classical in
/-- The darts with the listed codes, in their order. -/
noncomputable def dartsOf (l : List CutCode) : List (Fin (C.cut P).size) :=
  l.filterMap fun a => if h : ∃ d, P.cutCode d = a then some h.choose else none

open scoped Classical in
/-- The gaps of the components of the bundle that hold listed ports. -/
noncomputable def groupGaps (m : CompressedPattern) (group : List ℕ) : Finset (Place P.count) :=
  univ.filter fun x => ∃ y, P.bundleSetoid y x ∧ P.IsParallelGap y ∧
    ∃ j ∈ group, m.portGaps[j]? = some (gapPair y)

/-- The darts of a group: those listed, or the cells over the components at its ports. -/
noncomputable def recordNode (m : CompressedPattern) (r : PurgeRecord) :
    Finset (Fin (C.cut P).size) :=
  if r.isBundled then
    (C.cut P).productDarts (P.bundleVerticals (P.groupGaps m (m.recordGroup r)))
  else (P.dartsOf r.node).toFinset

/-- The groups of the records. -/
noncomputable def capRecords (m : CompressedPattern) (rs : List PurgeRecord) :
    List (C.cut P).CapRecord :=
  rs.map fun r => ⟨P.recordNode m r, P.dartsOf r.out, r.lakes⟩

/-- The darts with listed codes are those whose codes are listed. -/
theorem mem_dartsOf {l : List CutCode} {d : Fin (C.cut P).size} :
    d ∈ P.dartsOf l ↔ P.cutCode d ∈ l := by
  classical
  simp only [dartsOf, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩
    split_ifs at e with hd
    obtain rfl := Option.some.inj e
    rwa [hd.choose_spec]
  · intro hd
    refine ⟨_, hd, ?_⟩
    rw [dif_pos ⟨d, rfl⟩]
    exact congrArg some (P.cutCode_injective (Exists.choose_spec (p := fun e =>
      P.cutCode e = P.cutCode d) ⟨d, rfl⟩))

/-- When all listed codes are of darts, their darts have exactly these codes. -/
theorem map_cutCode_dartsOf {l : List CutCode} (hl : ∀ a ∈ l, ∃ d, P.cutCode d = a) :
    (P.dartsOf l).map P.cutCode = l := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨d, hd⟩ := hl a List.mem_cons_self
    rw [dartsOf, List.filterMap_cons, dif_pos ⟨d, hd⟩, List.map_cons,
      Exists.choose_spec (p := fun e => P.cutCode e = a) ⟨d, hd⟩]
    exact congrArg _ (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))

variable {P} {m : CompressedPattern}

/-- The gaps of a group are closed under the steps of the bundle. -/
theorem isBundleClosed_groupGaps (group : List ℕ) :
    P.IsBundleClosed (P.groupGaps m group) := by
  classical
  refine ⟨fun x hx => ?_, fun x hx y hxy => ?_⟩ <;>
    obtain ⟨z, hzx, hz, hj⟩ := (mem_filter.1 hx).2
  · rcases bundleSetoid_eq_or hzx with rfl | e
    exacts [hz, e.2]
  · exact mem_filter.2 ⟨mem_univ _, z,
      P.bundleSetoid.trans' hzx (Relation.EqvGen.rel _ _ hxy), hz, hj⟩

namespace IsCompressedBy

variable (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- Ports joined to the listed ones are in the group. -/
theorem mem_portGroup_of_bundleSetoid {seeds : List ℕ}
    (hseeds : ∀ s ∈ seeds, s ≤ m.portGaps.length) {j k : ℕ} {x y : Place P.count}
    (hj : m.portGaps[j]? = some (gapPair x)) (hk : m.portGaps[k]? = some (gapPair y))
    (hxy : P.bundleSetoid x y) (hmem : j ∈ m.portGroup seeds) :
    k ∈ m.portGroup seeds := by
  obtain ⟨e, he, hje, hke⟩ := (h.exists_mem_entryPorts_iff hedge hj hk).2 hxy
  set succs : ℕ → List ℕ := fun j =>
    ((m.portEntries.map m.entryPorts).filter fun l => decide (j ∈ l)).flatten with hsuccs
  have hclosed : isClosedUnder succs (closeList succs (m.portGaps.length + 1) seeds) = true := by
    refine isClosedUnder_closeList fun L hL hLr => ?_
    have hsub : L ⊆ List.range (m.portGaps.length + 1) := fun b hb => by
      obtain ⟨a, ha, hr⟩ := hLr b hb
      rw [List.mem_range, Nat.lt_succ_iff]
      cases hr with
      | refl => exact hseeds b ha
      | tail _ hstep =>
        simp only [hsuccs, List.mem_flatten, List.mem_filter, List.mem_map] at hstep
        obtain ⟨l, ⟨⟨e, -, rfl⟩, -⟩, hl⟩ := hstep
        exact (List.mem_range.1 (List.mem_filter.1 hl).1).le
    simpa using (hL.subperm hsub).length_le
  refine isClosedUnder_iff.1 hclosed j hmem k (List.mem_flatten.2
    ⟨m.entryPorts e, List.mem_filter.2 ⟨List.mem_map.2 ⟨e, he, rfl⟩, by simpa using hje⟩, hke⟩)

/-- **A component of the bundle is in a group by any of its ports.** -/
theorem mem_groupGaps_portGroup_iff {seeds : List ℕ}
    (hseeds : ∀ s ∈ seeds, s ≤ m.portGaps.length) {j : ℕ} {x : Place P.count}
    (hj : m.portGaps[j]? = some (gapPair x)) :
    x ∈ P.groupGaps m (m.portGroup seeds) ↔ j ∈ m.portGroup seeds := by
  classical
  constructor
  · intro hx
    obtain ⟨y, hyx, -, k, hk, hky⟩ := (mem_filter.1 hx).2
    exact h.mem_portGroup_of_bundleSetoid hedge hseeds hky hj hyx hk
  · intro hx
    obtain ⟨x', hx', hpar⟩ := h.exists_of_mem_portGaps hedge (List.mem_of_getElem? hj)
    obtain rfl : x' = x := gapPair_injective hx'
    exact mem_filter.2 ⟨mem_univ _, x', P.bundleSetoid.refl' _, hpar, j, hx, hj⟩

/-- **The port of a glued dart outside the core that is glued into it.** -/
theorem exists_port {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .glued)
    (hout : m.inCore (P.cutCode d) = false)
    (hglue : m.inCore (m.glueCode (P.cutCode d)) = true) :
    m.portGaps[m.portOf (P.cutCode d)]? =
      some (gapPair (dartGap ((cutEquiv P).symm d))) := by
  rw [h.glueCode_cutCode, h.inCore_cutCode_iff hedge] at hglue
  rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not] at hout
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_kind] at hk
  rw [cut_glue, Equiv.symm_apply_apply] at hglue
  rw [Equiv.symm_apply_apply] at hout ⊢
  rw [cutCode_cutEquiv]
  have hport : ∀ g ∈ m.portGaps, m.portGaps[m.portGaps.idxOf g]? = some g := fun g hg =>
    (List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hg)).trans
      (congrArg some (List.getElem_idxOf _))
  rcases u with x | p | p
  · rw [cutKind] at hk
    refine hport _ ((h.mem_portGaps_iff hedge x).2 ⟨hout, hk, ?_⟩)
    simp only [cutGlue, hk, ↓reduceIte, dartGap] at hglue
    exact hglue
  · rw [cutKind] at hk
    set q := P.arc p with hq
    have hkq : C.kind q.1 = .glued := (P.kind_arc p).trans hk
    have hmem : gapPair q.place ∈ m.portGaps := by
      refine (h.mem_portGaps_iff hedge _).2 ⟨hout, hkq, fun hpar => hglue ?_⟩
      simp only [cutGlue, hk, ↓reduceIte, dartGap]
      have e : P.gapBefore (P.gluePoint q) = P.glueGap q.place := by
        refine Place.ext_val (by simp [gapBefore, Point.place, Pattern.glueGap, reverseGap]) ?_
        have := q.2.2
        simp only [gapBefore, Fin.val_castSucc, Pattern.glueGap, reverseGap, Point.place,
          Fin.val_succ, P.val_gluePoint hkq]
        omega
      rw [← stripMate_eq e]
      exact hpar.stripMate
    have e : m.portOf (P.code (.along p)) = m.portGaps.idxOf (gapPair q.place) := by
      rw [CompressedPattern.portOf, if_neg (show (P.code (.along p)).1 ≠ 0 by simp [code]),
        CompressedPattern.portAt]
      show m.portGaps.idxOf (m.cutMaps.next (P.code (.along p))).2 = _
      rw [← cutCode_cutEquiv, h.next_cutCode, cut_next, cutCode_cutEquiv]
      rfl
    rw [e]
    exact hport _ hmem
  · simp [cutKind] at hk

/-- Whether a glued dart at a port is in the cells of a group is read by its port. -/
theorem mem_productDarts_groupGaps_iff {seeds : List ℕ}
    (hseeds : ∀ s ∈ seeds, s ≤ m.portGaps.length) {d : Fin (C.cut P).size}
    (hk : (C.cut P).kind d = .glued) (hout : m.inCore (P.cutCode d) = false)
    (hglue : m.inCore (m.glueCode (P.cutCode d)) = true) :
    d ∈ (C.cut P).productDarts (P.bundleVerticals (P.groupGaps m (m.portGroup seeds))) ↔
      m.portOf (P.cutCode d) ∈ m.portGroup seeds := by
  rw [(isBundleClosed_groupGaps _).mem_productDarts_iff,
    h.mem_groupGaps_portGroup_iff hedge hseeds (h.exists_port hedge hk hout hglue)]

/-- The cells of the components at ports are outside the core. -/
theorem inCore_eq_false_of_mem_groupGaps {group : List ℕ} {d : Fin (C.cut P).size}
    (hd : d ∈ (C.cut P).productDarts (P.bundleVerticals (P.groupGaps m group))) :
    m.inCore (P.cutCode d) = false := by
  rw [(isBundleClosed_groupGaps _).mem_productDarts_iff] at hd
  rw [Bool.eq_false_iff, ne_eq, h.inCore_cutCode_iff hedge, not_not]
  exact (isBundleClosed_groupGaps _).parallel _ hd

/-- **The darts outside all groups on codes**, for darts of the core and glued darts at ports. -/
theorem isKeptDart_cutCode_iff {rs : List PurgeRecord}
    (hnode : ∀ s ∈ rs, ∀ a ∈ s.node, m.inCore a = true) {d : Fin (C.cut P).size}
    (hd : m.inCore (P.cutCode d) = true ∨
      ((C.cut P).kind d = .glued ∧ m.inCore (m.glueCode (P.cutCode d)) = true)) :
    m.isKeptDart rs (P.cutCode d) = true ↔ d ∈ (C.cut P).keptDarts (P.capRecords m rs) := by
  classical
  have hkept : d ∈ (C.cut P).keptDarts (P.capRecords m rs) ↔
      ∀ s ∈ rs, d ∉ P.recordNode m s := by
    simp only [keptDarts, capRecords, mem_filter, mem_univ, true_and, List.forall_mem_map]
  have hseeds : ∀ r : PurgeRecord, ∀ s ∈ r.out.map m.portAt, s ≤ m.portGaps.length := by
    intro r s hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
    exact List.idxOf_le_length
  have hlisted : ∀ (s : PurgeRecord), s.isBundled = true → P.cutCode d ∉ s.node := fun s hs => by
    simp only [PurgeRecord.isBundled, List.isEmpty_iff] at hs
    simp [hs]
  rw [hkept, CompressedPattern.isKeptDart]
  by_cases hc : m.inCore (P.cutCode d) = true
  · rw [if_pos hc, List.all_eq_true]
    refine forall₂_congr fun s hs => ?_
    rw [recordNode, Bool.not_eq_true', decide_eq_false_iff_not]
    split_ifs with hb
    · exact iff_of_true (hlisted s hb) fun hm =>
        absurd hc (by simp [h.inCore_eq_false_of_mem_groupGaps hedge hm])
    · rw [List.mem_toFinset, mem_dartsOf]
  · obtain ⟨hk, hg⟩ := hd.resolve_left hc
    rw [if_neg hc]
    rw [Bool.not_eq_true] at hc
    simp only [CompressedPattern.isKeptPort, List.all_eq_true]
    refine forall₂_congr fun s hs => ?_
    rw [recordNode]
    split_ifs with hb
    · rw [CompressedPattern.recordGroup,
        h.mem_productDarts_groupGaps_iff hedge (hseeds _) hk hc hg]
      simp [hb]
    · simp only [List.mem_toFinset, mem_dartsOf, hb, Bool.not_false, Bool.true_or, true_iff]
      intro hm
      rw [hnode s hs _ hm] at hc
      cases hc

end IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

/-
The groups of tested records may be collapsed.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.NodeTable
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.RestTable

/-!
# Groups of records outside the bundle

A record outside the bundle lists darts of the core. If it passes its test then,
with its chain unglued and the plates of the groups inside it set in, it is a cap, as the table of
its cells shows.

## Main results

* `PatternedComplex.exists_plateData_nil`: a closed set of darts as plate data without plates.
* `IsCompressedBy.exists_out_of_isLeafRecord`: the chains of tested records.
* `IsCompressedBy.exists_node_isCap`: a tested record of the core makes a cap with the plates of
  the groups inside it.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset CompressedPattern

variable {C : PatternedComplex}

/-- A closed set of darts gives plate data without plates. -/
theorem exists_plateData_nil {S : Finset (Fin C.size)} (hr : ∀ d ∈ S, C.rot d ∈ S)
    (hf : ∀ d ∈ S, C.flip d ∈ S) (hg : ∀ d ∈ S, C.glue d ∈ S) :
    ∃ D : C.PlateData, D.IsPlateOf S [] :=
  ⟨{  kept := S
      sides := 0
      succ := Equiv.refl _
      side := fun i => i.elim0
      line := fun i => i.elim0
      rot_mem := hr
      flip_mem := hf
      rim := fun i => i.elim0
      corner_injective := fun x => x.1.elim0
      side_mem := fun i => i.elim0
      side_glued := fun i => i.elim0
      glue_mem := fun d hd _ => hg d hd
      glue_side_not_mem := fun i => i.elim0
      mark_side := fun i => i.elim0
      line_spec := fun i => i.elim0 }, rfl, rfl⟩

namespace PlateData

variable {D : C.PlateData} {S : Finset (Fin C.size)}

/-- Without plates there are no sides. -/
theorem IsPlateOf.sides_eq_zero (hD : D.IsPlateOf S []) : D.sides = 0 := by
  simpa [plateRows] using congrArg List.length hD.rows_eq

/-- Without plates all darts are kept ones. -/
theorem IsPlateOf.exists_old (hD : D.IsPlateOf S []) (u : D.PlateDart) : ∃ d, u = .old d := by
  rcases u with d | ⟨i, _⟩ | ⟨i, _⟩
  · exact ⟨d, rfl⟩
  all_goals exact absurd i.2 (by simp [hD.sides_eq_zero])

/-- The verticals without plates are the kept ones. -/
theorem mem_verticals_old (V P : Finset (Fin C.size)) (d : D.kept) :
    PlateDart.old d ∈ D.verticals V P ↔ d.1 ∈ V := by
  simp [verticals]

end PlateData

/-- The darts of tested groups of the core are in the core. -/
theorem _root_.NormalSurfaces.Knottedness.CompressedPattern.inCore_of_mem_node
    {m : CompressedPattern} {rs : List PurgeRecord} {r : PurgeRecord}
    (hr : m.isLeafRecord rs r = true) {a : CutCode} (ha : a ∈ r.node) : m.inCore a = true := by
  rw [CompressedPattern.isLeafRecord] at hr
  split_ifs at hr with hb
  · simp [PurgeRecord.isBundled] at hb
    simp [hb] at ha
  · simp only [Bool.and_eq_true, CompressedPattern.isNode, List.all_eq_true] at hr
    exact hr.1.1.1.1.2 a ha

namespace Pattern.IsCompressedBy

variable {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- **The chain of a tested record** consists of glued four-sided regions of its group, glued to
regions outside it. -/
theorem exists_out_of_isLeafRecord {rs : List PurgeRecord} {r : PurgeRecord}
    (hr : m.isLeafRecord rs r = true) {o : CutCode} (ho : o ∈ r.out) :
    ∃ d, P.cutCode d = o ∧ (C.cut P).kind d = .glued ∧
      (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next d))) = d ∧
      d ∈ P.recordNode m r ∧ (C.cut P).glue d ∉ P.recordNode m r ∧
      (m.inCore o = true ∨ m.inCore (m.glueCode o) = true) := by
  rw [CompressedPattern.isLeafRecord] at hr
  split_ifs at hr with hb
  · simp only [CompressedPattern.isBundledLeaf, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨hin, hk⟩, hq⟩, hg⟩, hgg⟩ := hr.1.1.1.1.1 o ho
    obtain ⟨e, he⟩ := h.exists_cutCode_of_inCore hedge hg
    have hd : P.cutCode ((C.cut P).glue e) = o := by rw [← h.glueCode_cutCode, he, hgg]
    simp only [CompressedPattern.isInGroup, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hin
    obtain ⟨⟨hout, h1⟩, hmem⟩ := hin
    refine ⟨_, hd, ?_, ?_, ?_, ?_, .inr hg⟩
    · rwa [← h.kindCode_cutCode_eq_zero_iff, hd]
    · rw [← h.isQuad_cutCode_iff, hd]
      exact hq
    · have hseeds : ∀ s ∈ r.out.map m.portAt, s ≤ m.portGaps.length := fun s hs => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
        exact List.idxOf_le_length
      have hkd : (C.cut P).kind ((C.cut P).glue e) = .glued :=
        (h.kindCode_cutCode_eq_zero_iff _).1 (hd.symm ▸ hk)
      rw [recordNode, if_pos hb, CompressedPattern.recordGroup,
        h.mem_productDarts_groupGaps_iff hedge hseeds hkd (hd.symm ▸ hout) (hd.symm ▸ hg)]
      rw [hd, CompressedPattern.portOf, if_neg (by rw [h1]; decide)]
      exact hmem
    · intro hm
      rw [recordNode, if_pos hb] at hm
      have := h.inCore_eq_false_of_mem_groupGaps hedge hm
      rw [(C.cut P).glue_glue, he] at this
      exact absurd (hg.symm.trans this) (by decide)
  · simp only [Bool.and_eq_true, CompressedPattern.isNode, List.all_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hr
    obtain ⟨⟨⟨hin, hk⟩, hq⟩, hg⟩ := hr.1.1.1.2 o ho
    obtain ⟨d, hd⟩ := h.exists_cutCode_of_inCore hedge (hr.1.1.1.1.2 o hin)
    refine ⟨d, hd, ?_, ?_, ?_, ?_, .inl (hr.1.1.1.1.2 o hin)⟩
    · rwa [← h.kindCode_cutCode_eq_zero_iff, hd]
    · rw [← h.isQuad_cutCode_iff, hd]
      exact hq
    · rw [recordNode, if_neg hb, List.mem_toFinset, mem_dartsOf, hd]
      exact hin
    · rw [recordNode, if_neg hb, List.mem_toFinset, mem_dartsOf, ← h.glueCode_cutCode, hd]
      exact hg

/-- The chain of a tested record has the listed codes. -/
theorem map_cutCode_out {rs : List PurgeRecord} {r : PurgeRecord}
    (hr : m.isLeafRecord rs r = true) : (P.dartsOf r.out).map P.cutCode = r.out :=
  P.map_cutCode_dartsOf fun o ho => by
    obtain ⟨d, hd, -⟩ := h.exists_out_of_isLeafRecord hedge hr ho
    exact ⟨d, hd⟩

/-- **A tested record of the core makes a cap**, with the plates of the groups inside it. -/
theorem exists_node_isCap {rs : List PurgeRecord} {r : PurgeRecord} (hb : r.isBundled = false)
    (hr : m.isLeafRecord rs r = true)
    (hleaf : ∀ s ∈ m.innerRecords rs r, m.isLeafRecord rs s = true) :
    ∃ (hQ : (C.cut P).IsUngluable ((C.cut P).chainDarts (P.dartsOf r.out)))
      (D : ((C.cut P).unglue hQ).PlateData) (out : List _),
      D.IsPlateOf (P.recordNode m r)
        ((C.cut P).receivedPlates (P.capRecords m (m.innerRecords rs r))) ∧
      List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) (P.dartsOf r.out) out ∧
      (((C.cut P).unglue hQ).plated D).IsCap out r.lakes := by
  classical
  have hout := h.map_cutCode_out hedge hr
  rw [CompressedPattern.isLeafRecord, hb, if_neg (by decide), Bool.and_eq_true] at hr
  obtain ⟨hn, hcap⟩ := hr
  have hnode : ∀ d, d ∈ P.recordNode m r ↔ P.cutCode d ∈ r.node := fun d => by
    rw [recordNode, hb, if_neg (by decide), List.mem_toFinset, mem_dartsOf]
  have hinner : (P.capRecords m (m.innerRecords rs r)).map
      (fun s => (s.out.map P.cutCode, s.lakes)) =
      (m.innerRecords rs r).map fun s => (s.out, s.lakes) := by
    rw [capRecords, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply, h.map_cutCode_out hedge (hleaf s hs)]
  obtain ⟨hQ, D, out, C₀, e, hD, hfor, he, htable, hplace, hchain⟩ :=
    h.exists_node hn (r' := ⟨P.recordNode m r, P.dartsOf r.out, r.lakes⟩) hinner hnode hout hedge
  refine ⟨hQ, D, out, hD, hfor, ?_⟩
  have houts : (out.map e).map Fin.val = m.nodeChain (m.innerRecords rs r) r := by
    rw [List.map_map, ← hchain]
    rfl
  rw [← htable, ← houts, isCap_table] at hcap
  simpa [List.map_map, Function.comp_def] using he.symm.isCap hcap

end Pattern.IsCompressedBy

end NormalSurfaces.Knottedness.PatternedComplex

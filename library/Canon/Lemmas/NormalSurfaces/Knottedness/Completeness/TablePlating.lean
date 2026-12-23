/-
The plates of a purge pass their test on codes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundlePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.TopPlates

/-!
# The plates of a purge on codes

When records describe the groups of plate data of a cut, each plate glued to the core or into one
component of the bundle, the rows of the records pass the test of plates and the codes of the
darts that stay have no repetitions.

## Main results

* `Pattern.IsCompressedBy.isTopPlating_of_plateData`: the test of plates passes.
* `Pattern.IsCompressedBy.nodup_restCodes`: the darts that stay are listed once.
-/

namespace NormalSurfaces.Knottedness

/-- The darts of listed plates are listed once. -/
theorem nodup_plateDartCodes {α : Type*} {l : List ℕ} (hl : l.Nodup) :
    (plateDartCodes l : List (PlateCode α)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange 6).map fun a b e => by
    simpa using e, hl.imp fun hij a ha hb => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k', -, e⟩ := List.mem_map.1 hb
  simp only [Prod.mk.injEq, true_and] at e
  exact hij e.1.symm

namespace PatternedComplex

open Finset

namespace PlateData

variable {C : PatternedComplex} (D : C.PlateData)

/-- The darts of the regions at sides, listed by the sides, are the corners, each once. -/
theorem corners_list :
    (((List.finRange D.sides).filterMap D.side).flatMap fun d =>
      [d, C.next d, C.next (C.next d), C.next (C.next (C.next d))]).Nodup ∧
    ∀ c, c ∈ ((List.finRange D.sides).filterMap D.side).flatMap (fun d =>
      [d, C.next d, C.next (C.next d), C.next (C.next (C.next d))]) ↔ ∃ x, D.IsCorner x c := by
  have hquad : ∀ d, [d, C.next d, C.next (C.next d), C.next (C.next (C.next d))] =
      (List.finRange 4).map fun j : Fin 4 => C.next^[(j : ℕ)] d := fun d => rfl
  refine ⟨List.nodup_flatMap.2 ⟨fun d hd => ?_, ?_⟩, fun c => ?_⟩
  · obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hd
    rw [hquad]
    exact (List.nodup_finRange 4).map fun j k e =>
      congrArg Prod.snd (D.corner_injective (i, j) (i, k) d d hi hi e)
  · refine List.pairwise_filterMap.2 ((List.nodup_finRange _).imp
      fun {i k} hne d hd e he c h₁ h₂ => ?_)
    dsimp only at h₁ h₂
    rw [hquad, List.mem_map] at h₁ h₂
    obtain ⟨j, -, rfl⟩ := h₁
    obtain ⟨l, -, hl⟩ := h₂
    exact hne (congrArg Prod.fst (D.corner_injective (i, j) (k, l) d e hd he hl.symm))
  · simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and, hquad,
      List.mem_map, IsCorner, Prod.exists]
    exact ⟨fun ⟨d, ⟨i, hi⟩, j, hj⟩ => ⟨i, j, d, hi, hj⟩,
      fun ⟨i, j, d, hi, hj⟩ => ⟨d, ⟨i, hi⟩, j, hj⟩⟩

end PlateData

namespace Pattern.IsCompressedBy

open CompressedPattern

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- The regions round a glued region with a side in the core have sides in the core. -/
theorem inCore_iterate_next {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .glued)
    (hd : m.inCore (P.cutCode d) = true ∨ m.inCore (P.cutCode ((C.cut P).glue d)) = true) (n : ℕ) :
    m.inCore (P.cutCode ((C.cut P).next^[n] d)) = true ∨
      m.inCore (P.cutCode ((C.cut P).glue ((C.cut P).next^[n] d))) = true := by
  have hstep : ∀ e, (C.cut P).kind e = .glued →
      (m.inCore (P.cutCode e) = true ∨ m.inCore (P.cutCode ((C.cut P).glue e)) = true) →
      m.inCore (P.cutCode ((C.cut P).next e)) = true ∨
        m.inCore (P.cutCode ((C.cut P).glue ((C.cut P).next e))) = true := fun e hk he =>
    he.imp ((h.inCore_cell_iff hedge e).2.2).2 fun he => by
      rw [← (h.inCore_cell_iff hedge _).2.2, show (C.cut P).next ((C.cut P).glue
        ((C.cut P).next e)) = (C.cut P).glue e from (C.cut P).next_glue_next e hk]
      exact he
  suffices key : ∀ n : ℕ, (C.cut P).kind ((C.cut P).next^[n] d) = .glued ∧
      (m.inCore (P.cutCode ((C.cut P).next^[n] d)) = true ∨
        m.inCore (P.cutCode ((C.cut P).glue ((C.cut P).next^[n] d))) = true) from (key n).2
  clear n
  intro n
  induction n with
  | zero => exact ⟨hk, hd⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨((C.cut P).kind_next _).trans ih.1, hstep _ ih.1 ih.2⟩

/-- **The darts that stay are listed once.** -/
theorem nodup_restCodes (rs : List PurgeRecord) : (m.restCodes rs).Nodup := by
  refine List.nodup_append.2 ⟨((h.nodup_coreCodes hedge).filter _).map fun a b e => by
    simpa using e, nodup_plateDartCodes (List.nodup_range.filter _), fun a ha b hb e => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
  simp [plateDartCodes, ← e] at hb

variable {rs : List PurgeRecord} {D : (C.cut P).PlateData}
  (hrows : m.topRows rs =
    List.ofFn fun i => ((D.side i).map P.cutCode, (D.succ i : ℕ), D.line i))
  (hD : D.kept = (C.cut P).keptDarts (P.capRecords m rs))
  (hnode : ∀ s ∈ rs, ∀ a ∈ s.node, m.inCore a = true)
  (hrec : P.HasBundlePlates D)
include hrows hD hnode hrec

/-- **Plates glued to the core or out of the bundle pass the test of plates.** -/
theorem isTopPlating_of_plateData : m.isTopPlating rs = true := by
  classical
  have hM := h.isMapsOf_cutMaps
  obtain ⟨hnd, hmem⟩ := D.corners_list
  have hkept : ∀ d, m.inCore (P.cutCode d) = true ∨
      ((C.cut P).kind d = .glued ∧ m.inCore (P.cutCode ((C.cut P).glue d)) = true) →
      (m.isKeptDart rs (P.cutCode d) = true ↔ d ∈ D.kept) := fun d hd => by
    rw [hD]
    exact h.isKeptDart_cutCode_iff hedge hnode (by rwa [h.glueCode_cutCode])
  have hfst : (m.topRows rs).filterMap Prod.fst =
      ((List.finRange D.sides).filterMap D.side).map P.cutCode := by
    rw [hrows, List.ofFn_eq_map, List.filterMap_map, List.map_filterMap]
    rfl
  have hcorners : m.cutMaps.corners (m.topRows rs) =
      ((((List.finRange D.sides).filterMap D.side).flatMap fun d =>
        [d, (C.cut P).next d, (C.cut P).next ((C.cut P).next d),
          (C.cut P).next ((C.cut P).next ((C.cut P).next d))]).map P.cutCode) := by
    rw [CodeMaps.corners_eq, hfst, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun d _ => hM.quad d
  -- a region at a side of a plate or the one glued to it is in the core
  have hcore : ∀ i e, D.side i = some e → m.inCore (P.cutCode e) = true ∨
      ((C.cut P).kind e = .glued ∧ m.inCore (P.cutCode ((C.cut P).glue e)) = true) :=
    fun i e he => by
    have hiff : ∀ a, a ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ↔
        m.inCore (P.cutCode a) = true := fun a => by
      rw [h.inCore_cutCode_iff hedge, isBundleClosed_parallelGaps.mem_productDarts_iff,
        mem_parallelGaps]
    by_cases hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
    · exact .inr ⟨D.side_glued i e he, (hiff _).1 (hrec.receiver he hm).2⟩
    · exact .inl ((hiff e).1 hm)
  have hcornerCore : ∀ x c, D.IsCorner x c → m.inCore (P.cutCode c) = true ∨
      m.inCore (P.cutCode ((C.cut P).glue c)) = true := by
    rintro ⟨i, j⟩ c ⟨d, hd, rfl⟩
    exact h.inCore_iterate_next hedge (D.side_glued i d hd)
      ((hcore i d hd).imp_right fun hg => hg.2) _
  have hclosed : ∀ d ∈ D.kept,
      (C.cut P).glue d ∈ D.kept ∨ P.cutCode d ∈ m.cutMaps.corners (m.topRows rs) := by
    intro d hd
    by_cases hc : ∃ x, D.IsCorner x d
    · exact .inr (hcorners ▸ List.mem_map_of_mem ((hmem d).2 hc))
    · exact .inl (D.glue_mem d hd fun i e j he hje => hc ⟨(i, j), e, he, hje⟩)
  simp only [CompressedPattern.isTopPlating, CodeMaps.isPlating, CodeMaps.isClosedOn,
    Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.mem_filter, or_assoc]
  refine ⟨⟨⟨⟨?_, fun a ha => ?_⟩, fun a ha => ?_⟩, fun a ha => ?_⟩, fun g hg => ?_⟩
  · rw [hcorners]
    exact hnd.map P.cutCode_injective
  · rw [hfst, List.mem_map] at ha
    obtain ⟨d, hd, rfl⟩ := ha
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hd
    exact ⟨⟨(h.isQuad_cutCode_iff d).2 (D.rim i d hi),
      (h.kindCode_cutCode_eq_zero_iff d).2 (D.side_glued i d hi)⟩,
      (hkept d (hcore i d hi)).2 (D.side_mem i d hi)⟩
  · rw [hcorners, List.mem_map] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    obtain ⟨⟨i, j⟩, hx⟩ := (hmem c).1 hc
    refine ⟨(h.markCode_cutCode c).trans hx.mark_eq, ?_⟩
    rw [hM.glue, Bool.eq_false_iff, ne_eq, hkept _ ((hcornerCore _ c hx).symm.imp_right fun hc =>
      ⟨((C.cut P).kind_glue c).trans hx.kind_eq, by rw [(C.cut P).glue_glue]; exact hc⟩)]
    obtain ⟨d, hd, rfl⟩ := hx
    exact D.glue_side_not_mem i d j hd
  · obtain ⟨hac, hak⟩ := ha
    have hac' : m.inCore a = true := by simpa [CompressedPattern.inCore] using hac
    obtain ⟨d, rfl⟩ := h.exists_cutCode_of_inCore hedge hac'
    have hd := (hkept d (.inl hac')).1 hak
    obtain ⟨hr, hf, -⟩ := h.inCore_cell_iff hedge d
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hM.rot]
      exact (hkept _ (.inl (hr.2 hac'))).2 (D.rot_mem d hd)
    · rw [hM.flip]
      exact (hkept _ (.inl (hf.2 hac'))).2 (D.flip_mem d hd)
    · refine (hclosed d hd).imp_left fun hg => ?_
      rw [hM.glue]
      by_cases hk : (C.cut P).kind d = .glued
      · exact (hkept _ (.inr ⟨((C.cut P).kind_glue d).trans hk,
          by rw [(C.cut P).glue_glue]; exact hac'⟩)).2 hg
      · rw [(C.cut P).glue_eq_self hk]
        exact hak
  · obtain ⟨y, rfl, hy⟩ := h.exists_of_mem_portGaps hedge hg
    obtain ⟨-, hk, hout⟩ := (h.mem_portGaps_iff hedge y).1 hg
    have hgcore : m.inCore (P.cutCode ((C.cut P).glue (cutEquiv P (.seg y)))) = true := by
      rw [h.inCore_cutCode_iff hedge, cut_glue, cutGlue, if_pos hk, Equiv.symm_apply_apply]
      exact hout
    have hport : ((0 : Fin 3), gapPair y) = P.cutCode (cutEquiv P (.seg y)) :=
      (cutCode_cutEquiv P (.seg y)).symm
    rw [hport]
    by_cases hyk : cutEquiv P (.seg y) ∈ D.kept
    · right
      refine (hclosed _ hyk).imp_left fun hgk => ?_
      rw [h.glueCode_cutCode]
      exact (hkept _ (.inl hgcore)).2 hgk
    · refine .inl (Bool.eq_false_iff.2 fun e => hyk ?_)
      exact (hkept _ (.inr ⟨(cut_kind P (.seg y)).trans hk, hgcore⟩)).1 e

end Pattern.IsCompressedBy

end PatternedComplex

end NormalSurfaces.Knottedness

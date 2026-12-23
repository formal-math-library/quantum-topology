/-
The soundness of the purge on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CollapseList
import Canon.Lemmas.NormalSurfaces.Knottedness.BundlePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.DropTests
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateBlocks
import Canon.Lemmas.NormalSurfaces.Knottedness.TopPlates

/-!
# Soundness of the purge on tables

When the data of a purge of a compressed cut pass their tests, the table that the program returns
is that of a complex obtained from the cut by the purge of the cells between parallel discs.

## Main results

* `IsCompressedBy.exists_isPurge_of_purgeTable`: the table of tested data is that of a purge.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressedBy

open Finset CompressedPattern

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} (h : P.IsCompressedBy m)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include h hedge

/-- Plates of tested records are glued into the core or along horizontals into the bundle. -/
theorem hasBundlePlates_of_isCollapseList {rs : List PurgeRecord}
    (hrs : m.isCollapseList rs = true) {D : (C.cut P).PlateData} {K : Finset (Fin (C.cut P).size)}
    (hD : D.IsPlateOf K ((C.cut P).receivedPlates (P.capRecords m (m.outerRecords rs)))) :
    P.HasBundlePlates D := by
  classical
  intro i e he hm k e' hik hk
  obtain ⟨p, hp, hep, hep'⟩ := hD.exists_of_sameCycle hik he hk
  simp only [receivedPlates, capRecords, List.map_map, List.mem_map, Function.comp_apply] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hep
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hep'
  simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, List.all_eq_true] at hrs
  have hleaf := hrs.1.2 r (List.mem_filter.1 hr).1
  have hto := (hrs.2 r hr).2
  rw [mem_dartsOf] at ho ho'
  have hiff : ∀ a, a ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ↔
      m.inCore (P.cutCode a) = false := fun a => by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps, Bool.eq_false_iff,
      ne_eq, h.inCore_cutCode_iff hedge, not_not]
  rcases Bool.or_eq_true_iff.1 hto with hto | hto
  · have := List.all_eq_true.1 hto _ ho
    simp [CompressedPattern.inProduct, h.glueCode_cutCode, (hiff _).1 hm] at this
  simp only [CompressedPattern.isIntoBundle, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, CompressedPattern.inProduct, decide_eq_true_eq] at hto
  obtain ⟨hb, hto⟩ := hto
  obtain ⟨hout, h1⟩ := hto _ ho'
  obtain ⟨d, hd, -, -, hnode, -, -⟩ := h.exists_out_of_isLeafRecord hedge hleaf ho'
  obtain rfl := P.cutCode_injective hd
  rw [recordNode, if_neg (by simp [hb]), List.mem_toFinset, mem_dartsOf] at hnode
  obtain ⟨u, hu⟩ := (cutEquiv P).surjective ((C.cut P).glue d)
  rw [h.glueCode_cutCode] at hout h1
  rw [← hu, cutCode_cutEquiv] at h1
  rcases u with y | q | q
  · simp [code] at h1
  · refine ⟨⟨q, hu.symm⟩, (hiff _).2 hout, ?_⟩
    rw [(C.cut P).glue_glue, hiff, inCore_of_mem_node hleaf hnode]
    decide
  · simp [code] at h1

/-- **The table of tested data is that of a purge of the cut.** -/
theorem exists_isPurge_of_purgeTable (hs : (C.cut P).HasSteadyBridges)
    (hcorner : (C.cut P).IsVertexCapped) (hsep : (C.cut P).HasSeparateCaps)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    (hM : (C.cut P).HasClosedMarks) {rs : List PurgeRecord} {t : DartTable}
    (hp : m.purgeTable rs = some t) :
    ∃ C', C'.table = t ∧ (C.cut P).IsPurge C' := by
  classical
  rw [CompressedPattern.purgeTable] at hp
  split_ifs at hp with hdata
  obtain rfl := Option.some.inj hp
  simp only [CompressedPattern.isPurgeData, Bool.and_eq_true, decide_eq_true_eq] at hdata
  obtain ⟨⟨⟨⟨⟨hrs, htop⟩, hdrop⟩, hnd⟩, hglue⟩, hcap⟩ := hdata
  obtain ⟨D, hD, hrows, hkept⟩ := h.exists_topPlates hedge hrs htop
  obtain ⟨W, hW, L, hL, hE, hWmem, hLmem, -, htab⟩ :=
    h.exists_rest hedge hrows hnd hcap hkept
  have hV := isBundleClosed_parallelGaps.isProductSet (P := P) hedge
  have hrec := h.hasBundlePlates_of_isCollapseList hedge hrs hD
  have hnode : ∀ r ∈ rs, ∀ a ∈ r.node, m.inCore a = true := by
    simp only [CompressedPattern.isCollapseList, Bool.and_eq_true, List.all_eq_true] at hrs
    exact fun r hr a ha => inCore_of_mem_node (hrs.1.2 r hr) ha
  have hout : ∀ r ∈ m.outerRecords rs, ∀ o ∈ P.dartsOf r.out,
      (C.cut P).glue o ∈ (C.cut P).keptDarts (P.capRecords m rs) := fun r hr _ ho =>
    hD.mem_kept_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hr)) (List.mem_map_of_mem ho)
  exact ⟨_, htab.symm, P.bundleVerticals P.parallelGaps, P.mergedRecords m rs, hV,
    h.isCollapseList_mergedRecords hedge hs hcorner hsep hseam hM hrs hout, D, W, hW, L, hL, hE,
    ⟨hD.kept_eq.trans (keptDarts_mergedRecords rs).symm,
      hD.rows_eq.trans (congrArg _ (receivedPlates_mergedRecords rs).symm)⟩, hWmem, hLmem,
    (h.areBundleRestsDroppable_iff hedge hrec hW hWmem hrows
      (h.isMapsOf_topMaps hedge hrows hW hWmem) hD.kept_eq hnode).1 hdrop, rfl⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressedBy

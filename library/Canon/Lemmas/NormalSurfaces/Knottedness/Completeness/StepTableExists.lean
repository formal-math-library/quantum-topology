/-
The purge data of one step.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgedStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableComplete
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableInputs
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseNode

/-!
# The purge data of one step

The groups of one step extend to a list with all leaves that keeps the cells between the copies,
and this list is written as purge data that pass, with at most twelve numbers for each dart of the
core.

## Main results

* `Pattern.isCap_node_of_isCollapsible`: the group with plates of the leaves inside it.
* `Pattern.IsDouble.IsStepGroups.exists_table`: the list and its data.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Finset CompressedPattern

variable {C : PatternedComplex} {P Q : C.Pattern} {h : Q.IsDouble P}

open scoped Classical in
/-- A group whose chain is outside the bundle is a cap with the plates of the leaves inside it. -/
theorem isCap_node_of_isCollapsible (hG : C.IsGoodStage)
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    {r : (C.cut Q).CapRecord}
    (hr : (C.cut Q).IsCollapsible (Q.bundleVerticals Q.parallelGaps) r)
    (hmem : ∀ o ∈ r.out, o ∈ r.node ∧ (C.cut Q).glue o ∉ r.node)
    (hout : ∀ o ∈ r.out, o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
    {inner : List (C.cut Q).CapRecord}
    (hinner : (C.cut Q).IsCollapseList (Q.bundleVerticals Q.parallelGaps) inner)
    (hnodes : ∀ d, (∃ s ∈ inner, d ∈ s.node) ↔
      d ∈ r.node ∧ d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
    (hinto : ∀ s ∈ inner, ∀ o ∈ s.out, (C.cut Q).glue o ∈
      r.node \ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
    (hQ : (C.cut Q).IsUngluable ((C.cut Q).chainDarts r.out))
    (D : ((C.cut Q).unglue hQ).PlateData) (out : List _)
    (hD : D.IsPlateOf (r.node \ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps))
      ((C.cut Q).receivedPlates inner))
    (hfor : List.Forall₂ (fun o u => ∃ ho, u = D.dartNumber (.old ⟨o, ho⟩)) r.out out) :
    (((C.cut Q).unglue hQ).plated D).IsCap out r.lakes := by
  obtain ⟨hQ', D₀, out₀, hD₀, hfor₀, hcap⟩ := hr.exists_isCap hout
  have hkept : r.node \ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) =
      (r.node.filter fun d => ∀ s ∈ inner, d ∉ s.node : Finset (Fin (C.cut Q).size)) := by
    ext d
    simp only [mem_sdiff, mem_filter]
    exact and_congr_right fun hd => ⟨fun hp s hs hds => hp ((hnodes d).1 ⟨s, hs, hds⟩).2,
      fun hd' hp => by
        obtain ⟨s, hs, hds⟩ := (hnodes d).2 ⟨hd, hp⟩
        exact hd' s hs hds⟩
  replace hD := (congrArg (fun K : Finset (Fin ((C.cut Q).unglue hQ).size) => D.IsPlateOf K _)
    hkept).mp hD
  exact (isCap_node_iff (hG.steady.cut Q) (hG.capped.cut Q) (hG.separateCaps.cut hG.steady Q)
    (fun d hd => (marksOnSeams_cut hG.marksOnSeams Q d hd).1)
    (hG.closedMarks.cut hG.separateCaps hG.steady Q)
    (isBundleClosed_parallelGaps.isProductSet hedge) hinner.disjoint
    (fun s hs d hd => ((hnodes d).1 ⟨s, hs, hd⟩).1) hinner.collapsible
    (fun s hs o ho => ⟨(hinner.out_mem s hs o ho).1, (mem_sdiff.1 (hinto s hs o ho)).1,
      fun t ht hgt => (mem_sdiff.1 (hinto s hs o ho)).2 ((hnodes _).1 ⟨t, ht, hgt⟩).2⟩)
    (fun o ho => ⟨(hmem o ho).1, (hmem o ho).2,
      fun t ht hot => hout o ho ((hnodes o).1 ⟨t, ht, hot⟩).2⟩)
    hD hfor).2 ⟨D₀, out₀, hD₀, hfor₀, hcap⟩

open scoped Classical in
/-- **The purge data of one step.** -/
theorem IsDouble.IsStepGroups.exists_table
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    {es : List (C.cut Q).CapRecord}
    (hes : h.IsStepGroups (isBundleClosed_parallelGaps.isProductSet hedge) es)
    (hG : C.IsGoodStage) (hP : P.IsLeastSurface) :
    ∃ rs, IsLeafList (isBundleClosed_parallelGaps.isProductSet hedge) es rs ∧
      h.innerDarts ⊆ (C.cut Q).keptDarts rs ∧
      ∀ cm, Q.IsCompressedBy cm → ∃ p C',
        (C.cut Q).IsPurgedBy (Q.bundleVerticals Q.parallelGaps) rs C' ∧
        cm.purgeTable p = some C'.table ∧
        (∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → ∃ e, Q.cutCode e = a) ∧
        (writePurgeData p).length ≤ 12 * cm.coreCodes.length := by
  have hcap := fun d (hd : d ∈ Q.bundleVerticals Q.parallelGaps) =>
    kind_ne_cap_of_mem_bundleVerticals hd
  have hseam := fun d hd => (marksOnSeams_cut hG.marksOnSeams Q d hd).1
  obtain ⟨rs, hl, hi⟩ :=
    h.exists_leafList hedge hG hP hes.collapse hes.receivers hes.disjoint_innerDarts
  refine ⟨rs, hl, hi, fun cm hcm => ?_⟩
  exact hcm.exists_purgeTable hedge hl hes.out_notMem
    (fun r hr x hx hxr => hes.exists_isLeafGroup hedge hG hP hcap hseam hr hx hxr)
    hes.unmarked (fun r hr _ hinner hnodes hinto => isCap_node_of_isCollapsible hG hedge
      (hes.collapse.collapsible r hr) (hes.collapse.out_mem r hr) (hes.out_notMem r hr) hinner
      hnodes hinto) hcap hseam (hG.capped.cut Q) (hes.test rs hl)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

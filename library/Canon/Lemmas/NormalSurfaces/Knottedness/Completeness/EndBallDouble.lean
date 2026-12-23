/-
The groups over the end lakes in the cut along the double.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.DoubleRecord
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallList
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RecordTransfer

/-!
# The groups over the end lakes of the double

An end lake of the double of a surface is one of the surface, and the segment over it is the same.
So the groups with largest nodes over the end lakes of the surface, carried into the cut along the
double, are a collapse list for any product part. Their receivers are outside the bundle, they
hold no cell between the copies, and they hold the cells over all end lakes.

## Main results

* `Pattern.IsDouble.isEndLake_of_double`: the end lakes of the double.
* `Pattern.IsDouble.exists_endRecords`: the groups.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble

open Equiv Finset

variable {C : PatternedComplex} {P Q : C.Pattern} (h : Q.IsDouble P)
include h

/-- **An end lake of the double is one of the surface.** -/
theorem isEndLake_of_double {e : Fin C.size} (he : Q.IsEndLake e) : P.IsEndLake e := by
  refine ⟨he.kind_eq, fun d hd => ?_, fun d hd => ?_, fun d hd a b => ?_⟩
  · have := he.count_eq d hd
    rw [h.count] at this
    omega
  · have := he.count_pos d hd
    rw [h.count] at this
    omega
  · have hz : ∀ (x : Fin C.size) (a : 0 < P.count x) (a' : 0 < Q.count x),
        (⟨x, ⟨0, a'⟩⟩ : Point Q.count) = h.lower ⟨x, ⟨0, a⟩⟩ := fun _ _ _ =>
      Point.ext_val rfl (by simp [lower])
    have harc := he.arc_eq d hd (by rw [h.count]; omega) (by rw [h.count]; omega)
    rw [hz _ a, hz _ b, h.arc_lower, h.flipPoint_lower] at harc
    refine Point.ext_val (congrArg (fun z : Point Q.count => z.1) harc :) ?_
    have := congrArg (fun z : Point Q.count => (z.2 : ℕ)) harc
    simp only [upper] at this
    omega

/-- The segment over an old corner stays itself. -/
theorem dartMap_seg_zero (x : Fin C.size) :
    h.dartMap (cutEquiv P (.seg ⟨x, 0⟩)) = cutEquiv Q (.seg ⟨x, 0⟩) := by
  rw [h.dartMap_cutEquiv]
  exact congrArg (fun z => cutEquiv Q (CutDart.seg z)) (Place.ext_val rfl (by simp [outerGap]))

/-- **The groups over the end lakes of the double**: the images of groups with largest nodes over
the end lakes of the surface. -/
theorem exists_endRecords {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hconn : P.IsConnected) (hsep : ¬ C.IsNull fun d => (P.count d : ZMod 2))
    (hrec : ∀ b K, P.IsEndLakes s b K → ∃ U, ∃ hb : P.IsEndBall s K b U,
      ∃ r : (C.cut P).CapRecord, P.IsEndNode hb r.node ∧
        (∀ o, o ∈ r.out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∧
        (C.cut P).IsCollapsible ∅ r) :
    ∃ es : List (C.cut Q).CapRecord,
      (∀ V, (C.cut Q).IsCollapseList V es) ∧
      (∀ r ∈ es, ∃ r₀, P.IsEndRecord s r₀ ∧ r = r₀.mapDarts h.dartMap) ∧
      (∀ r ∈ es, Disjoint r.node h.innerDarts) ∧
      (∀ r ∈ es, ∀ d ∈ r.node,
        d ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
          (C.cut Q).glue d ∈ r.node) ∧
      (∀ r ∈ es, ∀ o ∈ r.out, (C.cut Q).glue o ∈ (C.cut Q).keptDarts es ∧
        (C.cut Q).glue o ∉ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) ∧
        ∃ q, cutEquiv Q (.along q) = (C.cut Q).next ((C.cut Q).next o)) ∧
      ∀ e, Q.IsEndLake e → cutEquiv Q (.seg ⟨e, 0⟩) ∉ (C.cut Q).keptDarts es := by
  classical
  obtain ⟨es, hdis, hR, hout, hend⟩ := Pattern.exists_endRecords hs hconn hsep hrec
  have hf := h.isPartMap_dartMap
  have hkept : ∀ d, h.dartMap d ∈ (C.cut Q).keptDarts (es.map fun r => r.mapDarts h.dartMap) ↔
      d ∈ (C.cut P).keptDarts es := fun d => by
    simp [keptDarts, CapRecord.mapDarts, hf.injective.eq_iff]
  refine ⟨es.map fun r => r.mapDarts h.dartMap, fun V => IsCollapseList.of_kept ?_ ?_ ?_, ?_, ?_,
    ?_, ?_, fun e he => ?_⟩
  · exact List.pairwise_map.2 (hdis.imp fun hd => (disjoint_image hf.injective).2 hd)
  · refine List.forall_mem_map.2 fun r hr =>
      ⟨fun hnil => (hout r hr).1 (List.map_eq_nil_iff.1 hnil),
      List.forall_mem_map.2 fun o ho => ?_⟩
    obtain ⟨h₁, h₂⟩ := (hout r hr).2 o ho
    exact ⟨mem_image_of_mem _ h₁, by rw [hf.glue]; exact (hkept _).2 h₂⟩
  · exact List.forall_mem_map.2 fun r hr => hf.isCollapsible_mapDarts (hR r hr).2 V
  · exact List.forall_mem_map.2 fun r hr => ⟨r, (hR r hr).1, rfl⟩
  · refine List.forall_mem_map.2 fun r _ => disjoint_left.2 fun d hd => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hd
    exact h.dartMap_notMem_innerDarts x
  · refine List.forall_mem_map.2 fun r hr d hd hp => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    obtain ⟨b, K, U, hb, hn, -⟩ := (hR r hr).1
    rw [hf.glue]
    exact mem_image_of_mem _
      (hn.glue_mem_of_mem_productDarts hx ((h.dartMap_mem_productDarts_iff x).1 hp))
  · refine List.forall_mem_map.2 fun r hr => List.forall_mem_map.2 fun o ho => ?_
    obtain ⟨⟨q, hq⟩, x, hx⟩ := (hR r hr).1.of_mem_out ho
    refine ⟨?_, ?_, h.lower q, ?_⟩
    · rw [hf.glue]
      exact (hkept _).2 ((hout r hr).2 o ho).2
    · rw [hf.glue, h.dartMap_mem_productDarts_iff, hx]
      exact seg_zero_notMem_productDarts
    · rw [hf.next, hf.next, hq, h.dartMap_cutEquiv]
      rfl
  · rw [← h.dartMap_seg_zero, hkept]
    exact hend e (h.isEndLake_of_double he)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble

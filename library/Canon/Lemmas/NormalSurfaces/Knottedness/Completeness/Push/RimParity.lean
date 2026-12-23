/-
Rims of bands that a surface with few crossings misses.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetedEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Parity at the sheets

After the frontier of a product part is unglued the edges leading out of a sheet are marked, and a
surface crosses them evenly, as its arcs pair its points within the sheet. So a surface crossing
at most three times crosses none at one of the sheets, and there it misses the rims of the bands.

## Main results

* `PatternedComplex.IsSheetedEnds.even_sum_exit`, `mark_exit`: the edges out of a sheet.
* `PatternedComplex.IsSheetedEnds.exists_rims_free`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {C : PatternedComplex} {V W : Finset (Fin C.size)} {S : Bool → Finset (Fin C.size)}
  {hW : C.IsUngluable W}

/-- A sheet keeps off the regions to be unglued. -/
theorem IsSheetedEnds.not_mem_frontier (h : C.IsSheetedEnds V S) (hW : C.IsUngluable W) {c : Bool}
    {d : Fin C.size} (hd : d ∈ S c) : d ∉ W := fun e => by
  have := hW.kind d e
  rw [h.lake c d hd] at this
  cases this

/-- A sheet is in the lakes of the unglued complex. -/
theorem IsSheetedEnds.kind_unglue (h : C.IsSheetedEnds V S) (hW : C.IsUngluable W) {c : Bool}
    {d : Fin C.size} (hd : d ∈ S c) : (C.unglue hW).kind d = .lake :=
  (kind_unglue_of_not_mem hW (h.not_mem_frontier hW hd)).trans (h.lake c d hd)

/-- **A surface crosses the edges out of a sheet evenly**: its arcs pair its points there. -/
theorem IsSheetedEnds.even_sum_exit (h : C.IsSheetedEnds V S) (Q : (C.unglue hW).Pattern)
    (c : Bool) {E : Finset (Fin C.size)} (hE : ∀ d : Fin C.size,
      d ∈ E ↔ d ∈ S c ∧ ¬ ∃ e : Fin C.size, (C.unglue hW).boundaryMate d = e ∧ e ∈ S c) :
    Even (∑ d ∈ E, Q.count d) := by
  classical
  let mate : Fin C.size → Fin C.size := fun d => (C.unglue hW).boundaryMate d
  let qc : Fin C.size → ℕ := fun d => Q.count d
  have hne : ∀ {d}, d ∈ S c → (C.unglue hW).kind d ≠ .glued := fun hd => by
    rw [h.kind_unglue hW hd]; decide
  have hmate : ∀ d, mate (mate d) = d := fun d => boundaryMate_boundaryMate _
  obtain rfl : E = (S c).filter fun d => mate d ∉ S c := Finset.ext fun d => by
    rw [hE, mem_filter]
    exact and_congr_right fun _ => not_congr ⟨fun ⟨e, he, hm⟩ => by subst he; exact hm,
      fun hm => ⟨_, rfl, hm⟩⟩
  refine ZMod.natCast_eq_zero_iff_even.1 ?_
  change ((∑ d ∈ _, qc d : ℕ) : ZMod 2) = 0
  have h₁ := Pattern.sum_eq_zero_of_pairing Q (h := fun _ => (1 : ZMod 2))
    (fun _ => CharTwo.add_self_eq_zero _) (S c) (h.next_mem c)
  have h₂ : ∑ d ∈ S c with ¬ mate d ∉ S c, (qc d : ZMod 2) = 0 := by
    refine sum_involution (fun d _ => mate d) (fun d _ => ?_) (fun d hd _ => ?_)
      (fun d hd => ?_) fun d _ => hmate d
    · rw [show qc (mate d) = qc d from Q.count_boundaryMate d]
      exact CharTwo.add_self_eq_zero _
    · exact boundaryMate_ne (hne (mem_filter.1 hd).1)
    · simp only [mem_filter, not_not] at hd ⊢
      exact ⟨hd.2, (hmate d).symm ▸ hd.1⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h₁
  rw [Nat.cast_sum, ← h₁]
  refine Eq.trans ?_ (sum_filter_add_sum_filter_not (S c) (fun d => mate d ∉ S c) _)
  rw [h₂, add_zero]

/-- **An edge out of a sheet is marked.** -/
theorem IsSheetedEnds.mark_exit (h : C.IsSheetedEnds V S) {c : Bool} {d : Fin C.size}
    (hdS : d ∈ S c) (hdm : (C.unglue hW).boundaryMate d ∉ S c) :
    (C.unglue hW).mark d = true := by
  let mate : Fin C.size → Fin C.size := fun d => (C.unglue hW).boundaryMate d
  have hkC : ∀ {d}, d ∈ S c → C.kind d ≠ .glued := fun hd => by rw [h.lake _ _ hd]; decide
  have hne : ∀ {d}, d ∈ S c → (C.unglue hW).kind d ≠ .glued := fun hd => by
    rw [h.kind_unglue hW hd]; decide
  by_cases hin : C.boundaryMate d ∈ S c
  · refine (mark_unglue hW d).2 (Or.inr ⟨mate d, d,
      circleSetoid_boundaryMate (C := C.unglue hW) d, Setoid.refl' _ _, ?_,
      fun e => hkC hdS (hW.kind d e), h.lake c d hdS⟩)
    by_contra hzW
    have hkz : C.kind (mate d) ≠ .glued := by
      have := kind_boundaryMate_ne (hne hdS)
      rwa [kind_unglue_of_not_mem hW hzW] at this
    have hle : circleSetoid C.flip hW.keptGlue ≤ circleSetoid C.flip C.glue :=
      circleSetoid_le (fun x => circleSetoid_left _ _ x) fun x => by
        rw [hW.keptGlue_apply]
        split_ifs
        exacts [Setoid.refl' _ _, circleSetoid_right _ _ x]
    rcases eq_or_eq_boundaryMate (hkC hdS) hkz
      (hle (circleSetoid_boundaryMate (C := C.unglue hW) d)) with e | e
    · exact boundaryMate_ne (C := C.unglue hW) (hne hdS) e
    · exact hdm (show mate d ∈ S c by rw [e]; exact hin)
  · exact mark_unglue_of_mark hW (h.seam c d hdS hin)

/-- **A surface crossing at most three times misses the rims of the bands at one sheet.** -/
theorem IsSheetedEnds.exists_rims_free (h : C.IsSheetedEnds V S) (hs : C.HasSteadyBridges)
    (hsep₁ : (C.unglue hW).HasSeparateCaps) {Q : (C.unglue hW).Pattern} (hcr : Q.crossings ≤ 3) :
    ∃ b, ∀ v ∈ V, v ∈ W → C.flip (C.next v) ∈ S (!b) → Q.count (C.glue (C.next v)) = 0 := by
  classical
  let mate : Fin C.size → Fin C.size := fun d => (C.unglue hW).boundaryMate d
  let qc : Fin C.size → ℕ := fun d => Q.count d
  let E : Bool → Finset (Fin C.size) := fun c => (S c).filter fun d => mate d ∉ S c
  have hmem : ∀ {c d}, d ∈ E c → d ∈ S c ∧ mate d ∉ S c := fun hd => mem_filter.1 hd
  have hkC : ∀ {c d}, d ∈ S c → C.kind d ≠ .glued := fun hd => by rw [h.lake _ _ hd]; decide
  have hkU : ∀ {c d}, d ∈ S c → (C.unglue hW).kind d = .lake := fun {c d} hd =>
    (kind_unglue_of_not_mem hW fun e => hkC hd (hW.kind d e)).trans (h.lake c d hd)
  have hne : ∀ {c d}, d ∈ S c → (C.unglue hW).kind d ≠ .glued := fun hd => by
    rw [hkU hd]; decide
  have hmate : ∀ d, mate (mate d) = d := fun d => boundaryMate_boundaryMate _
  have heven : ∀ c, Even (∑ d ∈ E c, qc d) := fun c =>
    h.even_sum_exit Q c fun d => by
      simp only [E, mem_filter]
      exact and_congr_right fun _ => not_congr ⟨fun hm => ⟨_, rfl, hm⟩,
        fun ⟨e, he, hm⟩ => by subst he; exact hm⟩
  have hmark : ∀ {c d}, d ∈ E c → (C.unglue hW).mark d = true := fun {c d} hd =>
    h.mark_exit (hmem hd).1 (hmem hd).2
  -- the edges out of the two sheets are four sets of marked darts
  have happ : ∀ {c d}, d ∈ S c → mate d ∉ S (!c) := fun {c d} hd hz => by
    have hv : (C.unglue hW).vertexSetoid d (C.next (mate d)) :=
      vertexSetoid_next_boundaryMate (hne hd)
    refine h.apart c d hd _ (h.next_mem _ _ hz) ?_
    refine Setoid.eqvGen_le (s := C.vertexSetoid) ?_ hv
    rintro a b (rfl | ⟨hk, rfl⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · by_cases ha : a ∈ W
      · rw [kind_unglue_of_mem hW ha] at hk
        cases hk
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨(kind_unglue_of_not_mem hW ha).symm.trans hk, ?_⟩)
        show C.next ((C.unglue hW).glue a) = C.next (C.glue a)
        rw [glue_unglue, if_neg ha]
  have hSS : ∀ {c d}, d ∈ S c → d ∉ S (!c) := fun {c d} hd hd' =>
    h.apart c d hd d hd' (Setoid.refl' _ _)
  let F : Bool → Finset (Fin C.size) := fun c => E c ∪ (E c).image mate
  have hF : ∀ c, ∑ d ∈ F c, qc d = 2 * ∑ d ∈ E c, qc d := fun c => by
    rw [sum_union (disjoint_left.2 fun d hd hd' => ?_),
      sum_image fun x _ y _ e => by rw [← hmate x, ← hmate y]; exact congrArg mate e, two_mul]
    · exact congrArg₂ _ rfl (sum_congr rfl fun d _ => Q.count_boundaryMate d)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hd'
      exact (hmem hx).2 (hmem hd).1
  have hdisj : Disjoint (F true) (F false) := disjoint_left.2 fun d h₁ h₂ => by
    simp only [F, mem_union, mem_image] at h₁ h₂
    rcases h₁ with h₁ | ⟨x, hx, rfl⟩ <;> rcases h₂ with h₂ | ⟨y, hy, e⟩
    · exact hSS (c := true) (hmem h₁).1 (hmem h₂).1
    · exact happ (c := false) (hmem hy).1 (e.symm ▸ (hmem h₁).1)
    · exact happ (c := true) (hmem hx).1 (hmem h₂).1
    · obtain rfl : y = x := by rw [← hmate y, e, hmate]
      exact hSS (c := true) (hmem hx).1 (hmem hy).1
  have hsub : F true ∪ F false ⊆
      univ.filter fun d : Fin C.size =>
        (C.unglue hW).mark d = true ∧ (C.unglue hW).kind d = .lake := fun d hd => by
    obtain ⟨c, hc⟩ : ∃ c, d ∈ F c := (mem_union.1 hd).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    simp only [F, mem_union, mem_image] at hc
    rcases hc with hc | ⟨x, hx, rfl⟩
    · exact mem_filter.2 ⟨mem_univ _, hmark hc, hkU (hmem hc).1⟩
    · exact mem_filter.2 ⟨mem_univ _,
        (mark_boundaryMate (C := C.unglue hW) x).trans (hmark hx), hsep₁ x (hkU (hmem hx).1)⟩
  have hbound : 2 * ∑ d ∈ E true, qc d + 2 * ∑ d ∈ E false, qc d ≤ 2 * Q.crossings := by
    rw [← hF, ← hF, ← sum_union hdisj, Q.two_mul_crossings]
    exact (sum_le_sum_of_subset hsub).trans (le_of_eq (sum_congr (by congr) fun _ _ => rfl))
  obtain ⟨b, hb⟩ : ∃ b, ∑ d ∈ E (!b), qc d = 0 := by
    obtain ⟨k, hk⟩ := heven true
    obtain ⟨l, hl⟩ := heven false
    by_cases h₀ : ∑ d ∈ E true, qc d = 0
    · exact ⟨false, h₀⟩
    · exact ⟨true, show ∑ d ∈ E false, qc d = 0 by omega⟩
  -- a rim is such an edge
  refine ⟨b, fun v hv hvW hvS => ?_⟩
  have hrW : C.next v ∈ W := hW.next_mem v hvW
  have hgW : C.glue (C.next v) ∈ W := hW.glue_mem _ hrW
  set d := C.flip (C.glue (C.next v)) with hd
  have hdS : d ∈ S (!b) := by
    by_contra hne'
    have hmf : C.boundaryMate (C.flip (C.next v)) = d := by
      have := hs.boundaryMate_eq_flip_glue_flip (hkC hvS)
        (show C.kind (C.flip (C.flip (C.next v))) = .glued by
          rw [C.flip_flip]; exact hW.kind _ hrW)
      rwa [C.flip_flip] at this
    have := h.seam _ _ hvS (hmf.symm ▸ hne')
    rw [C.mark_flip, h.rim v hv (hW.kind v hvW)] at this
    cases this
  have hdg : mate d = C.glue (C.next v) := by
    have hfk : (C.unglue hW).kind (C.flip d) ≠ .glued := by
      rw [hd, C.flip_flip, kind_unglue_of_mem hW hgW]; decide
    exact (boundaryMate_eq_flip (C := C.unglue hW) (hne hdS) hfk).trans (C.flip_flip _)
  have hdE : d ∈ E (!b) := mem_filter.2 ⟨hdS, fun e => by
    have := hkC (hdg ▸ e)
    exact this (hW.kind _ hgW)⟩
  have h₀ := Finset.sum_eq_zero_iff.1 hb d hdE
  rw [← hdg]
  exact (Q.count_boundaryMate d).trans h₀

end NormalSurfaces.Knottedness.PatternedComplex

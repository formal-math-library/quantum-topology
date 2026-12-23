/-
The darts that the core of a stage gives outside the parallel cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutDescent
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# The children of the core outside the parallel cells

A cell of the cut complex between two curves without old tails is a cell between parallel discs.
The other children of one cell are given by their far sides, so they are boundedly many, and none
is heavier than the cell.  So the darts that the core gives outside the parallel cells, in slabs
between old lakes as well as in core cells, are linearly many in the potential.

## Main results

* `PatternedComplex.Pattern.IsNormal.isParallelGap_band`.
* `PatternedComplex.Pattern.IsNormal.card_coreChildren_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

open scoped Classical

variable {C : PatternedComplex} {P : C.Pattern}

/-- The gap of a dart is in its cell. -/
theorem sameCutCell_seg_dartGap (u : P.CutDart) : P.SameCutCell u (.seg (dartGap u)) := by
  rcases u with x | q | q
  · exact SameCutCell.refl _
  · exact sameCutCell_cutNext (CutDart.along q)
  · exact (sameCutCell_along_beside q).symm.trans (sameCutCell_cutNext (CutDart.along q))

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical)
include hP hC

/-- **A cell between two curves without old tails lies between parallel discs.** -/
theorem isParallelGap_band {u : P.CutDart} {q₁ q₂ : Point P.count} (h₁ : P.Bounds u q₁)
    (h₂ : P.Bounds u q₂) (hne : ¬ P.SameCurve q₁ q₂)
    (hall : ∀ r, P.Bounds u r → P.SameCurve q₁ r ∨ P.SameCurve q₂ r)
    (hE : ∀ d, ¬ P.SameCutCell u (.seg ⟨d, 0⟩)) {x : Place P.count}
    (hx : P.SameCutCell u (.seg x)) : P.IsParallelGap x := by
  have hstrip : ∀ x, P.SameCutCell u (.seg x) → P.IsStrip x := by
    intro x hx
    have h0 : x.2.1 ≠ 0 := fun h => hE x.1 <| by
      rwa [show (⟨x.1, 0⟩ : Place P.count) = x from Place.ext_val rfl h.symm]
    obtain ⟨q, hq⟩ : ∃ q : Point P.count, P.gapBefore q = x := by
      refine (exists_beforePlace_or_eq_count x).resolve_right fun h => ?_
      have := SameCutCell.trans hx (sameCutCell_cutFlip (CutDart.seg x))
      rw [cutFlip_seg_last h] at this
      exact hE _ this
    obtain ⟨p, hp⟩ : ∃ p : Point P.count, p.place = x := by
      refine ⟨⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩, Place.ext_val rfl ?_⟩
      simp only [Point.place, Fin.val_succ]
      omega
    have hqb : P.Bounds u q :=
      SameCutCell.trans hx (hq ▸ sameCutCell_seg_beforePlace q)
    have hpb : P.Bounds u (P.arc p) := by
      have := (show P.Bounds u (P.flipPoint p) from
        SameCutCell.trans hx (hp ▸ sameCutCell_seg_place p)).arc_flipPoint
      rwa [flipPoint_flipPoint] at this
    -- beside the segment lies an end, so its rim has four edges
    have hfour : (C.cut P).next (((C.cut P).next ((C.cut P).next ((C.cut P).next
        (cutEquiv P (.seg x)))))) = cutEquiv P (.seg x) := by
      have hrot : (C.cut P).rot (cutEquiv P (.beside (P.arc p))) = cutEquiv P (.seg x) := by
        have h := rot_rot_cutFlip_seg_beforePlace (P.flipPoint p)
        rw [← cutFlip_seg_place, P.cutFlip_cutFlip, flipPoint_flipPoint, hp] at h
        rw [← h, (C.cut P).rot_rot_rot]
      have hone : ∀ {a b : Point P.count}, ∀ e,
          (C.cut P).SameRegion (cutEquiv P (.beside a)) e ∨
            (C.cut P).SameRegion (cutEquiv P (.beside b)) e →
          ¬ ((C.cut P).SameRegion (cutEquiv P (.beside a)) ((C.cut P).rot e) ∨
            (C.cut P).SameRegion (cutEquiv P (.beside b)) ((C.cut P).rot e)) := fun e he hr =>
        he.elim (fun h => hr.elim (not_sameRegion_beside_rot h) (not_sameRegion_beside_rot h))
          fun h => hr.elim (not_sameRegion_beside_rot h) (not_sameRegion_beside_rot h)
      have hdiff : ∀ {a b : Point P.count}, ¬ P.SameCurve a b →
          ¬ (C.cut P).SameRegion (cutEquiv P (.beside a)) (cutEquiv P (.beside b)) := by
        intro a b hab h
        obtain ⟨r, hr, hs⟩ := exists_beside_of_sameRegion h
        exact hab (by injection hr with hr; rwa [hr])
      rw [← hrot]
      rcases hall _ hpb with hs | hs
      · exact next_four_rot_of_ends (hC.cut P) hone (hdiff hne)
          (fun e => hP.sameRegion_crossEnd_band hC h₁ h₂ hall hE)
          (fun e => hP.sameRegion_crossEnd_band hC h₂ h₁ (fun r hr => (hall r hr).symm) hE)
          (hP.sameRegion_beside hC h₁ hpb hs)
      · exact next_four_rot_of_ends (hC.cut P) hone (hdiff fun h => hne h.symm)
          (fun e => hP.sameRegion_crossEnd_band hC h₂ h₁ (fun r hr => (hall r hr).symm) hE)
          (fun e => hP.sameRegion_crossEnd_band hC h₁ h₂ hall hE)
          (hP.sameRegion_beside hC h₂ hpb hs)
    obtain ⟨a, b, hab, hallq⟩ : ∃ a b, P.SameCurve a q ∧
        ∀ r, P.Bounds u r → P.SameCurve a r ∨ P.SameCurve b r :=
      (hall q hqb).elim (fun h => ⟨q₁, q₂, h, hall⟩)
        fun h => ⟨q₂, q₁, h, fun r hr => (hall r hr).symm⟩
    obtain ⟨t, ht, -, -⟩ := hP.exists_next_point hab hallq hE hqb
    have hback : (P.arc t).place = x := by
      rw [← hq, cut_next, cutNext_seg_beforePlace, cut_next] at hfour
      change (C.cut P).next ((C.cut P).next (cutEquiv P (.seg (P.arc q).place))) = _ at hfour
      rw [← ht, cut_next, cutNext_seg_beforePlace, cut_next] at hfour
      change cutEquiv P (.seg (P.arc t).place) = _ at hfour
      rw [hq] at hfour
      exact CutDart.seg.inj ((cutEquiv P).injective hfour)
    obtain rfl : P.arc t = p := Pattern.place_injective (hback.trans hp.symm)
    refine ⟨P.arc t, q, hp, hq, ?_, ?_⟩ <;> rw [P.arc_arc]
    · exact (congrArg Sigma.fst ht).symm
    · have := congrArg (fun z : Place P.count => z.2.1) ht
      simp only [gapBefore, Fin.val_castSucc, Point.place, Fin.val_succ] at this
      omega
  intro y hy
  refine hstrip y ?_
  have hmem : ∀ {a b}, P.gapChainSetoid a b →
      (P.SameCutCell u (.seg a) ↔ P.SameCutCell u (.seg b)) := fun {a b} hy => by
    induction hy with
    | rel a b h =>
      suffices hab : P.SameCutCell (.seg a) (.seg b) from ⟨fun h => h.trans hab,
        fun h => h.trans hab.symm⟩
      rcases h with rfl | ⟨⟨p, q, -, hq, -, -⟩, rfl⟩
      · exact sameCutCell_cutFlip (CutDart.seg a)
      · rw [stripMate_eq hq, ← hq]
        exact (sameCutCell_seg_beforePlace q).trans
          ((sameCutCell_along_beside q).symm.trans (sameCutCell_cutNext (CutDart.along q)))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hmem hy).1 hx

/-- **The children of the core outside the parallel cells are linearly many darts in the
potential.** -/
theorem card_coreChildren_le (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) :
    ({e | C.IsCore (P.origin ((cutEquiv P).symm e)) ∧
        e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)} :
      Finset (Fin (C.cut P).size)).card ≤ 120 * (potentialBase * C.stagePotential) := by
  set S : Finset (Fin (C.cut P).size) := {e | C.IsCore (P.origin ((cutEquiv P).symm e)) ∧
    e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)}
  have hrep : ∀ d, ∃ r, C.IsCore d → r ∈ C.coreCells ∧ C.cellSetoid d r := fun d => by
    by_cases hd : C.IsCore d
    · obtain ⟨r, hr⟩ := exists_mem_coreCells hd
      exact ⟨r, fun _ => hr⟩
    · exact ⟨d, fun h => absurd h hd⟩
  choose rep hrep using hrep
  let key : Fin (C.cut P).size → Fin C.size × Finset (Finset (Fin C.size)) := fun e =>
    (rep (P.origin ((cutEquiv P).symm e)), P.farSides ((cutEquiv P).symm e))
  have hfiber : ∀ k ∈ S.image key, {e ∈ S | key e = k}.card ≤ 120 := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
    obtain ⟨hu, -⟩ := (Finset.mem_filter.1 he).2
    rw [Equiv.symm_apply_apply] at hu
    refine (Finset.card_le_card (t := cellDarts (cutEquiv P u)) fun f hf => ?_).trans
      ((card_le_weight _).1.trans ((hP.weight_cut_le hC hV hB (hw _ hu)).trans (hw _ hu)))
    obtain ⟨hf, hfu⟩ := Finset.mem_filter.1 hf
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective f
    obtain ⟨hv, hvp⟩ := (Finset.mem_filter.1 hf).2
    simp only [key, Prod.mk.injEq, Equiv.symm_apply_apply] at hfu
    rw [Equiv.symm_apply_apply] at hv
    refine PatternedComplex.mem_cellDarts.2 (hP.sameCutCell_of_farSides_eq hC
      (Setoid.trans' _ (hrep _ hu).2 (hfu.1 ▸ Setoid.symm' _ (hrep _ hv).2))
      (fun q₀ q₁ h₀ h₁ hne hsub => hvp ?_) hfu.2.symm)
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply,
      mem_parallelGaps]
    exact hP.isParallelGap_band hC h₀ h₁ hne
      (fun _ => hP.sameCurve_or_of_complement hC h₀ h₁ hsub)
      (hP.not_sameCutCell_seg_zero_of_complement hC hsub) (sameCutCell_seg_dartGap v)
  refine (Finset.card_le_mul_card_image S 120 hfiber).trans (Nat.mul_le_mul_left 120 ?_)
  calc (S.image key).card
      ≤ (C.coreCells.biUnion fun d => ({d} : Finset (Fin C.size)) ×ˢ
          (cellDarts d).powerset.powerset).card := by
        refine Finset.card_le_card fun k hk => ?_
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hr, hcell⟩ := hrep _ (Finset.mem_filter.1 he).2.1
        refine Finset.mem_biUnion.2 ⟨_, hr, Finset.mem_product.2
          ⟨Finset.mem_singleton_self _, Finset.mem_powerset.2 fun T hT => ?_⟩⟩
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hT
        rw [Finset.mem_powerset, ← cellDarts_eq_of_cellSetoid hcell]
        exact Finset.filter_subset _ _
    _ ≤ ∑ d ∈ C.coreCells, potentialBase * potentialBase ^ C.cellRank d := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d hd => ?_)
        rw [Finset.card_product, Finset.card_singleton, one_mul]
        exact (card_powerset_powerset_lt ((card_le_weight _).1.trans
            (hw d (Finset.mem_filter.1 hd).2.1))).le.trans
          (Nat.le_mul_of_pos_right _
            (Nat.pow_pos (Nat.lt_of_lt_of_le two_pos two_le_potentialBase)))
    _ = potentialBase * C.stagePotential := by rw [stagePotential, Finset.mul_sum]

end IsNormal

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

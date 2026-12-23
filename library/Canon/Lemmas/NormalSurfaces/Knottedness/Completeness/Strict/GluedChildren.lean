/-
The glued regions of the children of one prism.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Children
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PieceExcess

/-!
# The glued regions of the children of a piece

A glued region of a child of a prism has four darts, as the region in which it begins.  So the
darts of the one go onto those of the other, and a child has one glued region at most in each
region of its prism; nor has a cell more in a region that is glued to a prism.  When cutting keeps
the potential, the child of a core cell reaches each bridge, so a part of a side of a prism that
faces such a child holds the bridges of the side.

## Main results

* `Pattern.IsNormal.exists_sameRegion_apply_eq`.
* `Pattern.IsNormal.sameRegion_of_sameRegion_origin`,
  `Pattern.IsNormal.sameRegion_of_sameRegion_origin_glue`.
* `Pattern.KeepsPotential.exists_glued_across_bridge`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

open scoped Classical

/-- The darts of a glued region of the cut complex begin in one region. -/
theorem sameRegion_origin_of_glued {C : PatternedComplex} {P : C.Pattern}
    {w e : Fin (C.cut P).size} (hk : (C.cut P).kind w = .glued) (he : (C.cut P).SameRegion w e) :
    C.SameRegion (P.origin ((cutEquiv P).symm w)) (P.origin ((cutEquiv P).symm e)) := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate he
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective w
  have hne : ∀ p, v ≠ .beside p := fun p e => by
    rw [e, cut_kind] at hk
    cases hk
  rw [iterate_next_cutEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (P.sameRegion_origin_iterate hne n).1

namespace IsNormal

variable {C : PatternedComplex} {P : C.Pattern} (hP : P.IsNormal) (hC : C.IsSpherical)
  (hV : C.IsVertexCapped) (hB : C.IsBridgeless) {u : P.CutDart} (hd : ¬ C.IsCore (P.origin u))
include hP hC hV hB hd

/-- **A glued region of a child goes onto the region in which it begins**, by any map that sends
the glued darts of the child one to one to glued darts of their old regions. -/
theorem exists_sameRegion_apply_eq {f : Fin (C.cut P).size → Fin C.size}
    (hf : ∀ e ∈ cellDarts (cutEquiv P u), (C.cut P).kind e = .glued →
      C.SameRegion (P.origin ((cutEquiv P).symm e)) (f e) ∧
        f e ∈ cellDarts (P.origin u) ∧ C.kind (f e) = .glued)
    (hinj : Set.InjOn f {e | e ∈ cellDarts (cutEquiv P u) ∧ (C.cut P).kind e = .glued})
    {w : Fin (C.cut P).size} (hw : w ∈ cellDarts (cutEquiv P u))
    (hk : (C.cut P).kind w = .glued) {y : Fin C.size}
    (hy : C.SameRegion (P.origin ((cutEquiv P).symm w)) y) :
    ∃ e, (C.cut P).SameRegion w e ∧ f e = y := by
  obtain ⟨W, hW⟩ := not_not.1 fun h => hd (hP.isCore_origin hC hV hB h)
  obtain ⟨V, hV⟩ := not_not.1 hd
  obtain ⟨a, ha, -, -, hwa⟩ := hW.exists_mem_of_glued hw hk
  have hmem : ∀ e ∈ sideDarts a, (C.cut P).SameRegion w e ∧
      e ∈ cellDarts (cutEquiv P u) ∧ (C.cut P).kind e = .glued := fun e he => by
    have h := hwa.trans (sameRegion_of_mem_sideDarts he)
    exact ⟨h, PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
      (PatternedComplex.mem_cellDarts.1 hw) (cellSetoid_of_sameRegion h)),
      ((C.cut P).kind_eq_of_sameRegion h).trans hk⟩
  obtain ⟨hr, hcell, hk'⟩ := hf w hw hk
  obtain ⟨b, hb, -, -, hfb⟩ := hV.exists_mem_of_glued hcell hk'
  obtain ⟨e, he, hey⟩ := Finset.surj_on_of_inj_on_of_card_le
    (s := sideDarts a) (t := sideDarts b) (fun e _ => f e)
    (fun e he => hV.mem_sideDarts_of_sameRegion hb ((hfb.symm.trans hr.symm).trans
      ((sameRegion_origin_of_glued hk (hmem e he).1).trans
        (hf e (hmem e he).2.1 (hmem e he).2.2).1)))
    (fun e e' he he' h => hinj (hmem e he).2 (hmem e' he').2 h)
    (by rw [hV.card_sideDarts hb, hW.card_sideDarts ha])
    y (hV.mem_sideDarts_of_sameRegion hb ((hfb.symm.trans hr.symm).trans hy))
  exact ⟨e, (hmem e he).1, hey.symm⟩

/-- **A child has one glued region at most in each region of its prism.** -/
theorem sameRegion_of_sameRegion_origin {w w' : Fin (C.cut P).size}
    (hw : w ∈ cellDarts (cutEquiv P u)) (hw' : w' ∈ cellDarts (cutEquiv P u))
    (hk : (C.cut P).kind w = .glued) (hk' : (C.cut P).kind w' = .glued)
    (h : C.SameRegion (P.origin ((cutEquiv P).symm w)) (P.origin ((cutEquiv P).symm w'))) :
    (C.cut P).SameRegion w w' := by
  obtain ⟨f, hf, hinj⟩ := hP.exists_gluedDarts_injOn hC hV u
  obtain ⟨e, he, hfe⟩ := hP.exists_sameRegion_apply_eq hC hV hB hd hf hinj hw hk
    (h.trans (hf w' hw' hk').1)
  rw [← hinj ⟨PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
    (PatternedComplex.mem_cellDarts.1 hw) (cellSetoid_of_sameRegion he)),
    ((C.cut P).kind_eq_of_sameRegion he).trans hk⟩ ⟨hw', hk'⟩ hfe]
  exact he

omit hd in
include hB in
/-- **A cell has one glued region at most in each region that is glued to a prism.** -/
theorem sameRegion_of_sameRegion_origin_glue {x x' : Fin (C.cut P).size}
    (hd : ¬ C.IsCore (C.glue (P.origin ((cutEquiv P).symm x))))
    (hx : x ∈ cellDarts (cutEquiv P u)) (hx' : x' ∈ cellDarts (cutEquiv P u))
    (hk : (C.cut P).kind x = .glued) (hk' : (C.cut P).kind x' = .glued)
    (h : C.SameRegion (P.origin ((cutEquiv P).symm x)) (P.origin ((cutEquiv P).symm x'))) :
    (C.cut P).SameRegion x x' := by
  obtain ⟨f, hf, hinj⟩ := hP.exists_gluedDarts_injOn hC hV u
  set A : Finset (Fin (C.cut P).size) := {z | (C.cut P).SameRegion x z}
  set R : Finset (Fin C.size) := {z | C.SameRegion (P.origin ((cutEquiv P).symm x)) z}
  have hko : C.kind (P.origin ((cutEquiv P).symm x)) = .glued :=
    (C.kind_eq_of_sameRegion (hf x hx hk).1).symm.trans (hf x hx hk).2.2
  have hA : ∀ z ∈ A, z ∈ cellDarts (cutEquiv P u) ∧ (C.cut P).kind z = .glued ∧
      C.SameRegion (P.origin ((cutEquiv P).symm x)) (P.origin ((cutEquiv P).symm z)) :=
    fun z hz => by
    have hz := (Finset.mem_filter.1 hz).2
    exact ⟨PatternedComplex.mem_cellDarts.2 (Setoid.trans' _ (PatternedComplex.mem_cellDarts.1 hx)
      (cellSetoid_of_sameRegion hz)), ((C.cut P).kind_eq_of_sameRegion hz).trans hk,
      sameRegion_origin_of_glued hk hz⟩
  -- the old region has four darts at most, as it is glued to a side
  have hR : R.card ≤ 4 := by
    obtain ⟨V, hV⟩ := not_not.1 hd
    obtain ⟨b, hb, -, -, hgb⟩ := hV.exists_mem_of_glued
      (PatternedComplex.mem_cellDarts.2 (Setoid.refl' C.cellSetoid _)) ((C.kind_glue _).trans hko)
    rw [← hV.card_sideDarts hb]
    refine Finset.card_le_card_of_injOn C.glue (fun z hz => ?_)
      ((LeftInverse.injective C.glue_glue).injOn)
    exact hV.mem_sideDarts_of_sameRegion hb
      (hgb.symm.trans (sameRegion_glue hko (Finset.mem_filter.1 hz).2))
  -- the region of a glued dart has four darts at least, as it is glued to a side
  have hA4 : 4 ≤ A.card := by
    obtain ⟨v, hv⟩ : ∃ v, cutEquiv P v = x := (cutEquiv P).surjective x
    have hvk : P.cutKind v = .glued := by rwa [← cut_kind, hv]
    obtain ⟨c, hc, hc'⟩ := P.origin_cutGlue hvk
    have hnc : ¬ (C.cut P).IsCore ((C.cut P).glue x) := fun hcore => hd (by
      rw [← hv, cut_glue] at hcore
      have := hP.isCore_origin hC hV hB hcore
      rw [hc'] at this
      rw [← hv, Equiv.symm_apply_apply] at hko ⊢
      exact this.congr (Setoid.symm' _ (cellSetoid_glue_of_sameRegion hko hc)))
    obtain ⟨W, hW⟩ := not_not.1 hnc
    obtain ⟨a, ha, -, -, hga⟩ := hW.exists_mem_of_glued
      (PatternedComplex.mem_cellDarts.2 (Setoid.refl' (C.cut P).cellSetoid _))
      (((C.cut P).kind_glue x).trans hk)
    rw [← hW.card_sideDarts ha]
    refine Finset.card_le_card_of_injOn (C.cut P).glue (fun z hz => ?_)
      ((LeftInverse.injective (C.cut P).glue_glue).injOn)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := sameRegion_glue (((C.cut P).kind_glue x).trans hk)
      (hga.trans (sameRegion_of_mem_sideDarts hz))
    rwa [(C.cut P).glue_glue] at this
  by_contra hne
  have := Finset.card_le_card_of_injOn (s := insert x' A) (t := R) f (fun z hz => ?_)
    (hinj.mono fun z hz => ?_)
  · have hnot : x' ∉ A := fun hm => hne (Finset.mem_filter.1 hm).2
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact h.trans (hf z hx' hk').1
    · exact (hA z hz).2.2.trans (hf z (hA z hz).1 (hA z hz).2.1).1
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [⟨hx', hk'⟩, ⟨(hA z hz).1, (hA z hz).2.1⟩]

end IsNormal

/-- **A part of a side of a prism that faces the child of a core cell holds the bridges of the
side.** -/
theorem KeepsPotential.exists_glued_across_bridge {C : PatternedComplex} {P : C.Pattern}
    (hK : P.KeepsPotential) (hsteady : C.HasSteadyBridges) {u w : P.CutDart}
    (hd : ¬ C.IsCore (P.origin u)) (hwu : P.SameCutCell u w) (hwk : P.cutKind w = .glued)
    (hcore : (C.cut P).IsCore (cutEquiv P (P.cutGlue w))) {v : Fin C.size}
    (hv : C.SameRegion (P.origin w) v) (hb : C.IsBridge v) :
    ∃ x : Place P.count, x.1 = v ∧ P.SameCutCell u (.seg x) ∧
      P.SameCutCell u (P.cutFlip (.seg x)) := by
  obtain ⟨c, hc, hc'⟩ := P.origin_cutGlue hwk
  have hkc : C.kind c = .glued := (C.kind_eq_of_sameRegion (hc.symm.trans hv)).symm.trans hb.1
  have hgb : C.IsBridge (C.glue v) :=
    ⟨(C.kind_glue v).trans hb.1, (hsteady v hb.1).trans hb.2⟩
  have hgv : C.SameRegion (C.glue c) (C.glue v) := sameRegion_glue hkc (hc.symm.trans hv)
  obtain ⟨y, hy, hyK⟩ := hK.exists_seg_bridge (b := C.glue v) (u := P.cutGlue w)
    ⟨hcore, hc' ▸ Setoid.symm' _ (cellSetoid_of_sameRegion hgv)⟩ hgb
  have hwk' : (C.cut P).kind (cutEquiv P (P.cutGlue w)) = .glued := by
    rw [← cut_glue, (C.cut P).kind_glue, cut_kind, hwk]
  have hyk : (C.cut P).kind (cutEquiv P (.seg y)) = .glued := by
    rw [cut_kind]
    show C.kind y.1 = _
    rw [hy]
    exact hgb.1
  have hreg := hK.normal.sameRegion_of_sameRegion_origin_glue hK.spherical hK.capped hK.bridgeless
    (u := P.cutGlue w) (x := cutEquiv P (P.cutGlue w)) (x' := cutEquiv P (.seg y))
    (by
      rw [Equiv.symm_apply_apply, hc', C.glue_glue]
      exact fun h => hd (h.congr (Setoid.symm' _ (Setoid.trans' _ hwu.cellSetoid_origin
        (cellSetoid_of_sameRegion hc)))))
    (PatternedComplex.mem_cellDarts.2 (Setoid.refl' (C.cut P).cellSetoid _))
    (PatternedComplex.mem_cellDarts.2 hyK) hwk' hyk
    (by
      simp only [Equiv.symm_apply_apply]
      rw [hc']
      exact hgv.trans (hy.symm ▸ Perm.SameCycle.refl _ _))
  have hreg := sameRegion_glue hwk' hreg
  rw [← cut_glue, (C.cut P).glue_glue, cut_glue] at hreg
  have hcell : P.SameCutCell u (P.cutGlue (.seg y)) :=
    SameCutCell.trans hwu (cellSetoid_of_sameRegion hreg)
  rw [cutGlue, if_pos (hy.symm ▸ hgb.1)] at hcell
  refine ⟨_, (congrArg C.glue hy).trans (C.glue_glue v), hcell, SameCutCell.trans hcell ?_⟩
  rw [SameCutCell, ← cut_flip]
  exact circleSetoid_right (C.cut P).rot (C.cut P).flip _

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

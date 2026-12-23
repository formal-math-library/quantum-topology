/-
The cut cells where cutting keeps the potential.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PrismPieces

/-!
# Cuts that keep the potential

When cutting along a normal pattern keeps the potential, every core cell has one child in the core,
as complex as it and with as many glued darts at the core.  So that child reaches every bridge of
the cell, and through every glued region between core cells the children of both sides are glued.

## Main definitions

* `PatternedComplex.Pattern.IsCoreChild`, `PatternedComplex.Pattern.KeepsPotential`.

## Main results

* `PatternedComplex.Pattern.KeepsPotential.exists_seg_bridge`.
* `PatternedComplex.Pattern.KeepsPotential.exists_glued_children`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex} (P : C.Pattern)

/-- A core cell of the cut complex that comes from the cell of a dart. -/
def IsCoreChild (d : Fin C.size) (u : P.CutDart) : Prop :=
  (C.cut P).IsCore (cutEquiv P u) ∧ C.cellSetoid d (P.origin u)

/-- A normal pattern in a complex of small core cells that keeps the potential when cut along. -/
structure KeepsPotential : Prop where
  /-- The pattern is normal. -/
  normal : P.IsNormal
  /-- The cells are balls. -/
  spherical : C.IsSpherical
  /-- Every corner is on a lake or a cap. -/
  capped : C.IsVertexCapped
  /-- No edge has one region on both sides. -/
  bridgeless : C.IsBridgeless
  /-- The core cells are small. -/
  small : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120
  /-- The potential stays. -/
  eq : (C.cut P).stagePotential = C.stagePotential

namespace KeepsPotential

variable {P} (hP : P.KeepsPotential)
include hP

/-- A child of a cell is a child of each dart of the cell. -/
theorem isCore_of_isCoreChild {d : Fin C.size} {u : P.CutDart} (hu : P.IsCoreChild d u) :
    C.IsCore d :=
  (hP.normal.isCore_origin hP.spherical hP.capped hP.bridgeless hu.1).congr
    (Setoid.symm' _ hu.2)

/-- **Every core cell has a child of its rank.** -/
theorem exists_child {d : Fin C.size} (hd : C.IsCore d) :
    ∃ u, P.IsCoreChild d u ∧ (C.cut P).cellRank (cutEquiv P u) = C.cellRank d := by
  have h := hP.normal.isDescent_origin hP.spherical hP.capped hP.bridgeless hP.small
  by_contra hno
  have := h.stagePotential_le_and.2 ⟨d, hd, fun e he hde => ?_⟩
  · exact absurd hP.eq (Nat.ne_of_lt this)
  · obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
    have hr := h.rank _ he
    simp only [Equiv.symm_apply_apply] at hde hr
    rw [← cellRank_eq_of_cellSetoid hde] at hr
    exact hr.lt_of_ne fun e => hno ⟨u, ⟨he, hde⟩, e⟩

/-- **The children of a cell are one.** -/
theorem sameCutCell_of_isCoreChild {d : Fin C.size} {u v : P.CutDart} (hu : P.IsCoreChild d u)
    (hv : P.IsCoreChild d v) : P.SameCutCell u v := by
  have h := hP.normal.isDescent_origin hP.spherical hP.capped hP.bridgeless hP.small
  obtain ⟨w, hw, hrank⟩ := hP.exists_child (hP.isCore_of_isCoreChild hu)
  have key : ∀ v, P.IsCoreChild d v → P.SameCutCell w v := fun v hv => by
    refine h.unique _ _ hw.1 hv.1 ?_ ?_ <;> simp only [Equiv.symm_apply_apply]
    · exact Setoid.trans' _ (Setoid.symm' _ hw.2) hv.2
    · rw [hrank, cellRank_eq_of_cellSetoid hw.2]
  exact SameCutCell.trans (key u hu).symm (key v hv)

/-- A child has the rank of its cell. -/
theorem cellRank_eq_of_isCoreChild {d : Fin C.size} {u : P.CutDart} (hu : P.IsCoreChild d u) :
    (C.cut P).cellRank (cutEquiv P u) = C.cellRank d := by
  obtain ⟨w, hw, hrank⟩ := hP.exists_child (hP.isCore_of_isCoreChild hu)
  rw [← hrank]
  exact cellRank_eq_of_cellSetoid (hP.sameCutCell_of_isCoreChild hu hw)

/-- A child is as complex as its cell, with as many glued darts at the core. -/
theorem complexity_eq_of_isCoreChild {d : Fin C.size} {u : P.CutDart} (hu : P.IsCoreChild d u) :
    complexity (cellDarts (cutEquiv P u)) = complexity (cellDarts (P.origin u)) ∧
      ((C.cut P).coreGluedDarts (cutEquiv P u)).card = (C.coreGluedDarts (P.origin u)).card := by
  have hw := hP.small _ (hP.normal.isCore_origin hP.spherical hP.capped hP.bridgeless hu.1)
  refine complexity_eq_of_cellRank_eq hw
    ((hP.normal.weight_cut_le hP.spherical hP.capped hP.bridgeless hw).trans hw) ?_
  rw [hP.cellRank_eq_of_isCoreChild hu, cellRank_eq_of_cellSetoid hu.2]

/-- Beyond a curve of a child no bridge is left uncrossed. -/
theorem not_isBridge_of_mem_innerDarts {d : Fin C.size} {u : P.CutDart} (hu : P.IsCoreChild d u)
    {q : Point P.count} (hq : P.Bounds u q) {b : Fin C.size}
    (hb : b ∈ innerDarts (P.curveDarts q) (P.farSide u q)) : ¬ C.IsBridge b := by
  intro hbr
  have hw := hP.small _ (hP.normal.isCore_origin hP.spherical hP.capped hP.bridgeless hu.1)
  obtain ⟨hbT, hbX⟩ := Finset.mem_filter.1 hb
  obtain ⟨z, hzT, hzk, -, htail⟩ :=
    (hP.normal.complexity_cut_le hP.spherical hP.capped hP.bridgeless hw).2
      (hP.complexity_eq_of_isCoreChild hu).1 q hq
  obtain ⟨a, hba, hza, haX⟩ := htail b hbT
  have hka : C.kind a = .lake := (C.kind_eq_of_sameRegion hza).trans hzk
  rcases hba with rfl | rfl | rfl
  · exact RegionKind.noConfusion (hbr.1.symm.trans hka)
  · have h : C.kind (C.flip (C.rot (C.rot (C.rot b)))) = .lake := by
      rw [kind_flip_rot_rot, hka]
    rw [C.rot_rot_rot] at h
    exact RegionKind.noConfusion (hbr.2.symm.trans h)
  · rw [C.rot_rot_rot] at haX
    exact hbX haX

/-- **The child of a cell reaches each of its bridges.** -/
theorem exists_seg_bridge {b : Fin C.size} {u : P.CutDart} (hu : P.IsCoreChild b u)
    (hb : C.IsBridge b) : ∃ x : Place P.count, x.1 = b ∧ P.SameCutCell u (.seg x) :=
  (hP.normal.exists_seg_iff hP.spherical).2
    ⟨PatternedComplex.mem_cellDarts.2 (Setoid.symm' _ hu.2),
      fun _ hq hin => hP.not_isBridge_of_mem_innerDarts hu hq hin hb⟩

/-- **Between core cells the children are glued.** -/
theorem exists_glued_children {d : Fin C.size} (hk : C.kind d = .glued) {u v : P.CutDart}
    (hu : P.IsCoreChild d u) (hv : P.IsCoreChild (C.glue d) v) :
    ∃ w, P.SameCutCell u w ∧ P.cutKind w = .glued ∧ C.SameRegion (P.origin w) d ∧
      P.SameCutCell v (P.cutGlue w) := by
  obtain ⟨f, hf, hinj⟩ := hP.normal.exists_coreGluedDarts_injOn hP.spherical hP.capped
    (fun w hw => hP.normal.isCore_origin hP.spherical hP.capped hP.bridgeless hw) u
  have hd : d ∈ C.coreGluedDarts (P.origin u) := Finset.mem_filter.2
    ⟨PatternedComplex.mem_cellDarts.2 (Setoid.symm' _ hu.2), hk, hP.isCore_of_isCoreChild hv⟩
  obtain ⟨e, he, hde⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun e (_ : e ∈ (C.cut P).coreGluedDarts (cutEquiv P u)) => f e) (fun e he => (hf e he).2)
    (fun a b ha hb => hinj ha hb) (hP.complexity_eq_of_isCoreChild hu).2.ge d hd
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
  obtain ⟨hw, hwk, hwcore⟩ := Finset.mem_filter.1 he
  rw [cut_kind] at hwk
  rw [cut_glue] at hwcore
  have hreg : C.SameRegion (P.origin w) (f (cutEquiv P w)) := by
    simpa using (hf _ he).1
  refine ⟨w, PatternedComplex.mem_cellDarts.1 hw, hwk, ?_, ?_⟩
  · exact hde ▸ hreg
  · refine hP.sameCutCell_of_isCoreChild hv ⟨hwcore, ?_⟩
    obtain ⟨c, hc, hc'⟩ := P.origin_cutGlue hwk
    rw [hc']
    refine cellSetoid_glue_of_sameRegion hk ?_
    exact Perm.SameCycle.trans (hde ▸ hreg).symm hc

end KeepsPotential

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

/-
The ranks of the cells of a cut complex against those of their cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Children
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.StagePotential
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutSpherical

/-!
# Ranks in a cut complex

The glued darts of a cut cell go one to one to those of its old cell: a segment to its edge and an
arc to the rim edge before it on the far side. When the cells of the core come from the core, so do
the glued darts at the core; then no cell gains rank, one that keeps it is the only core cell of its
old cell, and the core cells of one old cell are few.

## Main results

* `PatternedComplex.Pattern.IsNormal.weight_cut_le`.
* `PatternedComplex.Pattern.IsNormal.exists_gluedDarts_injOn`,
  `PatternedComplex.Pattern.IsNormal.exists_coreGluedDarts_injOn`.
* `PatternedComplex.Pattern.IsNormal.isDescent_cut`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- The first entry of the census is no larger when the complexity is not. -/
theorem weight_le_of_complexity_le {C' : PatternedComplex} {K : Finset (Fin C.size)}
    {K' : Finset (Fin C'.size)} (hK : weight K ≤ 120)
    (h : complexity K' ≤ complexity K) : weight K' ≤ weight K := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := card_le_weight K
  simp only [complexity, censusCode] at h
  omega

/-- Glued regions go to glued regions, in one cell. -/
theorem cellSetoid_glue_of_sameRegion {d e : Fin C.size} (hk : C.kind d = .glued)
    (h : C.SameRegion d e) : C.cellSetoid (C.glue d) (C.glue e) := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate h
  clear h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    rw [iterate_succ_apply']
    refine Setoid.trans' _ ih (Setoid.symm' _ (cellSetoid_of_sameRegion ?_))
    have h₁ := C.next_glue_next (C.next^[n] d) ((kind_iterate_next n d).trans hk)
    have h₂ := (Perm.SameCycle.refl C.next (C.glue (C.next (C.next^[n] d)))).apply_right
    rw [next_apply, next_apply, h₁] at h₂
    exact h₂

namespace Pattern.IsNormal

variable {P : C.Pattern} (hP : P.IsNormal) (hC : C.IsSpherical)
include hP hC

/-- A cut cell weighs no more than its old cell. -/
theorem weight_cut_le (hV : C.IsVertexCapped) (hB : C.IsBridgeless) {u : P.CutDart}
    (hw : weight (cellDarts (P.origin u)) ≤ 120) :
    weight (cellDarts (cutEquiv P u)) ≤ weight (cellDarts (P.origin u)) :=
  weight_le_of_complexity_le hw (hP.complexity_cut_le hC hV hB hw).1

/-- **The glued darts go one to one to those of the old cell**, each within its old region. -/
theorem exists_gluedDarts_injOn (hV : C.IsVertexCapped) (u : P.CutDart) :
    ∃ f : Fin (C.cut P).size → Fin C.size,
      (∀ e ∈ cellDarts (cutEquiv P u), (C.cut P).kind e = .glued →
        C.SameRegion (P.origin ((cutEquiv P).symm e)) (f e) ∧
          f e ∈ cellDarts (P.origin u) ∧ C.kind (f e) = .glued) ∧
      Set.InjOn f {e | e ∈ cellDarts (cutEquiv P u) ∧ (C.cut P).kind e = .glued} := by
  let g : P.CutDart → Fin C.size := fun w =>
    match w with
    | .seg x => x.1
    | .along q => C.flip (C.rot (C.rot (P.arc q).1))
    | .beside q => q.1
  have hbounds : ∀ q, P.SameCutCell u (.along q) → P.Bounds u q := fun q h =>
    SameCutCell.trans h (sameCutCell_along_beside q)
  have hreg : ∀ w : P.CutDart, C.SameRegion (P.origin w) (g w) := by
    rintro (x | q | q)
    · exact Perm.SameCycle.refl _ _
    · refine (P.sameRegion_arc q).trans ?_
      have h₁ := (Perm.SameCycle.refl C.next (g (.along q))).apply_right
      simp only [g, next_flip_rot_rot] at h₁
      exact h₁.symm
    · exact Perm.SameCycle.refl _ _
  refine ⟨fun e => g ((cutEquiv P).symm e), fun e he hk => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
    simp only [Equiv.symm_apply_apply]
    have hwu : P.SameCutCell u w := PatternedComplex.mem_cellDarts.1 he
    rw [cut_kind] at hk
    have hk' : C.kind (P.origin w) = .glued := by
      rcases w with x | q | q <;> first | exact hk | cases hk
    exact ⟨hreg w, PatternedComplex.mem_cellDarts.2
      (Setoid.trans' _ hwu.cellSetoid_origin (cellSetoid_of_sameRegion (hreg w))),
      (C.kind_eq_of_sameRegion (hreg w)).trans hk'⟩
  · obtain ⟨v, rfl⟩ := (cutEquiv P).surjective a
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective b
    simp only [Equiv.symm_apply_apply] at hab
    obtain ⟨hv, hkv⟩ := ha
    obtain ⟨hw, hkw⟩ := hb
    rw [cut_kind] at hkv hkw
    have hv' : P.SameCutCell u v := PatternedComplex.mem_cellDarts.1 hv
    have hw' : P.SameCutCell u w := PatternedComplex.mem_cellDarts.1 hw
    have hinner : ∀ q, P.SameCutCell u (.along q) → C.kind q.1 = .glued →
        g (.along q) ∈ innerDarts (P.curveDarts q) (P.farSide u q) := by
      intro q hq hk
      have hs := P.sameCurve_arc q
      refine (hP.isCurveSide_farSide hC u q).flip_rot_rot_mem_inner hV (hP.isNormalCrossing q) ?_
        (fst_mem_curveDarts hs) ((P.kind_arc q).trans hk)
      exact (hP.bounds_flipPoint_iff hC (hbounds q hq) hs).1 (hbounds q hq).flipPoint_arc
    rcases v with x | q | q <;> rcases w with y | r | r <;>
      first | (simp [cutKind] at hkv; done) | (simp [cutKind] at hkw; done) | skip
    · exact congrArg (fun z => cutEquiv P (CutDart.seg z))
        (hP.eq_of_sameCutCell_seg hC (SameCutCell.trans (SameCutCell.symm hv') hw') hab)
    · exact absurd ((show x.1 = g (.along r) from hab) ▸ hinner r hw' hkw :
        x.1 ∈ innerDarts (P.curveDarts r) (P.farSide u r)) (hP.notMem_innerDarts_of_seg hC hv' r)
    · exact absurd ((show g (.along q) = y.1 from hab) ▸ hinner q hv' hkv :
        y.1 ∈ innerDarts (P.curveDarts q) (P.farSide u q)) (hP.notMem_innerDarts_of_seg hC hw' q)
    · have hd := C.rot.injective (C.rot.injective (C.flip.injective hab))
      have := hP.eq_of_bounds hC (hbounds q hv').flipPoint_arc (hbounds r hw').flipPoint_arc
        (by rw [fst_flipPoint, fst_flipPoint, hd])
      exact congrArg (fun z => cutEquiv P (CutDart.along z))
        (P.arc.injective (P.flipPoint.injective this))

/-- **The glued darts at the core go one to one to those of the old cell**, each within its old
region. -/
theorem exists_coreGluedDarts_injOn (hV : C.IsVertexCapped)
    (hcore : ∀ v : P.CutDart, (C.cut P).IsCore (cutEquiv P v) → C.IsCore (P.origin v))
    (u : P.CutDart) :
    ∃ f : Fin (C.cut P).size → Fin C.size,
      (∀ e ∈ (C.cut P).coreGluedDarts (cutEquiv P u),
        C.SameRegion (P.origin ((cutEquiv P).symm e)) (f e) ∧
          f e ∈ C.coreGluedDarts (P.origin u)) ∧
      Set.InjOn f ↑((C.cut P).coreGluedDarts (cutEquiv P u)) := by
  obtain ⟨f, hf, hinj⟩ := hP.exists_gluedDarts_injOn hC hV u
  refine ⟨f, fun e he => ?_, hinj.mono fun e he => ?_⟩
  swap
  · exact ⟨(Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2.1⟩
  obtain ⟨he, hk, hglue⟩ := Finset.mem_filter.1 he
  obtain ⟨hreg, hcell, hk'⟩ := hf e he hk
  refine ⟨hreg, Finset.mem_filter.2 ⟨hcell, hk', ?_⟩⟩
  obtain ⟨w, rfl⟩ := (cutEquiv P).surjective e
  rw [cut_kind] at hk
  rw [cut_glue] at hglue
  rw [Equiv.symm_apply_apply] at hreg
  obtain ⟨d, hd, hd'⟩ := P.origin_cutGlue hk
  have hc := hcore _ hglue
  rw [hd'] at hc
  exact hc.congr (cellSetoid_glue_of_sameRegion
    ((C.kind_eq_of_sameRegion (hd.symm.trans hreg)).symm.trans hk') (hd.symm.trans hreg))

/-- **Cutting along a normal pattern is a descent** when no core cell comes from a prism. -/
theorem isDescent_cut (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    (hcore : ∀ v : P.CutDart, (C.cut P).IsCore (cutEquiv P v) → C.IsCore (P.origin v)) :
    C.IsDescent (C' := C.cut P) fun e => P.origin ((cutEquiv P).symm e) := by
  have hsurj : ∀ e, ∃ v, cutEquiv P v = e := (cutEquiv P).surjective
  refine ⟨fun e he => ?_, fun e he => ?_, fun e e' he he' hee' heq => ?_, fun d => ?_⟩
  all_goals try obtain ⟨v, rfl⟩ := hsurj e
  · rw [Equiv.symm_apply_apply]
    exact hcore v he
  · rw [Equiv.symm_apply_apply]
    have hw₀ := hw _ (hcore v he)
    obtain ⟨f, hf, hinj⟩ := hP.exists_coreGluedDarts_injOn hC hV hcore v
    exact cellRank_le ((hP.weight_cut_le hC hV hB hw₀).trans hw₀)
      (hP.complexity_cut_le hC hV hB hw₀).1
      fun _ => Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).2) hinj
  · obtain ⟨w, rfl⟩ := hsurj e'
    simp only [Equiv.symm_apply_apply] at hee' heq
    have hw₀ := hw _ (hcore v he)
    by_contra h
    exact he' (hP.isPrismCell_of_complexity_eq hC (hC.cut P) hV hB hw₀
      (complexity_eq_of_cellRank_eq hw₀ ((hP.weight_cut_le hC hV hB hw₀).trans hw₀) heq).1 hee' h)
  · rcases ((C.cut P).coreCells.filter
      fun e => C.cellSetoid d (P.origin ((cutEquiv P).symm e))).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.card_empty]
      exact lt_of_lt_of_le two_pos two_le_potentialBase
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨he₀, hde₀⟩ := Finset.mem_filter.1 he₀
      obtain ⟨v₀, rfl⟩ := hsurj e₀
      rw [Equiv.symm_apply_apply] at hde₀
      have hd := (hcore v₀ (Finset.mem_filter.1 he₀).2.1).congr (Setoid.symm' _ hde₀)
      refine lt_of_le_of_lt (Finset.card_le_card_of_injOn
        (fun e => P.farSides ((cutEquiv P).symm e)) (fun e he => ?_) fun a ha b hb hab => ?_)
        (card_powerset_powerset_lt ((card_le_weight (cellDarts d)).1.trans (hw d hd)))
      · obtain ⟨-, hde⟩ := Finset.mem_filter.1 he
        simp only [Finset.mem_coe, Finset.mem_powerset]
        intro T hT
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hT
        rw [Finset.mem_powerset, cellDarts_eq_of_cellSetoid hde]
        exact Finset.filter_subset _ _
      · obtain ⟨hac, hda⟩ := Finset.mem_filter.1 ha
        obtain ⟨hbc, hdb⟩ := Finset.mem_filter.1 hb
        obtain ⟨v, rfl⟩ := hsurj a
        obtain ⟨w, rfl⟩ := hsurj b
        simp only [Equiv.symm_apply_apply] at hab hda hdb
        refine eq_of_mem_coreCells hac hbc (hP.sameCutCell_of_farSides_eq hC
          (Setoid.trans' _ (Setoid.symm' _ hda) hdb) (fun q₀ q₁ h₀ h₁ hne hsub => ?_) hab)
        exact (Finset.mem_filter.1 hbc).2.1
          (hP.isBesidePrism_of_complement hC (hC.cut P) h₀ h₁ hne hsub).isPrismCell

end Pattern.IsNormal

end NormalSurfaces.Knottedness.PatternedComplex

/-
The stretched map on the thickening and the tethers which it carries.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.RootWalks
import Canon.Lemmas.Surface.FatGraph.Gluing.Stretch

/-!
# The pushed tethers

The stretched map, read on the thickening, carries a regular point of a short side to the place
of its first strand.  The tether of the point pushed forward and the tether of the image make a
path from the image of a root to a root, and up to homotopy it does not depend on the point.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.FatMap.Folding.stretchOff`: the stretched map off the punctures.
* `Surface.FatGraph.FatMap.Folding.Identification.push`, `tailPath`.

## Main results

* `Surface.FatGraph.FatMap.Folding.exists_regular_strands`.
* `Surface.FatGraph.FatMap.Folding.Identification.sameClass_tailPath`.
-/

noncomputable section

open Set unitInterval
open scoped Topology Classical

namespace Surface

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G}

section

variable (R : g.Folding)

/-- The stretched map off the punctures. -/
def stretchOff : ↥(R.puncturesᶜ) ≃ₜ ↥(R.puncturesᶜ) :=
  R.stretch.subtype fun x => not_congr
    ⟨fun h => R.image_stretch_punctures ▸ mem_image_of_mem _ h,
      fun h => by
        rw [← R.image_stretch_punctures] at h
        obtain ⟨y, hy, e⟩ := h
        rwa [← R.stretch.injective e]⟩

theorem coe_stretchOff (x : ↥(R.puncturesᶜ)) :
    (R.stretchOff x : R.panels.Space) = R.stretch x :=
  rfl

/-- The stretched map carries a point to its image. -/
theorem stretch_spot {p q : RectPoint G} (hp : R.InRect p) (h : R.IsImage p q) :
    R.stretch (R.spot p) = R.spot q := by
  rw [R.spot_of_inRect hp, R.spot_of_inRect (R.inRect_of_isImage hp h),
    R.stretch_point hp _ h]

theorem strandPoint_mem {s : g.Strands} {t : ℝ} (ht : t ∈ Ioo 0 (R.wid s.1)) :
    (R.strandPoint s t).2 ∈ Ioo 0 (R.wid (R.strandPoint s t).1) :=
  ⟨add_pos_of_nonneg_of_pos (R.widthBefore_nonneg s) (div_pos ht.1 R.r_pos),
    lt_of_lt_of_le (add_lt_add_right (div_lt_div_of_pos_right ht.2 R.r_pos) _)
      (R.widthBefore_add_le s)⟩

/-- A regular point of a short side and the regular places of its strands, with the other end. -/
theorem exists_regular_strands (d : G.Dart) {B : Set ℝ} (hB : B.Finite) :
    ∃ y, y ∉ B ∧ R.IsRegular (d, y) ∧ R.IsRegular (G.τ d, R.wid d - y) ∧ ∀ s : g.Strands,
      (s.1 = d → R.IsRegular (R.strandPoint s y)) ∧
      (s.1 = G.τ d → R.IsRegular (R.strandPoint s (R.wid d - y))) := by
  have hr := R.r_pos
  have fin : ∀ (e : G.Dart) (a b : ℝ), b ≠ 0 →
      {y | a + b * y ∈ Icc 0 (R.wid e) ∧ R.cross.height e (a + b * y) ∈ R.levels}.Finite := by
    intro e a b hb
    refine ((R.finite_levels.biUnion fun h _ =>
      (R.cross.line R.wid_pos e).finite_level h 0 (R.wid e)).preimage (f := fun y => a + b * y)
        fun u _ v _ h => mul_left_cancel₀ hb (add_left_cancel h)).subset ?_
    exact fun y hy => mem_iUnion₂.2 ⟨_, hy.2, hy.1, rfl⟩
  have hr' : R.r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  set bad : Set ℝ := B ∪
    {y | R.wid d + -1 * y ∈ Icc 0 (R.wid (G.τ d)) ∧
      R.cross.height (G.τ d) (R.wid d + -1 * y) ∈ R.levels} ∪
    ⋃ s : g.Strands,
      {y | g.widthBefore R.wid R.r s + R.r⁻¹ * y ∈ Icc 0 (R.wid s.over) ∧
        R.cross.height s.over (g.widthBefore R.wid R.r s + R.r⁻¹ * y) ∈ R.levels} ∪
      {y | g.widthBefore R.wid R.r s + R.wid d / R.r + -R.r⁻¹ * y ∈ Icc 0 (R.wid s.over) ∧
        R.cross.height s.over (g.widthBefore R.wid R.r s + R.wid d / R.r + -R.r⁻¹ * y) ∈
          R.levels}
    with hbad
  obtain ⟨y, hy, hyb⟩ := R.exists_regular d (B := bad) ((hB.union (fin _ _ _ (by norm_num))).union
    (finite_iUnion fun s => (fin _ _ _ hr').union (fin _ _ _ (neg_ne_zero.2 hr'))))
  simp only [hbad, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and] at hyb
  obtain ⟨⟨hyB, hyτ⟩, hys⟩ := hyb
  obtain ⟨h0, h1⟩ := hy.1
  have hτ : R.wid d - y ∈ Ioo 0 (R.wid (G.τ d)) := by
    rw [R.isLength_wid.2]
    exact ⟨sub_pos.2 h1, sub_lt_self _ h0⟩
  refine ⟨y, hyB, hy, ⟨hτ, ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · have e : R.wid d - y = R.wid d + -1 * y := by ring
    have hm := Ioo_subset_Icc_self hτ
    simp only [e] at hm ⊢
    exact hyτ hm
  · intro hs
    have hm := R.strandPoint_mem (s := s) (t := y) (hs.symm ▸ hy.1)
    refine ⟨hm, ?_⟩
    have h := Ioo_subset_Icc_self hm
    simp only [strandPoint, div_eq_inv_mul] at h ⊢
    exact (hys s).1 h
  · intro hs
    have hm := R.strandPoint_mem (s := s) (t := R.wid d - y) (hs.symm ▸ hτ)
    refine ⟨hm, ?_⟩
    have h := Ioo_subset_Icc_self hm
    have e : (R.wid d - y) / R.r = R.wid d / R.r + -R.r⁻¹ * y := by ring
    simp only [strandPoint, e, ← add_assoc] at h ⊢
    exact (hys s).2 h

end

namespace Identification

variable {R : g.Folding} (J : R.Identification)

/-- The stretched map on the thickening. -/
def push : C(G.blowUp.Thickening, G.blowUp.Thickening) :=
  (J.map : C(↥(R.puncturesᶜ), G.blowUp.Thickening)).comp
    ((R.stretchOff : C(↥(R.puncturesᶜ), ↥(R.puncturesᶜ))).comp
      (J.map.symm : C(G.blowUp.Thickening, ↥(R.puncturesᶜ))))

theorem push_map (x : ↥(R.puncturesᶜ)) : J.push (J.map x) = J.map (R.stretchOff x) := by
  simp [push]

theorem push_sidePoint {d : G.Dart} {t : ℝ} (ha : R.IsRegular (d, t))
    (hb : R.IsRegular (R.strandPoint (g.first d) t)) :
    J.push (J.map (sidePoint ha)) = J.map (sidePoint hb) := by
  rw [J.push_map]
  exact congrArg J.map (Subtype.ext (R.stretch_spot ha.inRect (R.isImage_shortPt (d, t))))

variable [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening]

theorem tether_congr {a b : G.Dart × ℝ} (ha : R.IsRegular a) (hb : R.IsRegular b) (h : a = b) :
    (J.tether ha).SameClass (J.tether hb) := by
  subst h
  exact Path.SameClass.refl _

/-- The tether of a point pushed forward, backwards, and the tether of its image. -/
def tailPathAt {d : G.Dart} {t : ℝ} (ha : R.IsRegular (d, t))
    (hb : R.IsRegular (R.strandPoint (g.first d) t)) :
    Path (J.push (G.cover d (rootPt d 0)))
      (G.cover (g.first d).over (rootPt (g.first d).over 0)) :=
  ((J.tether ha).map J.push.continuous).symm.trans
    ((J.tether hb).cast (J.push_sidePoint ha hb) rfl)

/-- The path for one such point. -/
def tailPath (d : G.Dart) :
    Path (J.push (G.cover d (rootPt d 0)))
      (G.cover (g.first d).over (rootPt (g.first d).over 0)) :=
  J.tailPathAt (R.exists_regular_strands d finite_empty).choose_spec.2.1
    (((R.exists_regular_strands d finite_empty).choose_spec.2.2.2 (g.first d)).1 rfl)

/-- The pushed tethers do not depend on the point. -/
theorem sameClass_tailPath {d : G.Dart} {t : ℝ} (ha : R.IsRegular (d, t))
    (hb : R.IsRegular (R.strandPoint (g.first d) t)) :
    (J.tailPathAt ha hb).SameClass (J.tailPath d) := by
  set o := (g.first d).over
  set w := g.widthBefore R.wid R.r (g.first d)
  have hr := R.r_pos
  have hd := R.wid_pos d
  have ho := R.len_pos o
  have hlen : R.len o ≤ R.r * R.len d := by
    have := R.before_add_len_le_mul (g.first d)
    rwa [R.before_first, zero_add] at this
  have hq1 : R.len o / (2 * R.r) ∈ Ioo 0 (R.len d) := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hr (R.len_pos d)]
  have hq2 : R.wid d / 2 ∈ Ioo 0 (R.wid d) := ⟨half_pos hd, half_lt_self hd⟩
  have hq1' : R.len o / 2 ∈ Ioo 0 (R.len o) := ⟨half_pos ho, half_lt_self ho⟩
  have hq2' : w + R.wid d / 2 / R.r ∈ Ioo 0 (R.wid o) :=
    R.strandPoint_mem (s := g.first d) hq2
  obtain ⟨π₁, hπ₁⟩ := J.exists_toInner (e := d)
    (q := (R.len o / (2 * R.r), R.wid d / 2)) hq1 hq2
  obtain ⟨π₂, hπ₂⟩ := J.exists_toInner (e := o)
    (q := (R.len o / 2, w + R.wid d / 2 / R.r)) hq1' hq2'
  have key : ∀ {t : ℝ} (ha : R.IsRegular (d, t))
      (hb : R.IsRegular (R.strandPoint (g.first d) t)),
      (((J.tether ha).map J.push.continuous).trans (π₁.map J.push.continuous)).SameClass
        ((J.tether hb).trans π₂) := by
    intro t ha hb
    let p : R.chamber d {(0, t)} := ⟨(0, t), .inr ⟨rfl, .inl ⟨rfl, ha⟩⟩⟩
    let r : R.chamber d {(0, t)} := ⟨(R.len o / (2 * R.r), R.wid d / 2), .inl ⟨hq1, hq2⟩⟩
    let p' : R.chamber o {(0, w + t / R.r)} := ⟨(0, w + t / R.r), .inr ⟨rfl, .inl ⟨rfl, hb⟩⟩⟩
    let r' : R.chamber o {(0, w + t / R.r)} :=
      ⟨(R.len o / 2, w + R.wid d / 2 / R.r), .inl ⟨hq1', hq2'⟩⟩
    let γ := chamberSegment (R := R) (Set.injOn_singleton _ _) p r
    let γ' := chamberSegment (R := R) (Set.injOn_singleton _ _) p' r'
    rw [← Path.map_trans]
    refine ((hπ₁ t ha p r rfl rfl γ).symm.image J.push).trans (Path.SameClass.trans
      (Path.sameClass_of_forall fun u => ?_) (hπ₂ (w + t / R.r) hb p' r' rfl rfl γ'))
    show J.push (J.map (R.chamberMap d _ (γ u))) = J.map (R.chamberMap o _ (γ' u))
    rw [J.push_map]
    refine congrArg J.map (Subtype.ext (R.stretch_spot (chamber_inRect (γ u).2) ?_))
    refine ⟨g.first d, rfl, ?_, ?_⟩
    · simp only [γ, p, r, chamberSegment, Path.coe_mk', ContinuousMap.coe_mk,
        AffineMap.lineMap_apply_module, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
        zero_add, R.before_first, sub_zero, mem_Icc]
      have e : R.r * ((u : ℝ) * (R.len o / (2 * R.r))) = u * (R.len o / 2) := by field_simp
      rw [e]
      exact ⟨mul_nonneg u.2.1 hq1'.1.le,
        (mul_le_of_le_one_left hq1'.1.le u.2.2).trans hq1'.2.le⟩
    · refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
        simp [γ, γ', p, r, p', r', chamberSegment, AffineMap.lineMap_apply_module, w,
          R.before_first]
      · field_simp
      · ring
  have hy := (R.exists_regular_strands d finite_empty).choose_spec
  exact (key ha hb).swap.trans (key hy.2.1 ((hy.2.2.2 (g.first d)).1 rfl)).swap.symm

end Identification

end Folding

end FatMap

end FatGraph

end Surface

end

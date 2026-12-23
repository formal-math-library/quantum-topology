import Canon.Other.Proofs.Lemmas.Knot.Alexander.SlabOuter
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Freezing a shear near the ends of a slab

The shear of a slab is made constant in the height near the two ends, where the surface is
vertical. Then the caps at the bordering circles are standard in the coordinates at those circles,
and the rest of the surface is still a graph over the plane.

## Main definitions

* `Canon.Alexander.Slicing.SlabShear.freeze`, `Canon.Alexander.Slicing.SlabShear.frozen`

## Main results

* `Canon.Alexander.Slicing.SlabShear.mem_trimmed_cases`
* `Canon.Alexander.Slicing.SlabShear.image_frozen_caps`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- The time change that stops up to half the width and is the identity beyond the width. -/
def freezeStep (w t : ℝ) : ℝ := t * Real.smoothTransition ((t - w / 2) / (w / 2))

variable {w t : ℝ}

/-- The time change is smooth. -/
lemma contDiff_freezeStep (w : ℝ) : ContDiff ℝ ∞ (freezeStep w) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

/-- It vanishes up to half the width. -/
lemma freezeStep_of_le (hw : 0 < w) (ht : t ≤ w / 2) : freezeStep w t = 0 :=
  mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

/-- It is the identity beyond the width. -/
lemma freezeStep_of_ge (hw : 0 < w) (ht : w ≤ t) : freezeStep w t = t := by
  rw [freezeStep, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    mul_one]

/-- Its derivative is nonnegative, positive after half the width and one beyond the width. -/
lemma deriv_freezeStep (hw : 0 < w) (t : ℝ) :
    0 ≤ deriv (freezeStep w) t ∧ (w / 2 < t → 0 < deriv (freezeStep w) t) ∧
      (w ≤ t → deriv (freezeStep w) t = 1) := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - w / 2) / (w / 2))
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hd : deriv (freezeStep w) t = σ t + t * deriv σ t := by
    have h := (hasDerivAt_id t).mul (hσ.differentiable (by simp) t).hasDerivAt
    simp only [one_mul] at h
    exact h.deriv
  have hσ' : 0 ≤ deriv σ t := Monotone.deriv_nonneg fun a b hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  rw [hd]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rcases le_or_gt t 0 with h | h
    · have hz : deriv σ t = 0 := IsLocalMin.deriv_eq_zero (by
        refine Eventually.of_forall fun b => ?_
        show σ t ≤ σ b
        rw [show σ t = 0 from Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
        exact Real.smoothTransition.nonneg _)
      rw [hz, mul_zero, add_zero]
      exact Real.smoothTransition.nonneg _
    · exact add_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg h.le hσ')
  · exact add_pos_of_pos_of_nonneg
      (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)))
      (mul_nonneg (by linarith) hσ')
  · have h1 : σ t = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    have hz : deriv σ t = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun b => by
      show σ b ≤ σ t
      rw [h1]
      exact Real.smoothTransition.le_one _)
    rw [hz, mul_zero, add_zero, h1]

/-- It is monotone. -/
lemma monotone_freezeStep (hw : 0 < w) : Monotone (freezeStep w) :=
  monotone_of_deriv_nonneg ((contDiff_freezeStep w).differentiable (by simp))
    fun t => (deriv_freezeStep hw t).1

/-- It is positive after half the width. -/
lemma freezeStep_pos (hw : 0 < w) (ht : w / 2 < t) : 0 < freezeStep w t :=
  mul_pos (by linarith) (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)))

namespace Slicing.SlabShear

variable {S : Set (ℂ × ℝ)} {D : Slicing S} {T : Set (ℂ × ℝ)} (P : D.SlabShear T)
  {j : Fin D.numCircles}

/-- The height changed to stop near the ends of the slab. -/
def freeze (z : ℝ) : ℝ :=
  freezeStep D.width (z - P.bottom) - freezeStep D.width (P.top - z) + (P.bottom + P.top - z)

/-- The changed height is smooth. -/
lemma contDiff_freeze : ContDiff ℝ ∞ P.freeze :=
  (((contDiff_freezeStep _).comp (contDiff_id.sub contDiff_const)).sub
    ((contDiff_freezeStep _).comp (contDiff_const.sub contDiff_id))).add
      (contDiff_const.sub contDiff_id)

/-- Near the bottom only the lower step acts. -/
lemma freeze_bottom {z : ℝ} (hz : z - P.bottom ≤ D.width) :
    P.freeze z = P.bottom + freezeStep D.width (z - P.bottom) := by
  rw [freeze, freezeStep_of_ge D.width_pos (show D.width ≤ P.top - z by linarith [P.gap])]
  ring

/-- Near the top only the upper step acts. -/
lemma freeze_top {z : ℝ} (hz : P.top - z ≤ D.width) :
    P.freeze z = P.top - freezeStep D.width (P.top - z) := by
  rw [freeze, freezeStep_of_ge D.width_pos (show D.width ≤ z - P.bottom by linarith [P.gap])]
  ring

/-- In the middle it is the height. -/
lemma freeze_middle {z : ℝ} (h : D.width ≤ z - P.bottom) (h' : D.width ≤ P.top - z) :
    P.freeze z = z := by
  rw [freeze, freezeStep_of_ge D.width_pos h, freezeStep_of_ge D.width_pos h']
  ring

/-- Between the two stops the derivative is positive. -/
lemma deriv_freeze_pos {z : ℝ}
    (hz : z ∈ Ioo (P.bottom + D.width / 2) (P.top - D.width / 2)) : 0 < deriv P.freeze z := by
  have hw := D.width_pos
  have hd : HasDerivAt P.freeze (deriv (freezeStep D.width) (z - P.bottom) * 1 -
      deriv (freezeStep D.width) (P.top - z) * -1 + -1) z :=
    ((((contDiff_freezeStep _).differentiable (by simp) _).hasDerivAt.comp z
      ((hasDerivAt_id z).sub_const _)).sub
      (((contDiff_freezeStep _).differentiable (by simp) _).hasDerivAt.comp z
        ((hasDerivAt_id z).const_sub _))).add ((hasDerivAt_id z).const_sub _)
  rw [hd.deriv]
  rcases le_or_gt D.width (P.top - z) with h | h
  · rw [(deriv_freezeStep hw _).2.2 h]
    linarith [(deriv_freezeStep hw (z - P.bottom)).2.1 (by linarith [hz.1])]
  · rw [(deriv_freezeStep hw _).2.2 (show D.width ≤ z - P.bottom by linarith [P.gap])]
    linarith [(deriv_freezeStep hw (P.top - z)).2.1 (by linarith [hz.2])]

/-- Between the two stops the changed height is strictly monotone. -/
lemma strictMonoOn_freeze :
    StrictMonoOn P.freeze (Icc (P.bottom + D.width / 2) (P.top - D.width / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) P.contDiff_freeze.continuous.continuousOn
    fun z hz => P.deriv_freeze_pos (by simpa using hz)

/-- The values at the two stops are the ends. -/
lemma freeze_stops : P.freeze (P.bottom + D.width / 2) = P.bottom ∧
    P.freeze (P.top - D.width / 2) = P.top := by
  have hw := D.width_pos
  constructor
  · rw [P.freeze_bottom (by linarith), freezeStep_of_le hw (by linarith), add_zero]
  · rw [P.freeze_top (by linarith), freezeStep_of_le hw (by linarith), sub_zero]

/-- Between the two stops the changed height is strictly inside the slab. -/
lemma freeze_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (P.bottom + D.width / 2) (P.top - D.width / 2)) :
    P.freeze z ∈ Ioo P.bottom P.top := by
  obtain ⟨h1, h2⟩ := P.freeze_stops
  have hle : P.bottom + D.width / 2 ≤ P.top - D.width / 2 := by linarith [P.gap, D.width_pos]
  have a := P.strictMonoOn_freeze (left_mem_Icc.2 hle) (Ioo_subset_Icc_self hz) hz.1
  have b := P.strictMonoOn_freeze (Ioo_subset_Icc_self hz) (right_mem_Icc.2 hle) hz.2
  rw [h1] at a
  rw [h2] at b
  exact ⟨a, b⟩

/-- In the coordinates at a bordering circle the changed height is the step. -/
lemma freeze_side (hj : D.Borders T j) (ht : t ≤ D.width) :
    P.freeze (D.height j + D.side T j * t) = D.height j + D.side T j * freezeStep D.width t := by
  rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2]
  · rw [P.freeze_bottom (by linarith)]
    simp
  · rw [P.freeze_top (by linarith)]
    rw [show P.top - (P.top + -1 * t) = t by ring]
    ring

/-- The horizontal diffeomorphisms of the shear at the changed heights. -/
def frozen : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toEquiv :=
    { toFun := fun p => (P.plane (P.freeze p.2) p.1, p.2)
      invFun := fun p => ((P.plane (P.freeze p.2)).symm p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  contMDiff_toFun := ((contDiff_fst.comp (P.shear.contDiff.comp (contDiff_fst.prodMk
    (P.contDiff_freeze.comp contDiff_snd)))).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.comp (P.shear.symm.contDiff.comp (contDiff_fst.prodMk
    (P.contDiff_freeze.comp contDiff_snd)))).prodMk contDiff_snd).contMDiff

/-- The frozen shear at the changed height is the shear. -/
lemma shear_freeze (p : ℂ × ℝ) :
    P.shear (p.1, P.freeze p.2) = ((P.frozen p).1, P.freeze p.2) :=
  P.shear_apply _

/-- At a circle the frozen shear is the frame up to half the width. -/
lemma frozen_frame (hj : D.Borders T j) (y : ℂ) (ht : t ≤ D.width / 2) :
    P.frozen (D.chart j y, D.height j + D.side T j * t) = P.frame j (y, t) := by
  show (P.plane (P.freeze (D.height j + D.side T j * t)) (D.chart j y), _) = _
  rw [P.freeze_side hj (by linarith [D.width_pos]), freezeStep_of_le D.width_pos ht, mul_zero,
    add_zero]
  rfl

/-- The bordering circles' half collars at heights beside the ends. -/
lemma collar_subset_piece (P : D.SlabShear T) (hj : D.Borders T j) {y : ℂ} (hy : ‖y‖ = 1)
    (ht : t ∈ Ioc 0 D.width) :
    (D.chart j y, D.height j + D.side T j * t) ∈ T := by
  rcases P.side_of_borders hj with ⟨e1, -, h⟩ | ⟨e1, -, h⟩ <;> rw [e1] <;>
    refine h ⟨⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩, ?_⟩
  · simpa using ht
  · simp only [neg_mul, one_mul, add_sub_cancel_left, mem_Ico]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- A point of the piece within the width of an end is in the collar of a bordering circle. -/
lemma exists_borders_collar {p : ℂ × ℝ} (hp : p ∈ T)
    (h : p.2 - P.bottom ≤ D.width ∨ P.top - p.2 ≤ D.width) :
    ∃ j y t, D.Borders T j ∧ ‖y‖ = 1 ∧ t ∈ Ioc 0 D.width ∧
      p = (D.chart j y, D.height j + D.side T j * t) := by
  have hs : P.bottom < p.2 ∧ p.2 < P.top := P.mem_slab p hp
  have hS := P.piece.subset hp
  rcases h with h | h
  · obtain ⟨j, hj, ⟨y, hy, e⟩, hd⟩ := D.exists_collar P.index_lt.le hS
      (show |p.2 - P.bottom| ≤ _ by rw [abs_of_nonneg (by linarith)]; exact h)
    have hh : D.height j = P.bottom := by rw [height, hj]; rfl
    have hu : D.upper j ⊆ T := (P.piece.upper_or j).resolve_right fun hd =>
      disjoint_left.1 hd ⟨⟨y, hy, e⟩, by rw [hh]; exact ⟨by linarith, h⟩⟩ hp
    refine ⟨j, y, p.2 - P.bottom, Or.inl hu, mem_sphere_zero_iff_norm.1 hy,
      ⟨by linarith, h⟩, Prod.ext e.symm ?_⟩
    simp [side, hu, hh]
  · obtain ⟨j, hj, ⟨y, hy, e⟩, hd⟩ := D.exists_collar (show P.index + 1 ≤ _ from P.index_lt) hS
      (show |p.2 - P.top| ≤ _ by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h)
    have hh : D.height j = P.top := by rw [height, hj]; rfl
    have hl : D.lower j ⊆ T := (P.piece.lower_or j).resolve_right fun hd =>
      disjoint_left.1 hd ⟨⟨y, hy, e⟩, by rw [hh]; exact ⟨by linarith, by linarith⟩⟩ hp
    rcases P.side_of_borders (Or.inr hl) with ⟨-, e2, -⟩ | ⟨e1, -, -⟩
    · linarith [P.gap, D.width_pos]
    · refine ⟨j, y, P.top - p.2, Or.inr hl, mem_sphere_zero_iff_norm.1 hy,
        ⟨by linarith, by linarith⟩, Prod.ext e.symm ?_⟩
      rw [e1, hh]
      ring

/-- Between the stops the piece is the same at a height and at the changed height. -/
lemma mem_piece_freeze_iff {p : ℂ × ℝ}
    (hp : p.2 ∈ Ioo (P.bottom + D.width / 2) (P.top - D.width / 2)) :
    (p.1, P.freeze p.2) ∈ T ↔ p ∈ T := by
  have hw := D.width_pos
  have key : ∀ q : ℂ × ℝ, ∀ z, q ∈ T → |z - q.2| < D.width →
      (q.2 - P.bottom ≤ D.width ∧ z - P.bottom ∈ Ioc 0 D.width ∨
        P.top - q.2 ≤ D.width ∧ P.top - z ∈ Ioc 0 D.width) → (q.1, z) ∈ T := by
    intro q z hq _ h
    rcases h with ⟨h, hz⟩ | ⟨h, hz⟩
    · obtain ⟨j, y, t, hj, hy, ht, rfl⟩ := P.exists_borders_collar hq (Or.inl h)
      rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
      · have := P.collar_subset_piece hj hy hz
        rw [e1, e2, one_mul, add_sub_cancel] at this
        exact this
      · rw [e1, e2] at h
        linarith [P.gap, ht.2]
    · obtain ⟨j, y, t, hj, hy, ht, rfl⟩ := P.exists_borders_collar hq (Or.inr h)
      rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
      · rw [e1, e2] at h
        linarith [P.gap, ht.2]
      · have := P.collar_subset_piece hj hy hz
        rw [e1, e2, show P.top + -1 * (P.top - z) = z by ring] at this
        exact this
  obtain ⟨hf1, hf2⟩ := P.freeze_mem_Ioo hp
  have hbot : p.2 - P.bottom ≤ D.width → P.freeze p.2 - P.bottom ≤ D.width := fun h => by
    rw [P.freeze_bottom h, add_sub_cancel_left]
    exact (monotone_freezeStep hw h).trans_eq (freezeStep_of_ge hw le_rfl)
  have htop : P.top - p.2 ≤ D.width → P.top - P.freeze p.2 ≤ D.width := fun h => by
    rw [P.freeze_top h, sub_sub_cancel]
    exact (monotone_freezeStep hw h).trans_eq (freezeStep_of_ge hw le_rfl)
  rcases le_or_gt (p.2 - P.bottom) D.width with h | h
  · have h2 := hbot h
    constructor <;> intro hq
    · exact key (p.1, P.freeze p.2) p.2 hq (abs_sub_lt_iff.2 ⟨by linarith, by linarith [hp.1]⟩)
        (Or.inl ⟨h2, by linarith [hp.1], h⟩)
    · exact key p _ hq (abs_sub_lt_iff.2 ⟨by linarith [hp.1], by linarith⟩)
        (Or.inl ⟨h, by linarith, h2⟩)
  rcases le_or_gt (P.top - p.2) D.width with h' | h'
  · have h2 := htop h'
    constructor <;> intro hq
    · exact key (p.1, P.freeze p.2) p.2 hq (abs_sub_lt_iff.2 ⟨by linarith [hp.2], by linarith⟩)
        (Or.inr ⟨h2, by linarith [hp.2], h'⟩)
    · exact key p _ hq (abs_sub_lt_iff.2 ⟨by linarith, by linarith [hp.2]⟩)
        (Or.inr ⟨h', by linarith, h2⟩)
  · rw [P.freeze_middle h.le h'.le]

/-- A point of the trimmed piece is in a vertical collar or over the region between the stops. -/
theorem mem_trimmed_cases {p : ℂ × ℝ} (hp : p ∈ D.trimmed T) :
    (∃ j y t, D.Borders T j ∧ ‖y‖ = 1 ∧ t ∈ Icc (D.depth j) (D.width / 2) ∧
      p = (D.chart j y, D.height j + D.side T j * t)) ∨
    (p.2 ∈ Ioo (P.bottom + D.width / 2) (P.top - D.width / 2) ∧
      (p.1, P.freeze p.2) ∈ T) := by
  by_cases hm : p.2 ∈ Ioo (P.bottom + D.width / 2) (P.top - D.width / 2)
  · exact Or.inr ⟨hm, (P.mem_piece_freeze_iff hm).2 hp.1⟩
  obtain ⟨hs1, hs2⟩ : P.bottom < p.2 ∧ p.2 < P.top := P.mem_slab p hp.1
  have hw := D.width_pos
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
  obtain ⟨j, y, t, hj, hy, ht, rfl⟩ := P.exists_borders_collar hp.1
    (hm.imp (fun h => by linarith) fun h => by linarith)
  refine Or.inl ⟨j, y, t, hj, hy, ⟨?_, ?_⟩, rfl⟩
  · by_contra hlt
    rw [not_le] at hlt
    refine hp.2 j (P.not_circle j) ⟨⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩, ?_⟩
    rw [mem_Ioo, add_sub_cancel_left]
    rcases P.side_of_borders hj with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;>
      constructor <;> linarith [ht.1]
  · rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> simp only [e1, e2] at hm <;>
      rcases hm with h | h <;> linarith [P.gap, ht.2]

/-- A point of a collar beyond the depth is in the trimmed piece. -/
lemma collar_mem_trimmed (P : D.SlabShear T) (hj : D.Borders T j) {y : ℂ} (hy : ‖y‖ = 1)
    (ht : t ∈ Icc (D.depth j) D.width) :
    (D.chart j y, D.height j + D.side T j * t) ∈ D.trimmed T := by
  refine ⟨P.collar_subset_piece hj hy ⟨(D.depth_pos j).trans_le ht.1, ht.2⟩, fun k _ hk => ?_⟩
  have hin : (D.chart j y, D.height j + D.side T j * t) ∈
      D.collar j (Icc (-D.width) D.width) := ⟨⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩, by
    rw [mem_Icc, add_sub_cancel_left]
    have := D.depth_pos j
    rcases P.side_of_borders hj with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;>
      constructor <;> linarith [ht.1, ht.2]⟩
  rcases eq_or_ne k j with rfl | hkj
  · have h2 := hk.2
    rw [mem_Ioo, add_sub_cancel_left] at h2
    rcases P.side_of_borders hj with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at h2 <;> linarith [ht.1]
  · exact disjoint_left.1 (D.collar_disjoint (I := Ioo (-D.depth k) (D.depth k))
      (fun s hs => ⟨by linarith [hs.1, D.depth_le k, D.depth_pos k],
        by linarith [hs.2, D.depth_le k, D.depth_pos k]⟩) Subset.rfl hkj) hk hin

/-- A point of the piece between the stops is in the trimmed piece. -/
lemma middle_mem_trimmed {p : ℂ × ℝ} (hp : p ∈ T)
    (h : p.2 ∈ Ioo (P.bottom + D.width / 2) (P.top - D.width / 2)) : p ∈ D.trimmed T := by
  refine ⟨hp, fun k _ hk => ?_⟩
  have hmono : Monotone D.level := monotone_nat_of_le_succ fun i => by
    linarith [D.gap i, D.width_pos]
  have := D.depth_le k
  obtain ⟨h1, h2⟩ : -D.depth k < p.2 - D.height k ∧ p.2 - D.height k < D.depth k := hk.2
  rcases le_or_gt (D.circleLevel k) P.index with hk' | hk'
  · have : D.height k ≤ P.bottom := hmono hk'
    linarith [h.1, D.depth_pos k]
  · have : P.top ≤ D.height k := hmono hk'
    linarith [h.2, D.depth_pos k]

/-- The standard cap in the coordinates at a circle. -/
def capModel (h : ℝ) : Set (ℂ × ℝ) := {q | q.2 ≤ h ∧ ‖q.1‖ ^ 2 = capProfile (2 - 2 * q.2 / h)}

/-- In the coordinates at a bordering circle its cap is standard. -/
theorem image_frozen_caps (hj : D.Borders T j) :
    P.frozen '' D.caps T j = P.frame j '' capModel (D.depth j) := by
  have hd := D.depth_pos j
  have hdw := D.depth_le j
  have key : ∀ y t, t ≤ D.depth j →
      P.frozen (D.chart j y, D.height j + D.side T j * t) = P.frame j (y, t) := fun y t ht =>
    P.frozen_frame hj y (by linarith)
  have hboth : ¬ (D.upper j ⊆ T ∧ D.lower j ⊆ T) := fun h => by
    have hq : (D.chart j 1, D.height j - D.width) ∈ D.lower j :=
      ⟨⟨1, by simp, rfl⟩, by simp [D.width_pos]⟩
    obtain ⟨h1, -⟩ := P.mem_slab _ (h.2 hq)
    rcases P.height_of_borders hj with ⟨-, e⟩ | ⟨hn, -⟩
    · simp only [e] at h1
      linarith [D.width_pos, show P.bottom = D.level P.index from rfl]
    · exact hn h.1
  ext q
  constructor
  · rintro ⟨_, ⟨-, ⟨hu, r, hr, rfl⟩ | ⟨hl, r, hr, rfl⟩⟩, rfl⟩
    · obtain ⟨⟨h1, h2⟩, -⟩ := mem_capBelow_bounds hr
      have e1 : D.side T j = 1 := by simp [side, hu]
      refine ⟨(r.1, D.depth j / 2 * r.2), ⟨by nlinarith, ?_⟩, ?_⟩
      · rw [hr.2]
        congr 1
        field_simp
      · rw [← key _ _ (by nlinarith), e1, one_mul]
        rfl
    · obtain ⟨⟨h1, h2⟩, -⟩ := mem_capAbove_bounds hr
      have e1 : D.side T j = -1 := by
        rw [side, if_neg fun hu => hboth ⟨hu, hl⟩]
      refine ⟨(r.1, -(D.depth j / 2 * r.2)), ⟨by nlinarith, ?_⟩, ?_⟩
      · rw [hr.2]
        congr 1
        field_simp
        ring
      · rw [← key _ _ (by nlinarith), e1, neg_mul_neg, one_mul]
        rfl
  · rintro ⟨⟨y, t⟩, ⟨ht, hy⟩, rfl⟩
    rw [← key y t ht]
    refine mem_image_of_mem _ ⟨P.not_circle j, ?_⟩
    rcases P.side_of_borders hj with ⟨e1, -, hu⟩ | ⟨e1, -, hl⟩
    · refine Or.inl ⟨hu, (y, 2 * t / D.depth j), ⟨?_, hy⟩, ?_⟩
      · rw [div_le_iff₀ hd]; linarith
      · rw [cutChart_apply, e1]
        refine Prod.ext rfl ?_
        show D.height j + D.depth j / 2 * (2 * t / D.depth j) = D.height j + 1 * t
        field_simp
    · refine Or.inr ⟨hl, (y, -(2 * t / D.depth j)), ⟨?_, ?_⟩, ?_⟩
      · show -2 ≤ -(2 * t / D.depth j)
        rw [neg_le_neg_iff, div_le_iff₀ hd]; linarith
      · show ‖y‖ ^ 2 = capProfile (-(2 * t / D.depth j) - -2)
        rw [hy]; congr 1; ring
      · rw [cutChart_apply, e1]
        refine Prod.ext rfl ?_
        show D.height j + D.depth j / 2 * -(2 * t / D.depth j) = D.height j + -1 * t
        field_simp

end Slicing.SlabShear

end Canon.Alexander

end

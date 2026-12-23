/-
The model pictures of a bigon are smooth graphs near their points.
-/
import Canon.Lemmas.SurfaceDiagram.BigonModel

/-!
# The model pictures of a bigon are smooth graphs near their points

The three states of the model of a bigon (`Skein.SurfaceDiagram.bigonCross`,
`Skein.SurfaceDiagram.bigonCut`, `Skein.SurfaceDiagram.bigonPass`) and the pictures with a state
on each half-plane are, near each of their points other than the crossings of the cross, graphs
of smooth functions over one of the two coordinates.

## Main results

* `Skein.SurfaceDiagram.isGraphAt_bigonPass`: the pass.
* `Skein.SurfaceDiagram.isGraphAt_bigonCross`: the cross away from its two crossings.
* `Skein.SurfaceDiagram.isGraphAt_bigonCut`: the cut.
* `Skein.SurfaceDiagram.isGraphAt_bigonMixed`: a picture with a state on each half-plane.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- The pass is a smooth graph near each of its points: on `{0 < y}` it is the graph
`y = roundedAbs (bigonGap x)`, on `{y < 0}` the graph `y = -roundedAbs (bigonGap x)`, and it
has no point with `y = 0`. -/
theorem isGraphAt_bigonPass {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bigonPass) :
    IsGraphAt bigonPass z := by
  have hz' : |z 1| = roundedAbs (bigonGap (z 0)) := hz
  have hpos := roundedAbs_pos (bigonGap (z 0))
  have hg : ContDiff ℝ ∞ fun x : ℝ => roundedAbs (bigonGap x) :=
    contDiff_roundedAbs.comp contDiff_bigonGap
  rcases lt_trichotomy (z 1) 0 with h | h | h
  · refine ⟨0, fun x => -roundedAbs (bigonGap x), {w | w 1 < 0}, hg.neg,
      isOpen_lt (continuous_plane_apply 1) continuous_const, h, fun w hw => ?_⟩
    have hw' : w 1 < 0 := hw
    show |w 1| = roundedAbs (bigonGap (w 0)) ↔ w 1 = -roundedAbs (bigonGap (w 0))
    rw [abs_of_neg hw']
    constructor <;> intro h1 <;> linarith
  · rw [h, abs_zero] at hz'
    exact absurd hz' hpos.ne
  · refine ⟨0, fun x => roundedAbs (bigonGap x), {w | 0 < w 1}, hg,
      isOpen_lt continuous_const (continuous_plane_apply 1), h, fun w hw => ?_⟩
    have hw' : 0 < w 1 := hw
    show |w 1| = roundedAbs (bigonGap (w 0)) ↔ w 1 = roundedAbs (bigonGap (w 0))
    rw [abs_of_pos hw']

/-- The cross is a smooth graph near each of its points other than the two crossings: on
`{0 < y * bigonGap x}` it is the graph `y = bigonGap x`, on `{y * bigonGap x < 0}` the graph
`y = -bigonGap x` (`bigonGap_eq_zero_iff`: a point of the cross with `y = 0` is a crossing). -/
theorem isGraphAt_bigonCross {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bigonCross)
    (h₁ : z ≠ !₂[-6, 0]) (h₂ : z ≠ !₂[6, 0]) : IsGraphAt bigonCross z := by
  have hz' : |z 1| = |bigonGap (z 0)| := hz
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 1 * bigonGap (w 0) :=
    (continuous_plane_apply 1).mul (contDiff_bigonGap.continuous.comp (continuous_plane_apply 0))
  -- a point of the cross at which `y * bigonGap x` vanishes is a crossing
  have hne : z 1 * bigonGap (z 0) ≠ 0 := by
    intro h0
    have hy : z 1 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · rw [h, abs_zero] at hz'
        exact abs_eq_zero.1 hz'
    have hx : |z 0| = 6 := by
      rw [hy, abs_zero] at hz'
      exact bigonGap_eq_zero_iff.1 (abs_eq_zero.1 hz'.symm)
    rcases abs_cases (z 0) with ⟨h, -⟩ | ⟨h, -⟩
    · refine h₂ ?_
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simpa using hy
    · refine h₁ ?_
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simpa using hy
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨0, fun x => -bigonGap x, {w | w 1 * bigonGap (w 0) < 0}, contDiff_bigonGap.neg,
      isOpen_lt hcont continuous_const, h, fun w hw => ?_⟩
    have hw' : w 1 * bigonGap (w 0) < 0 := hw
    show |w 1| = |bigonGap (w 0)| ↔ w 1 = -bigonGap (w 0)
    constructor
    · intro h1
      rcases abs_eq_abs.1 h1 with h2 | h2
      · rw [h2] at hw'
        nlinarith
      · exact h2
    · intro h1
      rw [h1, abs_neg]
  · refine ⟨0, bigonGap, {w | 0 < w 1 * bigonGap (w 0)}, contDiff_bigonGap,
      isOpen_lt continuous_const hcont, h, fun w hw => ?_⟩
    have hw' : 0 < w 1 * bigonGap (w 0) := hw
    show |w 1| = |bigonGap (w 0)| ↔ w 1 = bigonGap (w 0)
    constructor
    · intro h1
      rcases abs_eq_abs.1 h1 with h2 | h2
      · exact h2
      · rw [h2] at hw'
        nlinarith
    · intro h1
      rw [h1]

/-- The cut is a smooth graph near each of its points: in the strip `|x| < 3` it is the cross
(`mem_bigonCut_iff_of_abs_lt`); on `{x < -6}` it is the graph `x = -6 - roundedAbs y`, on
`{-6 < x < -2}` the graph `x = -6 + roundedAbs y`, on `{2 < x < 6}` the graph
`x = 6 - roundedAbs y`, on `{6 < x}` the graph `x = 6 + roundedAbs y`
(`bigonGap_of_le`, `bigonGap_of_ge`); it has no point with `|x| = 6`. -/
theorem isGraphAt_bigonCut {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bigonCut) :
    IsGraphAt bigonCut z := by
  have hz' : |bigonGap (z 0)| = roundedAbs (z 1) := hz
  have hpos := roundedAbs_pos (z 1)
  have hc0 := continuous_plane_apply 0
  by_cases hstrip : |z 0| < 3
  · -- in the strip the cut is the cross, and the crossings lie outside the strip
    have hU : IsOpen {w : EuclideanSpace ℝ (Fin 2) | |w 0| < 3} :=
      isOpen_lt (continuous_abs.comp hc0) continuous_const
    refine (isGraphAt_bigonCross ((mem_bigonCut_iff_of_abs_lt hstrip).1 hz) ?_ ?_).congr hU
      hstrip fun w hw => mem_bigonCut_iff_of_abs_lt hw
    · rintro rfl
      norm_num at hstrip
    · rintro rfl
      norm_num at hstrip
  · rw [not_lt] at hstrip
    have h6 : |z 0| ≠ 6 := by
      intro h
      rw [bigonGap_eq_zero_iff.2 h, abs_zero] at hz'
      exact absurd hz' hpos.ne
    rcases lt_trichotomy (z 0) (-6) with hx | hx | hx
    · refine ⟨1, fun y => -6 - roundedAbs y, {w | w 0 < -6}, contDiff_const.sub
        contDiff_roundedAbs, isOpen_lt hc0 continuous_const, hx, fun w hw => ?_⟩
      have hw' : w 0 < -6 := hw
      show |bigonGap (w 0)| = roundedAbs (w 1) ↔ w 0 = -6 - roundedAbs (w 1)
      rw [bigonGap_of_le (by linarith), abs_of_pos (by linarith)]
      constructor <;> intro h1 <;> linarith
    · exact absurd (by rw [hx]; norm_num) h6
    · rcases lt_trichotomy (z 0) 6 with hx' | hx' | hx'
      · rcases le_abs'.1 hstrip with h3 | h3
        · refine ⟨1, fun y => -6 + roundedAbs y, {w | -6 < w 0 ∧ w 0 < -2},
            contDiff_const.add contDiff_roundedAbs, (isOpen_lt continuous_const hc0).inter
              (isOpen_lt hc0 continuous_const), ⟨hx, by linarith⟩, fun w hw => ?_⟩
          obtain ⟨hw1, hw2⟩ : -6 < w 0 ∧ w 0 < -2 := hw
          show |bigonGap (w 0)| = roundedAbs (w 1) ↔ w 0 = -6 + roundedAbs (w 1)
          rw [bigonGap_of_le hw2.le, abs_of_neg (by linarith)]
          constructor <;> intro h1 <;> linarith
        · refine ⟨1, fun y => 6 - roundedAbs y, {w | 2 < w 0 ∧ w 0 < 6},
            contDiff_const.sub contDiff_roundedAbs, (isOpen_lt continuous_const hc0).inter
              (isOpen_lt hc0 continuous_const), ⟨by linarith, hx'⟩, fun w hw => ?_⟩
          obtain ⟨hw1, hw2⟩ : 2 < w 0 ∧ w 0 < 6 := hw
          show |bigonGap (w 0)| = roundedAbs (w 1) ↔ w 0 = 6 - roundedAbs (w 1)
          rw [bigonGap_of_ge hw1.le, abs_of_neg (by linarith)]
          constructor <;> intro h1 <;> linarith
      · exact absurd (by rw [hx']; norm_num) h6
      · refine ⟨1, fun y => 6 + roundedAbs y, {w | 6 < w 0}, contDiff_const.add
          contDiff_roundedAbs, isOpen_lt continuous_const hc0, hx', fun w hw => ?_⟩
        have hw' : 6 < w 0 := hw
        show |bigonGap (w 0)| = roundedAbs (w 1) ↔ w 0 = 6 + roundedAbs (w 1)
        rw [bigonGap_of_ge (by linarith), abs_of_pos (by linarith)]
        constructor <;> intro h1 <;> linarith

/-- A picture with a state on each half-plane is a smooth graph near each of its points where
the state of the half-plane that contains the point is one, if the two states are the cross in
the strip `|x| < 3`; the points `(-6, 0)` and `(6, 0)` are excepted when the state is the
cross.  (For `x < 0` the picture is `L` near `z`, for `0 < x` it is `R`, for `x = 0` it is the
cross: `IsGraphAt.congr`.) -/
theorem isGraphAt_bigonMixed {L R : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ w : EuclideanSpace ℝ (Fin 2), |w 0| < 3 → (w ∈ L ↔ w ∈ bigonCross))
    (hR : ∀ w : EuclideanSpace ℝ (Fin 2), |w 0| < 3 → (w ∈ R ↔ w ∈ bigonCross))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bigonMixed L R)
    (hLz : z 0 < 0 → IsGraphAt L z) (hRz : 0 < z 0 → IsGraphAt R z) :
    IsGraphAt (bigonMixed L R) z := by
  have hc0 := continuous_plane_apply 0
  have hmem : ∀ w : EuclideanSpace ℝ (Fin 2),
      w ∈ bigonMixed L R ↔ (w 0 < 0 ∧ w ∈ L) ∨ (0 ≤ w 0 ∧ w ∈ R) := fun _ => Iff.rfl
  rcases lt_trichotomy (z 0) 0 with h | h | h
  · refine (hLz h).congr (isOpen_lt hc0 continuous_const) (show z 0 < 0 from h) fun w hw => ?_
    have hw' : w 0 < 0 := hw
    rw [hmem]
    constructor
    · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
      · exact h1
      · exact absurd hw' (not_lt.2 h1)
    · exact fun h1 => Or.inl ⟨hw', h1⟩
  · -- on the strip the picture is the cross, and the crossings lie outside the strip
    have hmix : ∀ w : EuclideanSpace ℝ (Fin 2), |w 0| < 3 →
        (w ∈ bigonMixed L R ↔ w ∈ bigonCross) := by
      intro w hw
      rw [hmem, hL w hw, hR w hw]
      constructor
      · rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;> exact h1
      · intro h1
        rcases lt_or_ge (w 0) 0 with h2 | h2
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩
    have hz3 : |z 0| < 3 := by
      rw [h, abs_zero]
      norm_num
    refine (isGraphAt_bigonCross ((hmix z hz3).1 hz) ?_ ?_).congr
      (isOpen_lt (continuous_abs.comp hc0) continuous_const) hz3 hmix
    · rintro rfl
      norm_num at h
    · rintro rfl
      norm_num at h
  · refine (hRz h).congr (isOpen_lt continuous_const hc0) (show 0 < z 0 from h) fun w hw => ?_
    have hw' : 0 < w 0 := hw
    rw [hmem]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
      · exact absurd hw' (not_lt.2 h1.le)
      · exact h1
    · exact fun h1 => Or.inr ⟨hw'.le, h1⟩

end SurfaceDiagram

end Skein

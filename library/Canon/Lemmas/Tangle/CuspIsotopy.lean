/-
The strand with a cusp is fixed-end isotopic to a vertical strand.
-/
import Canon.Lemmas.Tangle.DiagramExamples
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.Reparam
import Canon.Tangle.Presents
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening the strand with a cusp

The tangle `TangleB.cuspTangle` is one strand whose projection has a cusp, so it is not in generic
position and has no code (`TangleB.PD.not_presents_cuspTangle`).  It is fixed-end isotopic to the vertical strand over the same end
points, directed upwards, which is in generic position: the family `TangleB.cuspFamily` pulls the
strand straight.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- The strands between the strand with a cusp, for `l = 0`, and the vertical segment over the
point `(1/2, 0)` run upwards, for `l = 1`. -/
noncomputable def cuspCurve (l t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, (1 - l) * (t * (1 - t) * (1 - 2 * t)), (1 - l) * (4 * (t - 1 / 2) ^ 3 + 1 / 2) + l * t)

/-- The velocity of the strands of the family. -/
theorem cuspCurve_hasDerivAt (l t : ℝ) :
    HasDerivAt (cuspCurve l)
      (0, (1 - l) * (1 - 6 * t + 6 * t ^ 2), (1 - l) * (12 * (t - 1 / 2) ^ 2) + l) t := by
  have h1 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 t := hasDerivAt_const t _
  have h2 : HasDerivAt (fun t : ℝ => (1 - l) * (t * (1 - t) * (1 - 2 * t)))
      ((1 - l) * (1 - 6 * t + 6 * t ^ 2)) t := by
    have a : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have b : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
    exact ((((hasDerivAt_id' t).fun_mul a).fun_mul b).const_mul (1 - l)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => (1 - l) * (4 * (t - 1 / 2) ^ 3 + 1 / 2) + l * t)
      ((1 - l) * (12 * (t - 1 / 2) ^ 2) + l) t := by
    have a : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 / 2)
    have c : HasDerivAt (fun t : ℝ => 4 * (t - 1 / 2) ^ 3 + 1 / 2) (12 * (t - 1 / 2) ^ 2) t :=
      (((a.fun_pow 3).const_mul 4).add_const (1 / 2)).congr_deriv (by norm_num; ring)
    exact ((c.const_mul (1 - l)).add ((hasDerivAt_id' t).const_mul l)).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The height of every strand of the family is strictly increasing. -/
theorem cuspCurve_height_lt {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {s t : ℝ} (h : s < t) :
    (cuspCurve l s).2.2 < (cuspCurve l t).2.2 := by
  have h0 : 4 * (s - 1 / 2) ^ 3 + 1 / 2 < 4 * (t - 1 / 2) ^ 3 + 1 / 2 := cuspArc_height_lt h
  show (1 - l) * (4 * (s - 1 / 2) ^ 3 + 1 / 2) + l * s
    < (1 - l) * (4 * (t - 1 / 2) ^ 3 + 1 / 2) + l * t
  rcases hl.1.eq_or_lt with rfl | hpos
  · linarith
  · have h1 : (1 - l) * (4 * (s - 1 / 2) ^ 3 + 1 / 2) ≤ (1 - l) * (4 * (t - 1 / 2) ^ 3 + 1 / 2) :=
      mul_le_mul_of_nonneg_left h0.le (by linarith [hl.2])
    have h2 : l * s < l * t := mul_lt_mul_of_pos_left h hpos
    linarith

/-- The tangle with the single strand `TangleB.cuspCurve l`, in the box of unit width and unit
height, for `l` between `0` and `1`. -/
noncomputable def cuspFamily (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : TangleB 1 0 :=
  ofStrands 1 1 one_pos one_pos (fun _ => cuspCurve l)
    (fun _ => by unfold cuspCurve; fun_prop)
    (fun _ t _ => by
      rw [(cuspCurve_hasDerivAt l t).deriv]
      intro h0
      have h2 : (1 - l) * (1 - 6 * t + 6 * t ^ 2) = 0 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
      have h3 : (1 - l) * (12 * (t - 1 / 2) ^ 2) + l = 0 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      have h4 : 0 ≤ (1 - l) * (12 * (t - 1 / 2) ^ 2) :=
        mul_nonneg (by linarith [hl.2]) (by positivity)
      have hl0 : l = 0 := by linarith [hl.1]
      subst hl0
      have ht : t = 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
      subst ht
      norm_num at h2)
    (fun i j s _ t _ h => ⟨Subsingleton.elim _ _, by
      have e : (cuspCurve l s).2.2 = (cuspCurve l t).2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      rcases lt_trichotomy s t with h1 | h1 | h1
      · exact absurd e (cuspCurve_height_lt hl h1).ne
      · exact h1
      · exact absurd e (cuspCurve_height_lt hl h1).ne'⟩)
    (fun _ t ht => by
      have hu : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
      have hu' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have h0 := cuspCurve_height_lt hl ht.1
      have h1 := cuspCurve_height_lt hl ht.2
      have e0 : (cuspCurve l 0).2.2 = 0 := by simp only [cuspCurve]; norm_num
      have e1 : (cuspCurve l 1).2.2 = 1 := by simp only [cuspCurve]; norm_num
      rw [e0] at h0
      rw [e1] at h1
      have hy1 : -(1 / 4 : ℝ) < t * (1 - t) * (1 - 2 * t) := by
        nlinarith [mul_pos hu (by linarith [ht.2] : (0 : ℝ) < 1 + (1 - 2 * t))]
      have hy2 : t * (1 - t) * (1 - 2 * t) < 1 / 4 := by
        nlinarith [mul_pos hu (by linarith [ht.1] : (0 : ℝ) < 1 - (1 - 2 * t))]
      have hl1 : 0 ≤ 1 - l := by linarith [hl.2]
      have hl2 : 1 - l ≤ 1 := by linarith [hl.1]
      refine ⟨?_, ?_, ?_, ?_, h0, h1⟩ <;> simp only [cuspCurve]
      · norm_num
      · norm_num
      · nlinarith [mul_le_mul_of_nonneg_left hy1.le hl1]
      · nlinarith [mul_le_mul_of_nonneg_left hy2.le hl1])
    (fun _ => by
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> simp only [cuspCurve] <;> norm_num)
    (fun _ => by
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> simp only [cuspCurve] <;> norm_num)

/-- The arc of a member of the family. -/
theorem cuspFamily_arc (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (i : Fin 1) :
    (cuspFamily l hl).arc i = cuspCurve l := rfl

/-- **The strand with a cusp can be pulled straight.**  The tangle `TangleB.cuspTangle`, which is
not in generic position, is fixed-end isotopic to the vertical strand over the point `(1/2, 0)`
directed upwards. -/
theorem fixedEndIsotopic_cuspTangle_strands :
    cuspTangle.FixedEndIsotopic (TangleB.strands [false]) := by
  have hl : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨fun s => cuspFamily (Real.smoothTransition s) (hl s),
    ⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, fun s i => ?_, ?_, ?_⟩
  · have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    simp only [cuspFamily_arc, cuspCurve]
    fun_prop
  · simp only [cuspFamily_arc, cuspCurve]
    constructor <;> norm_num
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0)
    rw [cuspFamily_arc, cuspTangle_arc, Real.smoothTransition.zero]
    simp [cuspCurve, cuspArc]
  · refine isReparam_of_eqOn ?_ rfl (fun i t _ => ?_) (fun j => j.elim0)
    · show (1 : ℝ) = max 1 ((([false] : List Bool).length : ℕ) : ℝ)
      simp
    · rw [cuspFamily_arc, Real.smoothTransition.one]
      obtain rfl : i = 0 := Subsingleton.elim _ _
      show Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 false t = cuspCurve 1 t
      simp [Curve.strand, cuspCurve]

/-- The strand with a cusp has no code: its projection has a cusp at the parameter `1/2`, so it
is not in generic position. -/
theorem PD.not_presents_cuspTangle {a b : ℕ} (D : PD a b) (o : D.Orientation) :
    ¬ D.Presents o cuspTangle := by
  intro h
  refine h.1.1 (cuspTangle.arc 0 (1 / 2), deriv (cuspTangle.arc 0) (1 / 2))
    (Or.inl ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩) ?_
  show proj (deriv cuspArc (1 / 2)) = 0
  rw [deriv_cuspArc_half]
  rfl

end TangleB

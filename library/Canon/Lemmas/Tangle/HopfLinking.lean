/-
Explicit values of linking integrals of curves in a box.  The Gauss linking integrals of the two
pairs of circles of `Canon.Lemmas.Tangle.HopfCurves`: the circles of the Hopf link have a nonzero
integral, the two circles lying side by side have integral zero.  The linking integrals of two
strands that cross, one of them closed up outside the box.  Nothing here depends on the
definition of a tangle.
-/
import Canon.Lemmas.Tangle.HopfCurves
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Analysis.GaussLinking.Values
import Canon.Lemmas.Analysis.GaussLinking.ArcClosure

open Set
open scoped ContDiff

namespace TangleB

open GaussLinking

/-- The Gauss linking integral of the two circles of the Hopf link in the box is negative: the
pair is a translate of a scaled copy of the standard Hopf link, run at another speed. -/
theorem gaussLinking_hopfCircle_neg : gaussLinking 1 (hopfCircle 0) (hopfCircle 1) < 0 := by
  have hω : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h1 := gaussLinking_comp_mul_left hω (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
    (fun t => (1 + Real.cos t, 0, Real.sin t))
  rw [div_self hω] at h1
  have h2 := gaussLinking_const_smul (by norm_num : (0 : ℝ) < 1 / 2) 1
    (fun s : ℝ => (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), (0 : ℝ)))
    (fun t : ℝ => (1 + Real.cos (2 * Real.pi * t), (0 : ℝ), Real.sin (2 * Real.pi * t)))
  have h3 := gaussLinking_add_const 1
    (fun s : ℝ => (1 / 2 : ℝ) • (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), (0 : ℝ)))
    (fun t : ℝ => (1 / 2 : ℝ) •
      (1 + Real.cos (2 * Real.pi * t), (0 : ℝ), Real.sin (2 * Real.pi * t))) (1, 0, 1)
  have key : gaussLinking 1 (hopfCircle 0) (hopfCircle 1) =
      gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
        (fun t => (1 + Real.cos t, 0, Real.sin t)) := by
    rw [← h1, ← h2, ← h3]
    congr 1
    · funext s
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [hopfCircle_zero, ringCurve]
        ring
      · simp [hopfCircle_zero, ringCurve]
      · simp [hopfCircle_zero, ringCurve]
    · funext t
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [hopfCircle_one, Curve.circle]
        ring
      · simp [hopfCircle_one, Curve.circle]
      · simp [hopfCircle_one, Curve.circle]
        ring
  rw [key]
  exact gaussLinking_hopf_neg

/-- The Gauss linking integral of any two of the circles lying side by side vanishes, as they lie
in one horizontal plane. -/
theorem gaussLinking_splitCircle (j k : Fin 2) :
    gaussLinking 1 (splitCircle j) (splitCircle k) = 0 :=
  gaussLinking_eq_zero_of_coplanar (splitCircle_snd_snd j) (splitCircle_snd_snd k)

/-! ### Two strands that cross -/

open Curve

/-- The closed-up curve of a sideways strand stays off the vertical line over the middle of its
foot and its head. -/
theorem closeUp_crossArc_off {a d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (he1 : |e| ≤ 1) (s : ℝ) :
    (closeUp 2 (crossArc a d e) s).1 - (a + d / 2) ≠ 0 ∨
      (closeUp 2 (crossArc a d e) s).2.1 ≠ 0 := by
  rw [closeUp_fst, closeUp_snd_fst]
  by_cases hS : smoothStep (closeParam s) = 1 / 2
  · right
    have hb := abs_le.1 he1
    simp only [crossArc, hS]
    rcases closeOffset_or_closeParam s with h | h | h | h
    · rw [h]
      intro h0
      apply he
      linarith
    · rw [h]
      intro h0
      linarith
    · rw [h, smoothStep_of_le (by norm_num)] at hS
      norm_num at hS
    · rw [h, smoothStep_of_ge (by norm_num)] at hS
      norm_num at hS
  · left
    simp only [crossArc]
    intro h0
    apply hS
    have : d * (smoothStep (closeParam s) - 1 / 2) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hd
    linarith

/-- **Straightening the second strand of a crossing.** The linking integral of the closed-up
curve of a sideways strand with the strand that crosses it, both directed upwards, is twice the
winding of the closed-up curve around the vertical line through the crossing. -/
theorem arcLinking_closeUp_crossArc {a d e : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (he1 : |e| ≤ 1) :
    arcLinking (0, 0, 1) (0, 0, -1) 1 (closeUp 2 (crossArc a d e))
        (crossArc (a + d) (-d) (-e)) =
      2 * ∫ u in (0:ℝ)..1, (((closeUp 2 (crossArc a d e) u).1 - (a + d / 2)) *
        (deriv (closeUp 2 (crossArc a d e)) u).2.1 - (closeUp 2 (crossArc a d e) u).2.1 *
          (deriv (closeUp 2 (crossArc a d e)) u).1) /
          (((closeUp 2 (crossArc a d e) u).1 - (a + d / 2)) ^ 2 +
            (closeUp 2 (crossArc a d e) u).2.1 ^ 2) := by
  have hγ : ContDiff ℝ 1 (crossArc a d e) := contDiff_infty.1 (crossArc_contDiff a d e) 1
  have hβ : ContDiff ℝ 1 (closeUp 2 (crossArc a d e)) := contDiff_closeUp 2 hγ
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hS : ContDiff ℝ 1 smoothStep := contDiff_infty.1 smoothStep_contDiff 1
  have hb := abs_le.1 he1
  -- the second strand is moved to the vertical segment through the crossing
  set G : ℝ → ℝ → ℝ × ℝ × ℝ := fun u v =>
    (a + d - (1 - Real.smoothTransition u) * d * smoothStep v - Real.smoothTransition u * d / 2,
      -(1 - Real.smoothTransition u) * e * (smoothStep v * (1 - smoothStep v)), v) with hG
  have hne : ∀ u s, ∀ v ∈ Icc (0:ℝ) 1, closeUp 2 (crossArc a d e) s ≠ G u v := by
    intro u s v _ heq
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have e1 : (closeUp 2 (crossArc a d e) s).1 = (G u v).1 := congrArg Prod.fst heq
    have e2 : (closeUp 2 (crossArc a d e) s).2.1 = (G u v).2.1 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
    have e3 : (closeUp 2 (crossArc a d e) s).2.2 = (G u v).2.2 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    rw [closeUp_fst] at e1
    rw [closeUp_snd_fst] at e2
    rw [closeUp_snd_snd] at e3
    simp only [crossArc, hG] at e1 e2 e3
    rw [← e3] at e1 e2
    set S := smoothStep (closeParam s) with hSdef
    have hS12 : S = 1 / 2 := by
      have : d * ((2 - Real.smoothTransition u) * (S - 1 / 2)) = 0 := by linarith
      have h2 := (mul_eq_zero.1 this).resolve_left hd
      have h3 := (mul_eq_zero.1 h2).resolve_left (by linarith)
      linarith
    rw [hS12] at e2
    rcases closeOffset_or_closeParam s with h | h | h | h
    · rw [h] at e2
      have : e * (2 - Real.smoothTransition u) = 0 := by linarith
      exact he ((mul_eq_zero.1 this).resolve_right (by linarith))
    · rw [h] at e2
      nlinarith
    · rw [hSdef, h, smoothStep_of_le (by norm_num)] at hS12
      norm_num at hS12
    · rw [hSdef, h, smoothStep_of_ge (by norm_num)] at hS12
      norm_num at hS12
  have hGc : ContDiff ℝ 1 fun p : ℝ × ℝ => G p.1 p.2 := by
    have hu : ContDiff ℝ 1 fun p : ℝ × ℝ => Real.smoothTransition p.1 := hst.comp contDiff_fst
    have hv : ContDiff ℝ 1 fun p : ℝ × ℝ => smoothStep p.2 := hS.comp contDiff_snd
    exact (((contDiff_const.sub (((contDiff_const.sub hu).mul contDiff_const).mul hv)).sub
      ((hu.mul contDiff_const).div_const 2)).prodMk
        (((((contDiff_const.sub hu).neg).mul contDiff_const).mul
          (hv.mul (contDiff_const.sub hv))).prodMk contDiff_snd))
  have key := arcLinking_eq_of_family (T := 1) one_pos
    (g₁ := fun _ s => closeUp 2 (crossArc a d e) s) (g₂ := G) (n₀ := (0, 0, 1))
    (n₁ := (0, 0, -1)) (hβ.comp contDiff_snd) hGc (fun _ s => closeUp_periodic 2 _ s) hne
    (by simp [dot3]) (by simp [dot3])
    (fun u s => by
      refine sqrt_add_dot3_pos_of_nonneg
        (sub_ne_zero.2 (hne u s 0 (left_mem_Icc.2 zero_le_one))) ?_
      have : dot3 (0, 0, 1) (closeUp 2 (crossArc a d e) s - G u 0) = closeParam s := by
        simp [dot3, closeUp, crossArc, hG]
      rw [this]
      exact (closeParam_mem_Icc s).1)
    (fun u s => by
      refine sqrt_add_dot3_pos_of_nonneg
        (sub_ne_zero.2 (hne u s 1 (right_mem_Icc.2 zero_le_one))) ?_
      have : dot3 (0, 0, -1) (closeUp 2 (crossArc a d e) s - G u 1) = 1 - closeParam s := by
        simp [dot3, closeUp, crossArc, hG]
      rw [this]
      linarith [(closeParam_mem_Icc s).2]) 0 1
  have e0 : G 0 = crossArc (a + d) (-d) (-e) := by
    funext v
    simp only [hG, crossArc, Real.smoothTransition.zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show a + d - (1 - 0) * d * smoothStep v - 0 * d / 2 = a + d + -d * smoothStep v
      ring
    · show -(1 - 0) * e * (smoothStep v * (1 - smoothStep v)) =
        -e * (smoothStep v * (1 - smoothStep v))
      ring
  have e1 : G 1 = fun v => (a + d / 2, 0, 1 * v) := by
    funext v
    simp only [hG, Real.smoothTransition.one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show a + d - (1 - 1) * d * smoothStep v - 1 * d / 2 = a + d / 2
      ring
    · show -(1 - 1) * e * (smoothStep v * (1 - smoothStep v)) = 0
      ring
    · show v = 1 * v
      ring
  rw [← e0, key, e1]
  exact arcLinking_vertical_up 1 1 hβ (closeUp_crossArc_off hd he he1)

/-- The linking integral of the closed-up curve of a sideways strand with the strand that crosses
it on the side of the translate, both directed upwards, vanishes. -/
theorem arcLinking_closeUp_crossArc_of_pos {a d e : ℝ} (hd : d ≠ 0) (he : 0 < e) (he1 : e ≤ 1) :
    arcLinking (0, 0, 1) (0, 0, -1) 1 (closeUp 2 (crossArc a d e))
      (crossArc (a + d) (-d) (-e)) = 0 := by
  rw [arcLinking_closeUp_crossArc hd he.ne' (abs_le.2 ⟨by linarith, he1⟩),
    integral_angular_closeUp_above (contDiff_infty.1 (crossArc_contDiff a d e) 1) ?_ ?_ ?_ ?_,
    mul_zero]
  · intro t _
    by_cases hS : smoothStep t = 1 / 2
    · left
      simp only [crossArc, hS]
      linarith
    · right
      simp only [crossArc]
      intro h0
      apply hS
      have : d * (smoothStep t - 1 / 2) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hd
      linarith
  · intro t _
    have h0 := smoothStep_nonneg t
    have h1 := smoothStep_le_one t
    have hq : 0 ≤ smoothStep t * (1 - smoothStep t) := mul_nonneg h0 (by linarith)
    have := mul_nonneg he.le hq
    simp only [crossArc]
    linarith
  · rw [crossArc_zero]
    intro h0
    apply hd
    simp only at h0
    linarith
  · rw [crossArc_one]
    intro h0
    apply hd
    simp only at h0
    linarith

/-- The linking integral of the closed-up curve of a sideways strand with the strand that crosses
it on the side opposite to the translate, both directed upwards, is `4π` if the first strand
moves towards greater `x` and `-4π` if it moves towards smaller `x`. -/
theorem arcLinking_closeUp_crossArc_of_neg {a d e : ℝ} (hd : d ≠ 0) (he : e < 0) (he1 : -1 ≤ e) :
    arcLinking (0, 0, 1) (0, 0, -1) 1 (closeUp 2 (crossArc a d e))
      (crossArc (a + d) (-d) (-e)) = 4 * Real.pi * Real.sign d := by
  rw [arcLinking_closeUp_crossArc hd he.ne (abs_le.2 ⟨he1, by linarith⟩),
    integral_angular_closeUp_below (contDiff_infty.1 (crossArc_contDiff a d e) 1) ?_ ?_ ?_ ?_
      (by rw [crossArc_zero]) (by rw [crossArc_one])]
  · rw [crossArc_zero, crossArc_one]
    rcases lt_or_gt_of_ne hd with h | h
    · rw [Real.sign_of_neg (by simp only; linarith), Real.sign_of_pos (by simp only; linarith),
        Real.sign_of_neg h]
      ring
    · rw [Real.sign_of_pos (by simp only; linarith), Real.sign_of_neg (by simp only; linarith),
        Real.sign_of_pos h]
      ring
  · intro t _
    by_cases hS : smoothStep t = 1 / 2
    · left
      simp only [crossArc, hS]
      linarith
    · right
      simp only [crossArc]
      intro h0
      apply hS
      have : d * (smoothStep t - 1 / 2) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hd
      linarith
  · intro t _
    have h0 := smoothStep_nonneg t
    have h1 := smoothStep_le_one t
    have hq : 0 ≤ smoothStep t * (1 - smoothStep t) := mul_nonneg h0 (by linarith)
    have hq1 : smoothStep t * (1 - smoothStep t) ≤ 1 := by nlinarith
    have := mul_nonneg (by linarith : (0:ℝ) ≤ e + 1) hq
    simp only [crossArc]
    nlinarith
  · rw [crossArc_zero]
    intro h0
    apply hd
    simp only at h0
    linarith
  · rw [crossArc_one]
    intro h0
    apply hd
    simp only at h0
    linarith

/-- Reversing one of two arcs changes the sign of the linking integral of the closed-up curve of
the first with the second; the vertical half-lines that close up the second arc point up at its
upper end and down at its lower end, whichever way it is run. -/
theorem arcLinking_closeUp_directed (fwd₀ fwd₁ : Bool) (γ α : ℝ → ℝ × ℝ × ℝ) :
    arcLinking (0, 0, if fwd₁ then 1 else -1) (0, 0, if fwd₁ then -1 else 1) 1
        (closeUp 2 (directed fwd₀ γ)) (directed fwd₁ α) =
      (if fwd₀ = fwd₁ then 1 else -1) * arcLinking (0, 0, 1) (0, 0, -1) 1 (closeUp 2 γ) α := by
  have ht : ∀ δ : ℝ → ℝ × ℝ × ℝ, directed true δ = δ := fun δ => by
    funext t
    simp [directed]
  have hf : ∀ δ : ℝ → ℝ × ℝ × ℝ, directed false δ = fun t => δ (1 - t) := fun δ => by
    funext t
    simp [directed]
  have hc : closeUp 2 (fun t => γ (1 - t)) = fun t => closeUp 2 γ (-t) :=
    funext (closeUp_comp_one_sub 2 γ)
  have hn := arcLinking_comp_neg (closeUp_periodic 2 γ)
  cases fwd₀ <;> cases fwd₁
  · simp only [hf, hc, hn, arcLinking_comp_one_sub, Bool.false_eq_true, if_false, if_true]
    ring
  · simp only [ht, hf, hc, hn, Bool.false_eq_true, if_false, if_true]
    ring
  · simp only [ht, hf, arcLinking_comp_one_sub, Bool.false_eq_true, if_false]
    simp
  · simp only [ht, if_true]
    ring

end TangleB

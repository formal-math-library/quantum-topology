/-
The first strand of the 0-smoothing of the corner model is a strand of the first cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcQuadrant
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerDipHeading
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlMemOne
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlPlan
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStripOne

/-!
# The first strand of the `0`-smoothing of the corner model in the first cell

In the corner model of the finger move the `0`-smoothing of the new crossing has, inside the
cube, a strand `t1` which joins the western to the southern face around the new crossing
(`Skein.KCF.cornerZeroOne`: the finger down to its bottom, the corner in the chart of the new
crossing, and the sag backwards from its bottom).  With the clock of the first cell of the curl
(`Skein.KCF.curlStrandOne`) it is a strand with a good plan in that cell, in the sense of
`Skein.KCF.IsPlanStrand`: this is what the move of the south-western band of the
`∞`-smoothing of the standard crossing onto `t1` needs.

The plan of the core of `t1` is a graph over the diagonal: the core never runs west nor north
and advances to the south-east all the way.  Hence its plan is injective, and it is never
against the first axis of the cell, whose plan turns around the south-western corner.

## Main statements

* `Skein.KCF.cornerZeroOne_core`: the heading of the core of `t1`.
* `Skein.KCF.planDet_cornerZeroOne_pos`: `t1` is seen from above along its core.
* `Skein.KCF.isPlanStrand_curlStrandOne`: `t1` is a strand with a good plan in the first cell.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The clocks of the pieces -/

private theorem hasDerivAt_clockFinger (m : ℝ) :
    HasDerivAt (fun x : ℝ => (x - 1 / 4) / 4) (1 / 4) m :=
  ((hasDerivAt_id m).sub_const (1 / 4)).div_const 4

private theorem hasDerivAt_clockSag (m : ℝ) :
    HasDerivAt (fun x : ℝ => -(x + 1 / 4) / 4) (-(1 / 4)) m := by
  have h := ((hasDerivAt_id m).add_const (1 / 4 : ℝ)).const_mul (-(1 / 4) : ℝ)
  have e : (fun x : ℝ => -(x + 1 / 4) / 4) = fun x => -(1 / 4) * (id x + 1 / 4) := by
    funext x
    simp only [id]
    ring
  rw [e]
  simpa using h

/-! ### The core of the strand -/

/-- **The heading of the core of `t1`**: it never runs west nor north, and it advances to the
south-east all the way. -/
theorem cornerZeroOne_core (m : ℝ) :
    0 ≤ deriv (fun τ => cornerZeroOne (τ, 0) 0) m ∧
      deriv (fun τ => cornerZeroOne (τ, 0) 1) m ≤ 0 ∧
      0 < deriv (fun τ => cornerZeroOne (τ, 0) 0) m -
        deriv (fun τ => cornerZeroOne (τ, 0) 1) m := by
  have h0 : |((m, (0 : ℝ)) : ℝ × ℝ).2| < 2 := by norm_num
  have hd : DifferentiableAt ℝ cornerZeroOne (m, 0) :=
    contDiff_cornerZeroOne.differentiable (by simp) _
  rcases lt_or_ge m (-2) with h | h
  · -- the finger, down to its bottom
    have e := cornerZeroOne_eventuallyEq_finger (q := (m, 0)) h0 (show m < -(7 / 4) by linarith)
    have hα := hasDerivAt_clockFinger m
    have hk : ∀ k : Fin 3, deriv (fun τ => cornerZeroOne (τ, 0) k) m =
        1 / 4 * deriv (fun τ => cornerFinger (τ, 0) k) ((m - 1 / 4) / 4) := fun k => by
      have h1 := deriv_core_comp_clock (Q := cornerFinger) (α := fun x => (x - 1 / 4) / 4)
        (t := m) (s := 0) (contDiff_cornerFinger.differentiable (by simp) _)
        hα.differentiableAt k
      rw [hα.deriv] at h1
      rw [deriv_core_eq_of_eventuallyEq hd e k]
      exact h1
    rw [hk 0, hk 1, deriv_cornerFinger_core_zero]
    have := deriv_cornerFinger_core_one_nonpos (t := (m - 1 / 4) / 4) (by linarith)
    exact ⟨by norm_num, by linarith, by linarith⟩
  rcases lt_or_ge m 2 with h' | h'
  · -- the corner in the chart of the new crossing
    have e := cornerZeroOne_eventuallyEq_cross (q := (m, 0)) h0 (show -(23 / 4) < m by linarith)
      (show m < 23 / 4 by linarith)
    obtain ⟨a, b, ha, hb, hab, hx, hy⟩ := smoothingStrip_vel_quadrant (axis 1) (axis 2) m
    have hx' : deriv (fun τ => smoothingStrip (axis 1) (axis 2) (τ, 0) 0) m = -b := by
      rw [hx]
      simp [axis]
    have hy' : deriv (fun τ => smoothingStrip (axis 1) (axis 2) (τ, 0) 1) m = a := by
      rw [hy]
      simp [axis]
    rw [deriv_core_eq_of_eventuallyEq hd e 0, deriv_core_eq_of_eventuallyEq hd e 1,
      deriv_cornerArc_core_zero, deriv_cornerArc_core_one, hx', hy']
    exact ⟨by linarith, by linarith, by linarith⟩
  · -- the sag, backwards from its bottom
    have e := cornerZeroOne_eventuallyEq_sag (q := (m, 0)) h0 (show 7 / 4 < m by linarith)
    have hα := hasDerivAt_clockSag m
    have hk : ∀ k : Fin 3, deriv (fun τ => cornerZeroOne (τ, 0) k) m =
        -(1 / 4) * deriv (fun τ => cornerSag (τ, 0) k) (-(m + 1 / 4) / 4) := fun k => by
      have h1 := deriv_core_comp_clock (Q := cornerSag) (α := fun x => -(x + 1 / 4) / 4)
        (t := m) (s := 0) (contDiff_cornerSag.differentiable (by simp) _)
        hα.differentiableAt k
      rw [hα.deriv] at h1
      have e2 : (fun τ : ℝ => (fun p : ℝ × ℝ => cornerSag (-(p.1 + 1 / 4) / 4, -p.2)) (τ, 0) k) =
          fun τ => cornerSag (-(τ + 1 / 4) / 4, 0) k := by
        funext τ
        simp only [neg_zero]
      rw [deriv_core_eq_of_eventuallyEq hd e k, e2]
      exact h1
    rw [hk 0, hk 1, deriv_cornerSag_core_one]
    have := deriv_cornerSag_core_zero_nonpos (t := -(m + 1 / 4) / 4) (by linarith)
    exact ⟨by linarith, by norm_num, by linarith⟩

/-- **The strand `t1` is seen from above**: along its core the Jacobian determinant of its plan
is positive. -/
theorem planDet_cornerZeroOne_pos (m : ℝ) : 0 < planDet cornerZeroOne (m, 0) := by
  have h0 : |((m, (0 : ℝ)) : ℝ × ℝ).2| < 2 := by norm_num
  rcases lt_or_ge m (-2) with h | h
  · have hα := hasDerivAt_clockFinger m
    rw [planDet_congr (cornerZeroOne_eventuallyEq_finger (q := (m, 0)) h0
        (show m < -(7 / 4) by linarith)),
      planDet_comp_clock (Q := cornerFinger) (α := fun x => (x - 1 / 4) / 4)
        (contDiff_cornerFinger.differentiable (by simp) _) hα.differentiableAt, hα.deriv]
    exact mul_pos (by norm_num) (planDet_cornerFinger_pos _)
  rcases lt_or_ge m 2 with h' | h'
  · rw [planDet_congr (cornerZeroOne_eventuallyEq_cross (q := (m, 0)) h0
        (show -(23 / 4) < m by linarith) (show m < 23 / 4 by linarith)),
      planDet_cornerArc,
      planDet_eq_deriv ((contDiff_smoothingStrip _ _).differentiable (by simp) _)]
    exact div_pos (smoothingStrip_plan_det_pos (Or.inl (by decide)) m) (by norm_num)
  · have hα := hasDerivAt_clockSag m
    rw [planDet_congr (cornerZeroOne_eventuallyEq_sag (q := (m, 0)) h0
        (show 7 / 4 < m by linarith)),
      planDet_comp_clock_neg (Q := cornerSag) (α := fun x => -(x + 1 / 4) / 4)
        (contDiff_cornerSag.differentiable (by simp) _) hα.differentiableAt, hα.deriv]
    have := planDet_cornerSag_pos (-(m + 1 / 4) / 4, -0)
    linarith

/-- A velocity in the closed south-eastern quadrant, not zero, is never against the first axis
of a cell around the south-western corner: the arithmetic of `vel`. -/
private theorem vel_of_quadrant {μ ν σ τ x y : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hσ : |σ| ≤ 1)
    (hτ : |τ| ≤ 1) (hx : 0 ≤ x) (hy : y ≤ 0) (hxy : 0 < x - y) :
    0 < x * (ν * (2 - (1 + σ) * τ)) - y * (ν * (2 + (1 - σ) * τ)) ∨
      μ * (1 - σ) * y - -(μ * (1 + σ)) * x ≠ 0 := by
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
  obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
  have ha : 1 + σ ≤ 2 + (1 - σ) * τ := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - σ by linarith) (show 0 ≤ 1 + τ by linarith)]
  have hb : 1 - σ ≤ 2 - (1 + σ) * τ := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + σ by linarith) (show 0 ≤ 1 - τ by linarith)]
  by_contra hcon
  rw [not_or, not_lt, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hP : 0 ≤ x * (1 - σ) := mul_nonneg hx (by linarith)
  have hN : 0 ≤ -y * (1 + σ) := mul_nonneg (by linarith) (by linarith)
  have hxb := mul_le_mul_of_nonneg_left hb hx
  have hya := mul_le_mul_of_nonneg_left ha (neg_nonneg.2 hy)
  have hA : x * (2 - (1 + σ) * τ) - y * (2 + (1 - σ) * τ) ≤ 0 := by
    by_contra hpos
    have := mul_pos hν (not_le.1 hpos)
    nlinarith
  have hxP : x * (1 - σ) = 0 := by linarith
  have hyN : y * (1 + σ) = 0 := by linarith
  have h2' : (1 - σ) * y + (1 + σ) * x = 0 := by
    have : μ * ((1 - σ) * y + (1 + σ) * x) = 0 := by
      rw [← h2]
      ring
    exact (mul_eq_zero.1 this).resolve_left hμ.ne'
  have hx2 : x * x = 0 := by
    linear_combination (1 / 2) * (x - y) * hxP + (1 / 2) * x * h2'
  have hy2 : y * y = 0 := by
    linear_combination (1 / 2) * y * h2' + (1 / 2) * (y - x) * hyN
  rw [mul_self_eq_zero] at hx2 hy2
  rw [hx2, hy2, sub_zero] at hxy
  exact lt_irrefl 0 hxy

/-! ### The strand -/

/-- **(T1) of the spine.**  The first strand `t1` of the `0`-smoothing of the corner model, with
the clock of the first cell, is a strand with a good plan in the first cell. -/
theorem isPlanStrand_curlStrandOne :
    IsPlanStrand curlPlanOne curlHeight curlStrandOne (1 / 25) := by
  have hρ : 3 * (4 : ℝ) ≤ 63 / 4 := by norm_num
  have hcl : ContDiff ℝ ∞ (cornerClock 4 (63 / 4)) := contDiff_cornerClock _ _
  have hcd : ∀ t, DifferentiableAt ℝ (cornerClock 4 (63 / 4)) t := fun t =>
    hcl.differentiable (by simp) t
  have hspeed : ∀ t, 4 ≤ deriv (cornerClock 4 (63 / 4)) t := le_deriv_cornerClock hρ
  have hmono : StrictMono (cornerClock 4 (63 / 4)) := strictMono_cornerClock (by norm_num) hρ
  have hwin : ∀ t ∈ Icc (-3 : ℝ) 3, cornerClock 4 (63 / 4) t ∈ Icc (-(63 / 4) : ℝ) (63 / 4) :=
    fun t ht => by
      rw [← cornerClock_image (by norm_num) hρ]
      exact mem_image_of_mem _ ht
  have hZ : ContDiff ℝ ∞ cornerZeroOne := contDiff_cornerZeroOne
  have hσ : ContDiff ℝ ∞ curlStrandOne :=
    hZ.comp ((hcl.comp contDiff_fst).prodMk contDiff_snd)
  have hZd : ∀ q, DifferentiableAt ℝ cornerZeroOne q := fun q => hZ.differentiable (by simp) q
  -- the heading of the core
  have hcore : ∀ (t : ℝ) (k : Fin 3), deriv (fun τ => curlStrandOne (τ, 0) k) t =
      deriv (cornerClock 4 (63 / 4)) t *
        deriv (fun τ => cornerZeroOne (τ, 0) k) (cornerClock 4 (63 / 4) t) := fun t k =>
    deriv_core_comp_clock (Q := cornerZeroOne) (hZd _) (hcd t) k
  have hquad : ∀ t, 0 ≤ deriv (fun τ => curlStrandOne (τ, 0) 0) t ∧
      deriv (fun τ => curlStrandOne (τ, 0) 1) t ≤ 0 ∧
      0 < deriv (fun τ => curlStrandOne (τ, 0) 0) t -
        deriv (fun τ => curlStrandOne (τ, 0) 1) t := fun t => by
    obtain ⟨h1, h2, h3⟩ := cornerZeroOne_core (cornerClock 4 (63 / 4) t)
    have h4 := hspeed t
    rw [hcore t 0, hcore t 1]
    refine ⟨mul_nonneg (by linarith) h1, mul_nonpos_of_nonneg_of_nonpos (by linarith) h2, ?_⟩
    rw [← mul_sub]
    exact mul_pos (by linarith) h3
  refine
    { pos := by norm_num
      contDiff := hσ
      flat := ?_
      mem := fun t ht s hs => curlStrandOne_mem_curlCellOne ht hs
      inj := ?_
      injective_fderiv := ?_
      vel := ?_
      left := ?_
      plan_inj := ?_ }
  · -- the two flat ends are the collars of the cell
    intro t s h2 _ hs
    have hs' : |s| ≤ 26 / 25 := by linarith
    have hs2 : |s| < 2 := by linarith
    rcases le_abs.1 h2 with h | h
    · rw [curlStrandOne_of_ge h hs2, curlCellOne_of_ge h hs']
    · rw [curlStrandOne_of_le (by linarith) hs2, curlCellOne_of_le (by linarith) hs']
  · intro t ht t' ht' s hs s' hs' heq
    have h := injOn_cornerZeroOne (x₁ := (cornerClock 4 (63 / 4) t, s)) ⟨hwin t ht, hs⟩
      (x₂ := (cornerClock 4 (63 / 4) t', s')) ⟨hwin t' ht', hs'⟩ heq
    exact ⟨hmono.injective (congrArg Prod.fst h), congrArg Prod.snd h⟩
  · intro t _ s hs
    exact injective_fderiv_clock (Q := cornerZeroOne) (hZd _) (hcd t)
      (by linarith [hspeed t]) (injective_fderiv_cornerZeroOne _ (abs_le.2 hs))
  · -- the core never runs against the first axis of the cell
    intro t ht q hq
    obtain ⟨hx0, hy0, hxy⟩ := hquad t
    have hmem := curlStrandOne_mem_curlCellOne (t := t) (s := 0)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩
    obtain ⟨-, hq2⟩ := abs_snd_le_of_curlPlanOne_eq hmem hq
    obtain ⟨μ, ν, σ, τ, hμ, hν, hσ1, hτ1, -, -, -, -, e1, e2⟩ := curlPlanOne_fderiv hq2
    rw [e1, e2]
    exact vel_of_quadrant hμ hν hσ1 hτ1 hx0 hy0 hxy
  · intro t _
    rw [← planDet_eq_deriv (hσ.differentiable (by simp) _)]
    have h1 : planDet curlStrandOne (t, 0) = deriv (cornerClock 4 (63 / 4)) t *
        planDet cornerZeroOne (cornerClock 4 (63 / 4) t, 0) :=
      planDet_comp_clock (Q := cornerZeroOne) (hZd _) (hcd t)
    rw [h1]
    exact mul_pos (by linarith [hspeed t]) (planDet_cornerZeroOne_pos _)
  · -- the difference of the two coordinates increases along the core
    intro t₁ _ t₂ _ h0 h1
    have hdiff : ∀ k : Fin 3, Differentiable ℝ fun τ : ℝ => curlStrandOne (τ, 0) k := fun k =>
      ((contDiff_euclidean.1 hσ k).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)
    have hsm : StrictMono fun τ : ℝ => curlStrandOne (τ, 0) 0 - curlStrandOne (τ, 0) 1 := by
      refine strictMono_of_deriv_pos fun t => ?_
      rw [deriv_fun_sub (hdiff 0 t) (hdiff 1 t)]
      exact (hquad t).2.2
    refine hsm.injective ?_
    show curlStrandOne (t₁, 0) 0 - curlStrandOne (t₁, 0) 1 =
      curlStrandOne (t₂, 0) 0 - curlStrandOne (t₂, 0) 1
    rw [h0, h1]

end Skein.KCF

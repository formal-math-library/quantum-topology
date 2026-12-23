/-
A lens disc is unique up to translation.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensFilling

/-!
# One disc of the lens up to translation

The disc that fills the lens has an inverse.  It turns any lens disc into a map of the closed unit
disc that keeps the two halves of the circle and their ends, and two such maps differ by a
translation.

## Main result

* `RefinedNotions.OpenBookClass.IsLensDisc.exists_translate`: two lens discs differ by a translation.
-/

open Set Metric Complex FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.NICE (IsDiscMap arc circlePoint exists_circlePoint_eq)
open scoped Manifold Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d n : ℕ} {v : ℝ}
  {F : WindingFrame S d} {w w₀ w' : ℂ → ℝ × ℝ} {T : ℝ × ℝ → ℂ}

/-- A point of the circle with non-negative real part is on the right half. -/
theorem mem_arc_right {z : ℂ} (h : ‖z‖ = 1) (hr : 0 ≤ z.re) : z ∈ arc (-(π / 2)) (π / 2) := by
  have := Complex.abs_arg_le_pi_div_two_iff.2 hr
  exact ⟨z.arg, abs_le.1 this, FloerAnalysis.NICE.circlePoint_arg h⟩

/-- A point of the circle with non-positive real part is on the left half. -/
theorem mem_arc_left {z : ℂ} (h : ‖z‖ = 1) (hr : z.re ≤ 0) :
    z ∈ arc (π / 2) (-(π / 2) + 2 * π) := by
  obtain ⟨s, hs, rfl⟩ := exists_circlePoint_eq (π / 2) h
  refine ⟨s, ⟨hs.1, not_lt.1 fun hlt => hr.not_gt ?_⟩, rfl⟩
  rw [circlePoint, exp_ofReal_mul_I_re, ← Real.cos_sub_two_pi]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hs.2]⟩

/-- A lens disc read in the disc that fills the lens keeps the two halves of the circle. -/
theorem IsLensDisc.isDiscMap (hv : v ∈ Ioo (0 : ℝ) n) (hw : IsLensDisc F n v w)
    (hw₀ : IsLensDisc F n v w₀)
    (hb : BijOn w₀ (closedBall 0 1) {p | p.2 ∈ Icc (fallHeight n v) (returnHeight n v) ∧
      F.s₀ + bumpShift n p.2 ≤ p.1 ∧ p.1 ≤ F.s₀ - 2 * π * v})
    (hT : ∀ z ∈ closedBall (0 : ℂ) 1, T (w₀ z) = z)
    (hTc : ContinuousOn T {p | p.2 ∈ Icc (fallHeight n v) (returnHeight n v) ∧
      F.s₀ + bumpShift n p.2 ≤ p.1 ∧ p.1 ≤ F.s₀ - 2 * π * v})
    (hd : ∀ (f : ℂ → ℝ × ℝ) (z : ℂ), ContinuousAt f z →
      f z ∈ lensRegion F n (F.s₀ - 2 * π * v) →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => F.band F.μ (f z)) z →
          DifferentiableAt ℂ (fun z => T (f z)) z) :
    IsDiscMap (-(π / 2)) (π / 2) fun z => T (w z) := by
  have hm : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ z₀ ∈ closedBall (0 : ℂ) 1, w₀ z₀ = w z ∧ T (w z) = z₀ :=
    fun z hz => by
      obtain ⟨z₀, hz₀, h⟩ := hb.surjOn (hw.mem hv hz)
      exact ⟨z₀, hz₀, h, by rw [← h, hT z₀ hz₀]⟩
  have hbot {w' : ℂ → ℝ × ℝ} (hw' : IsLensDisc F n v w') :
      w' (-I) = (F.s₀ - 2 * π * v, fallHeight n v) ∧ w' I = (F.s₀ - 2 * π * v, returnHeight n v) :=
    ⟨Prod.ext (hw'.right _ (by simp) (by simp)) hw'.bot,
      Prod.ext (hw'.right _ (by simp) (by simp)) hw'.top⟩
  -- only the corners are on both sides
  have hcor : ∀ z ∈ closedBall (0 : ℂ) 1, (w₀ z).1 = F.s₀ - 2 * π * v →
      (w₀ z).1 = F.s₀ + bumpShift n (w₀ z).2 → z.re = 0 := fun z hz h1 h2 => by
    have h3 : bumpTurns n (w₀ z).2 = v := by
      rw [h1, bumpShift] at h2
      exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    rcases (bumpTurns_eq_iff hv).1 h3 with h4 | h4
    · rw [hb.injOn hz (by simp) ((Prod.ext h1 h4).trans (hbot hw₀).1.symm)]
      simp
    · rw [hb.injOn hz (by simp) ((Prod.ext h1 h4).trans (hbot hw₀).2.symm)]
      simp
  refine ⟨hTc.comp hw.continuousOn fun z hz => hw.mem hv hz, fun z hz =>
    (hd w z (hw.continuousOn.continuousAt (closedBall_mem_nhds_of_mem hz)) (hw.mapsTo hz)
      (hw.mdifferentiableAt z hz)).differentiableWithinAt, fun z hz hr => ?_, fun z hz hr => ?_,
      ?_, ?_⟩
  · obtain ⟨z₀, hz₀, h, rfl⟩ := hm z (by simp [hz])
    have h1 := hw.right z (by simp [hz]) hr
    rw [← h] at h1
    have h2 : ‖T (w z)‖ = 1 := (mem_closedBall_zero_iff.1 hz₀).antisymm (not_lt.1 fun h2 =>
      (hw₀.mapsTo (mem_ball_zero_iff.2 h2)).2.2.ne h1)
    exact mem_arc_right h2 (not_lt.1 fun h3 =>
      h3.ne (hcor _ hz₀ h1 (hw₀.left _ (by simp [h2]) h3.le)))
  · obtain ⟨z₀, hz₀, h, rfl⟩ := hm z (by simp [hz])
    have h1 := hw.left z (by simp [hz]) hr
    rw [← h] at h1
    have h2 : ‖T (w z)‖ = 1 := (mem_closedBall_zero_iff.1 hz₀).antisymm (not_lt.1 fun h2 =>
      (hw₀.mapsTo (mem_ball_zero_iff.2 h2)).2.1.ne' h1)
    exact mem_arc_left h2 (not_lt.1 fun h3 =>
      h3.ne' (hcor _ hz₀ (hw₀.right _ (by simp [h2]) h3.le) h1))
  · rw [(hbot hw).1, ← (hbot hw₀).1, hT _ (by simp)]
    exact ModelDisk.exp_neg_pi_div_two_mul_I.symm
  · rw [(hbot hw).2, ← (hbot hw₀).2, hT _ (by simp), circlePoint]
    push_cast
    exact exp_pi_div_two_mul_I.symm

/-- **A lens disc is unique up to translation.** -/
theorem IsLensDisc.exists_translate [RiemannSurface S] (hv : v ∈ Ioo (0 : ℝ) n)
    (hw : IsLensDisc F n v w) (hw' : IsLensDisc F n v w') :
    ∃ c : ℝ, |c| < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1,
      z' * (1 + I * c * z) = z - I * c → w' z = w z' := by
  obtain ⟨w₀, T, hw₀, -, hb, hT, hTc, hd⟩ := exists_lensDisc F hv
  have hπ := Real.pi_pos
  obtain ⟨c, hc, h⟩ := (hw.isDiscMap hv hw₀ hb hT hTc hd).exists_translate
    (hw'.isDiscMap hv hw₀ hb hT hTc hd) (by linarith) (by linarith)
  refine ⟨c, hc, fun z hz z' hz' he => ?_⟩
  have h1 : diskTranslationFun c z = z' :=
    (eq_div_of_mul_eq (one_add_I_mul_ne_zero hc (mem_closedBall_zero_iff.1 hz)) he).symm
  obtain ⟨x, hx, hxe⟩ := hb.surjOn (hw.mem hv hz')
  obtain ⟨y, hy, hye⟩ := hb.surjOn (hw'.mem hv hz)
  have h2 := h z hz
  simp only [h1, ← hxe, ← hye, hT x hx, hT y hy] at h2
  rw [← hxe, ← hye, h2]

end RefinedNotions.OpenBookClass

/-
The crossing of the middle congruence and its two smoothings.
-/
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.RibbonSurgery.TurnRibbon
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Bands

/-!
# The chart of the crossing

In the common position the join of the upper two strands runs at the height `0` along
`y = -1 / 8` and the lowest strand at the height `-2` along `y = x` near the point
`(-1 / 8, -1 / 8)`.  A sheared, compressed affine chart reads the two as the standard crossing, and
carries the two smoothings to standing bands over graphs or over hairpins.

## Main definitions and statements

* `Skein.RogerYang.Quantum.Middle.chartPoint`: the chart.
* `Skein.RogerYang.Quantum.Middle.crossed`, `smoothedA`, `smoothedB`: the three contents.
* `Skein.RogerYang.Quantum.Middle.chartPoint_mem_crossed_iff`: the chart reads the crossing.
* `Skein.RogerYang.Quantum.Middle.smoothedA_eq`, `smoothedB_eq`: the smoothings in the ball.
-/

open scoped Manifold ContDiff
open Set Function Skein.RibbonSurgery

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

/-- The compression of heights, the identity on `[-3 / 2, 3 / 2]`, with values in `(-2, 2)`. -/
def squeeze (u : ℝ) : ℝ :=
  compressLine 1 (2 * u) / 2

theorem squeeze_of_abs_le {u : ℝ} (h : |u| ≤ 3 / 2) : squeeze u = u := by
  rw [squeeze, compressLine_of_abs_le one_pos (by rw [abs_mul, abs_two]; linarith)]
  ring

theorem abs_squeeze_lt (u : ℝ) : |squeeze u| < 2 := by
  have := abs_compressLine_lt one_pos (2 * u)
  rw [squeeze, abs_div, abs_two]
  linarith

theorem hasDerivAt_squeeze (u : ℝ) :
    HasDerivAt squeeze (deriv (compressLine 1) (2 * u)) u := by
  have h := (((contDiff_compressLine 1).differentiable (by simp) (2 * u)).hasDerivAt.comp u
    ((hasDerivAt_id u).const_mul 2)).div_const 2
  exact h.congr_deriv (by simp)

theorem strictMono_squeeze : StrictMono squeeze :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_squeeze u).deriv]
    exact deriv_compressLine_pos one_pos _

theorem strictMono_compress : StrictMono (compressLine 1) :=
  strictMono_of_deriv_pos fun u => deriv_compressLine_pos one_pos u

/-- The chart of the crossing. -/
def chartPoint (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(1 / 8) + (compressLine 1 (p 0) + compressLine 1 (p 1)) / 128,
    -(1 / 8) + compressLine 1 (p 1) / 128, -1 + squeeze (p 2 + hill (p 1) - hill (p 0))]

theorem contDiff_chartPoint : ContDiff ℝ ∞ chartPoint := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => compressLine 1 (p k) :=
    fun k => (contDiff_compressLine 1).comp (hk k)
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [chartPoint] using contDiff_const.add (((hc 0).add (hc 1)).div_const 128)
  · simpa [chartPoint] using contDiff_const.add ((hc 1).div_const 128)
  · simpa [chartPoint, squeeze] using contDiff_const.add (((contDiff_compressLine 1).comp
      (contDiff_const.mul (((hk 2).add (contDiff_hill.comp (hk 1))).sub
        (contDiff_hill.comp (hk 0))))).div_const 2)

theorem chartPoint_injective : Injective chartPoint := fun p q h => by
  have h0 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 0) h
  have h1 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 1) h
  have h2 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 2) h
  simp [chartPoint] at h0 h1 h2
  have e1 : p 1 = q 1 := strictMono_compress.injective (by linarith)
  rw [e1] at h0 h2
  have e0 : p 0 = q 0 := strictMono_compress.injective (by linarith)
  rw [e0] at h2
  have e2 := strictMono_squeeze.injective h2
  ext k
  fin_cases k
  exacts [e0, e1, show p 2 = q 2 by linarith]

theorem chartPoint_preserves :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      chartPoint := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hk : ∀ k : Fin 3, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hc : ∀ u : ℝ, HasDerivAt (compressLine 1) (deriv (compressLine 1) u) u := fun u =>
    ((contDiff_compressLine 1).differentiable (by simp) u).hasDerivAt
  have hh : ∀ u : ℝ, HasDerivAt hill (deriv hill u) u := fun u =>
    (contDiff_hill.differentiable (by simp) u).hasDerivAt
  have hd := ((contDiff_chartPoint.differentiable (by simp)) x).hasFDerivAt
  have hcoord := fun k => ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have e0 := (hcoord 0).unique (show HasFDerivAt (fun p => chartPoint p 0) _ x from
    ((((hc _).comp_hasFDerivAt x (hk 0)).add ((hc _).comp_hasFDerivAt x (hk 1))).mul_const
      ((128 : ℝ)⁻¹)).const_add (-(1 / 8)))
  have e1 := (hcoord 1).unique (show HasFDerivAt (fun p => chartPoint p 1) _ x from
    (((hc _).comp_hasFDerivAt x (hk 1)).mul_const ((128 : ℝ)⁻¹)).const_add (-(1 / 8)))
  have e2 := (hcoord 2).unique (show HasFDerivAt (fun p => chartPoint p 2) _ x from
    ((hasDerivAt_squeeze _).comp_hasFDerivAt x (((hk 2).add ((hh _).comp_hasFDerivAt x (hk 1))).sub
      ((hh _).comp_hasFDerivAt x (hk 0)))).const_add (-1))
  have hM : ∀ j, fderiv ℝ chartPoint x (EuclideanSpace.single j (1 : ℝ)) 0 =
      ![deriv (compressLine 1) (x 0) / 128, deriv (compressLine 1) (x 1) / 128, 0] j ∧
      fderiv ℝ chartPoint x (EuclideanSpace.single j (1 : ℝ)) 1 =
      ![0, deriv (compressLine 1) (x 1) / 128, 0] j ∧
      fderiv ℝ chartPoint x (EuclideanSpace.single j (1 : ℝ)) 2 =
      deriv (compressLine 1) (2 * (x 2 + hill (x 1) - hill (x 0))) *
        ![-deriv hill (x 0), deriv hill (x 1), 1] j := by
    intro j
    refine ⟨(DFunLike.congr_fun e0 _).trans ?_, (DFunLike.congr_fun e1 _).trans ?_,
      (DFunLike.congr_fun e2 _).trans ?_⟩ <;>
      fin_cases j <;> simp [div_eq_inv_mul]
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, (hM _).1, (hM _).2.1, (hM _).2.2]
  simp
  have h0 := deriv_compressLine_pos one_pos (x 0)
  have h1 := deriv_compressLine_pos one_pos (x 1)
  have h2 := deriv_compressLine_pos one_pos (2 * (x 2 + hill (x 1) - hill (x 0)))
  positivity

theorem chartPoint_mem_standardBall (p : EuclideanSpace ℝ (Fin 3)) :
    chartPoint p ∈ standardBall := by
  intro k
  have h0 := abs_lt.1 (abs_compressLine_lt one_pos (p 0))
  have h1 := abs_lt.1 (abs_compressLine_lt one_pos (p 1))
  have h2 := abs_lt.1 (abs_squeeze_lt (p 2 + hill (p 1) - hill (p 0)))
  fin_cases k <;> simp [chartPoint, abs_le] <;> constructor <;>
    linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The chart misses the axis. -/
theorem chartPoint_zero_ne (p : EuclideanSpace ℝ (Fin 3)) : chartPoint p 0 ≠ 0 := by
  have h0 := abs_lt.1 (abs_compressLine_lt one_pos (p 0))
  have h1 := abs_lt.1 (abs_compressLine_lt one_pos (p 1))
  simp [chartPoint]
  intro h
  linarith [h0.1, h0.2, h1.1, h1.2]

/-- The content of the ball in the common position of the crossing. -/
def crossed : Set (EuclideanSpace ℝ (Fin 3)) :=
  band (Icc (-3) 3) id (fun x => -(bump x / 8)) (fun x => 2 * step x) ∪
    band (Icc (-3) 0) id (fun x => x * bump x) fun _ => -2

/-- The content of the ball after the smoothing `A`. -/
def smoothedA : Set (EuclideanSpace ℝ (Fin 3)) :=
  band (Icc (-3) 0) id (fun x => bump x * (turnOut (cornerTime x) / 128 - 1 / 8))
      (fun x => 2 * step x + hill (turnOut (cornerTime x)) - hill (turnIn (cornerTime x)) - 1) ∪
    band (Icc (-3) 3) id (fun x => bump x * (turnIn (cornerTime x) / 128 - 1 / 8))
      fun x => hill (turnIn (cornerTime x)) - hill (turnOut (cornerTime x)) - 1

/-- The first coordinate of the join of the middle strand and the lowest one. -/
def middleX (t : ℝ) : ℝ :=
  -(1 / 8) + smoothAbs t / 128

/-- The content of the ball after the smoothing `B`. -/
def smoothedB : Set (EuclideanSpace ℝ (Fin 3)) :=
  band (Icc (-368) 368) aroundX (fun t => bump (aroundX t) * (turnIn t / 128 - 1 / 8))
      (fun t => hill (turnIn t) - hill (turnOut t) - 1 +
        2 * step (aroundX t) * hill (turnIn t)) ∪
    band (Icc (-400) 16) middleX (fun t => bump (middleX t) * (turnOut t / 128 - 1 / 8))
      fun t => hill (turnOut t) - hill (turnIn t) - 1

/-- **The chart reads the crossing.** -/
theorem chartPoint_mem_crossed_iff {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) :
    chartPoint q ∈ crossed ↔ q ∈ ribbonCrossing := by
  obtain ⟨a0, b0⟩ := abs_le.1 (hq 0)
  obtain ⟨a1, b1⟩ := abs_le.1 (hq 1)
  have hx : chartPoint q 0 = -(1 / 8) + (q 0 + q 1) / 128 := by
    simp [chartPoint, compressLine_of_abs_le one_pos (hq 0),
      compressLine_of_abs_le one_pos (hq 1)]
  have hy : chartPoint q 1 = -(1 / 8) + q 1 / 128 := by
    simp [chartPoint, compressLine_of_abs_le one_pos (hq 1)]
  have hz : chartPoint q 2 = -1 + squeeze (q 2 + hill (q 1) - hill (q 0)) := by
    simp [chartPoint]
  have hbump : bump (chartPoint q 0) = 1 := bump_of_abs_le (by
    rw [hx, abs_le]
    constructor <;> linarith)
  have hstep : step (chartPoint q 0) = 0 := step_of_ge (by rw [hx]; linarith)
  have hmem : chartPoint q ∈ crossed ↔ (q 1 = 0 ∧ |-1 + squeeze (q 2 + hill (q 1) - hill (q 0))|
      ≤ 1 / 4) ∨ (q 0 = 0 ∧ |1 + squeeze (q 2 + hill (q 1) - hill (q 0))| ≤ 1 / 4) := by
    simp only [crossed, mem_union, mem_band, id]
    constructor
    · rintro (⟨t, -, e0, e1, e2⟩ | ⟨t, -, e0, e1, e2⟩) <;> subst e0
      · rw [hy, hbump] at e1
        rw [hz, hstep] at e2
        exact Or.inl ⟨by linarith, by simpa using e2⟩
      · rw [hy, hbump, mul_one, hx] at e1
        rw [hz] at e2
        refine Or.inr ⟨by linarith, ?_⟩
        rwa [show (1 : ℝ) + squeeze (q 2 + hill (q 1) - hill (q 0)) =
          -1 + squeeze (q 2 + hill (q 1) - hill (q 0)) - -2 by ring]
    · rintro (⟨e1, e2⟩ | ⟨e0, e2⟩)
      · refine Or.inl ⟨chartPoint q 0, ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩, rfl, ?_, ?_⟩
        · rw [hy, hbump, e1]
          ring
        · rw [hz, hstep, mul_zero, sub_zero]
          exact e2
      · refine Or.inr ⟨chartPoint q 0, ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩, rfl, ?_, ?_⟩
        · rw [hy, hbump, hx, e0]
          ring
        · rw [hz, show -1 + squeeze (q 2 + hill (q 1) - hill (q 0)) - -2 =
            1 + squeeze (q 2 + hill (q 1) - hill (q 0)) by ring]
          exact e2
  have hmono := fun {u v : ℝ} => strictMono_squeeze.le_iff_le (a := u) (b := v)
  have hval : ∀ {u : ℝ}, |u| ≤ 3 / 2 → squeeze u = u := fun h => squeeze_of_abs_le h
  have hrange : ∀ u c : ℝ, |c| = 1 → (|squeeze u - c| ≤ 1 / 4 ↔ |u - c| ≤ 1 / 4) := by
    intro u c hc
    have hc' : -1 ≤ c ∧ c ≤ 1 := abs_le.1 hc.le
    have l := hval (u := c - 1 / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
    have r := hval (u := c + 1 / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
    simp only [abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      have p1 : squeeze (c - 1 / 4) ≤ squeeze u := by linarith
      have p2 : squeeze u ≤ squeeze (c + 1 / 4) := by linarith
      exact ⟨by linarith [hmono.1 p1], by linarith [hmono.1 p2]⟩
    · rintro ⟨h1, h2⟩
      have p1 := hmono.2 (show c - 1 / 4 ≤ u by linarith)
      have p2 := hmono.2 (show u ≤ c + 1 / 4 by linarith)
      constructor <;> linarith
  rw [hmem]
  simp only [ribbonCrossing, mem_union, mem_ofPred_eq]
  refine or_congr (and_congr_right fun e1 => ?_) (and_congr_right fun e0 => ?_)
  · rw [e1, hill_zero, neg_add_eq_sub, hrange _ 1 abs_one]
    exact Iff.of_eq (by simp only [hill]; ring_nf)
  · rw [e0, hill_zero, show 1 + squeeze (q 2 + hill (q 1) - 1) =
      squeeze (q 2 + hill (q 1) - 1) - -1 by ring, hrange _ (-1) (by simp)]
    exact Iff.of_eq (by simp only [hill]; ring_nf)

/-- A point of the crossing position in the chart's ball has small corner time. -/
theorem abs_cornerTime_le {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (h : chartPoint q ∈ crossed) : |cornerTime (chartPoint q 0)| ≤ 3 := by
  have hx : cornerTime (chartPoint q 0) = q 0 + q 1 := by
    simp [cornerTime, chartPoint, compressLine_of_abs_le one_pos (hq 0),
      compressLine_of_abs_le one_pos (hq 1)]
    ring
  rw [hx]
  rcases (chartPoint_mem_crossed_iff hq).1 h with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e, add_zero]
    exact hq 0
  · rw [e, zero_add]
    exact hq 1

/-- The chart on a turning ribbon. -/
theorem chartPoint_turn {u w σ : ℝ} (hu : |u| ≤ 3) (hw : |w| ≤ 3) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    chartPoint !₂[u, w, σ / 4] =
      !₂[-(1 / 8) + (u + w) / 128, -(1 / 8) + w / 128, hill w - hill u - 1 + σ / 4] := by
  have hs : |σ / 4 + hill w - hill u| ≤ 3 / 2 := by
    rw [abs_le]
    constructor <;>
      linarith [hσ.1, hσ.2, hill_nonneg w, hill_le_one w, hill_nonneg u, hill_le_one u]
  ext k
  fin_cases k <;>
    simp [chartPoint, compressLine_of_abs_le one_pos hu, compressLine_of_abs_le one_pos hw,
      squeeze_of_abs_le hs]
  ring

theorem abs_turn_le {t : ℝ} (h : |t| ≤ 3) : |turnIn t| ≤ 3 ∧ |turnOut t| ≤ 3 := by
  obtain ⟨a, b⟩ := abs_le.1 h
  have hin := turnIn_nonpos t
  have hout := turnOut_nonneg t
  have hle : smoothAbs t ≤ 3 := by
    rcases le_or_gt (3 / 2) |t| with h' | h'
    · rw [smoothAbs_eq_abs_of_le h']
      exact h
    · linarith [smoothAbs_le t]
  have hsum := turnOut_add_turnIn t
  have hdiff := turnOut_sub_turnIn t
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem chartPoint_turnRibbon_two_one {t σ : ℝ} (ht : |t| ≤ 3) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    chartPoint (turnRibbon 2 1 (t, σ)) = !₂[-(1 / 8) + t / 128, -(1 / 8) + turnOut t / 128,
      hill (turnOut t) - hill (turnIn t) - 1 + σ / 4] := by
  have e : turnRibbon 2 1 (t, σ) = !₂[turnIn t, turnOut t, σ / 4] := by
    ext k
    fin_cases k <;> simp [turnRibbon, KauffmanSphere.axis, turnIn, turnOut] <;> ring
  rw [e, chartPoint_turn (abs_turn_le ht).1 (abs_turn_le ht).2 hσ, add_comm (turnIn t),
    turnOut_add_turnIn]

theorem chartPoint_turnRibbon_three_zero {t σ : ℝ} (ht : |t| ≤ 3) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    chartPoint (turnRibbon 3 0 (t, σ)) = !₂[-(1 / 8) + t / 128, -(1 / 8) + turnIn t / 128,
      hill (turnIn t) - hill (turnOut t) - 1 + σ / 4] := by
  have e : turnRibbon 3 0 (t, σ) = !₂[turnOut t, turnIn t, σ / 4] := by
    ext k
    fin_cases k <;> simp [turnRibbon, KauffmanSphere.axis, turnIn, turnOut] <;> ring
  rw [e, chartPoint_turn (abs_turn_le ht).2 (abs_turn_le ht).1 hσ, turnOut_add_turnIn]

theorem chartPoint_turnRibbon_three_two {t σ : ℝ} (ht : |t| ≤ 3) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    chartPoint (turnRibbon 3 2 (t, σ)) = !₂[aroundX t, -(1 / 8) + turnIn t / 128,
      hill (turnIn t) - hill (turnOut t) - 1 + σ / 4] := by
  have e : turnRibbon 3 2 (t, σ) = !₂[-turnOut t, turnIn t, σ / 4] := by
    ext k
    fin_cases k <;> simp [turnRibbon, KauffmanSphere.axis, turnIn, turnOut] <;> ring
  rw [e, chartPoint_turn (by rw [abs_neg]; exact (abs_turn_le ht).2) (abs_turn_le ht).1 hσ,
    hill_neg, aroundX, ← turnOut_sub_turnIn]
  ext k
  fin_cases k <;> simp
  ring

theorem chartPoint_turnRibbon_zero_one {t σ : ℝ} (ht : |t| ≤ 3) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    chartPoint (turnRibbon 0 1 (t, σ)) = !₂[middleX t, -(1 / 8) + turnOut t / 128,
      hill (turnOut t) - hill (turnIn t) - 1 + σ / 4] := by
  have e : turnRibbon 0 1 (t, σ) = !₂[-turnIn t, turnOut t, σ / 4] := by
    ext k
    fin_cases k <;> simp [turnRibbon, KauffmanSphere.axis, turnIn, turnOut] <;> ring
  rw [e, chartPoint_turn (by rw [abs_neg]; exact (abs_turn_le ht).1) (abs_turn_le ht).2 hσ,
    hill_neg, middleX, ← turnOut_sub_turnIn]
  ext k
  fin_cases k <;> simp
  ring

theorem turn_of_lt {t : ℝ} (h : t < -3) :
    turnIn t = t ∧ turnOut t = 0 ∧ hill t = 0 ∧ smoothAbs t = -t :=
  ⟨turnIn_of_le (by linarith), turnOut_of_le (by linarith),
    hill_of_one_le (le_abs.2 (Or.inr (by linarith))), by
    linarith [turnOut_sub_turnIn t, turnIn_of_le (t := t) (by linarith),
      turnOut_of_le (t := t) (by linarith)]⟩

theorem turn_of_gt {t : ℝ} (h : 3 < t) :
    turnIn t = 0 ∧ turnOut t = t ∧ hill t = 0 ∧ smoothAbs t = t :=
  ⟨turnIn_of_ge (by linarith), turnOut_of_ge (by linarith),
    hill_of_one_le (le_abs.2 (Or.inl (by linarith))), by
    linarith [turnOut_sub_turnIn t, turnIn_of_ge (t := t) (by linarith),
      turnOut_of_ge (t := t) (by linarith)]⟩

/-- The profiles near the crossing. -/
theorem profiles_of_abs_cornerTime_le {x : ℝ} (h : |cornerTime x| ≤ 3) :
    bump x = 1 ∧ step x = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [cornerTime] at h1 h2
  exact ⟨bump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), step_of_ge (by linarith)⟩

/-- The part of the crossing position outside the ball of the chart. -/
theorem crossed_sdiff_eq :
    crossed \ chartPoint '' standardBall = {p ∈ crossed | 3 < |cornerTime (p 0)|} := by
  ext p
  refine ⟨fun ⟨hp, hn⟩ => ⟨hp, lt_of_not_ge fun hle => hn ?_⟩, fun ⟨hp, hlt⟩ => ⟨hp, ?_⟩⟩
  · obtain ⟨hb, hs⟩ := profiles_of_abs_cornerTime_le hle
    set θ := cornerTime (p 0) with hθ
    have hθ' : θ = 128 * p 0 + 16 := rfl
    obtain ⟨hθ1, hθ2⟩ := abs_le.1 hle
    have h1 := hill_nonneg θ
    have h2 := hill_le_one θ
    simp only [crossed, mem_union, mem_band, id] at hp
    rcases hp with ⟨t, -, rfl, e1, e2⟩ | ⟨t, -, rfl, e1, e2⟩ <;> rw [hb] at e1
    · rw [hs, mul_zero, sub_zero] at e2
      obtain ⟨e21, e22⟩ := abs_le.1 e2
      refine ⟨!₂[θ, 0, p 2 + hill θ], fun k => ?_, ?_⟩
      · fin_cases k <;> simp [abs_le] <;> constructor <;> linarith
      · ext k
        fin_cases k <;> simp [chartPoint, compressLine_of_abs_le one_pos hle,
          compressLine_of_abs_le one_pos (show |(0 : ℝ)| ≤ 3 by norm_num), hill_zero]
        · linarith
        · linarith
        · rw [squeeze_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
          ring
    · obtain ⟨e21, e22⟩ := abs_le.1 e2
      refine ⟨!₂[0, θ, p 2 + 2 - hill θ], fun k => ?_, ?_⟩
      · fin_cases k <;> simp [abs_le] <;> constructor <;> linarith
      · ext k
        fin_cases k <;> simp [chartPoint, compressLine_of_abs_le one_pos hle,
          compressLine_of_abs_le one_pos (show |(0 : ℝ)| ≤ 3 by norm_num), hill_zero]
        · linarith
        · linarith
        · rw [squeeze_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
          ring
  · rintro ⟨q, hq, rfl⟩
    exact not_le.2 hlt (abs_cornerTime_le hq hp)

/-- **The smoothing `A` in the ball.** -/
theorem smoothedA_eq : crossed \ chartPoint '' standardBall ∪
    chartPoint '' (ribbonASmoothing ∩ standardBall) = smoothedA := by
  rw [crossed_sdiff_eq, ribbonASmoothing_inter_standardBall, image_union]
  ext p
  constructor
  · rintro (⟨hp, hlt⟩ | ⟨_, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, rfl⟩)
    · simp only [crossed, smoothedA, mem_union, mem_band, id] at hp ⊢
      rcases hp with ⟨x, hx, rfl, e1, e2⟩ | ⟨x, hx, rfl, e1, e2⟩ <;>
        rcases lt_abs.1 hlt with hc | hc
      · obtain ⟨i, o, hh, -⟩ := turn_of_gt hc
        have hs : step (p 0) = 0 := step_of_ge (by simp only [cornerTime] at hc; linarith)
        refine Or.inr ⟨p 0, hx, rfl, ?_, ?_⟩
        · rw [i, e1]; ring
        · rw [i, o, hh, hill_zero]; rw [hs] at e2; simpa using e2
      · obtain ⟨i, o, hh, -⟩ := turn_of_lt (show cornerTime (p 0) < -3 by linarith)
        refine Or.inl ⟨p 0, ⟨hx.1, ?_⟩, rfl, ?_, ?_⟩
        · simp only [cornerTime] at hc; linarith
        · rw [o, e1]; ring
        · rw [i, o, hh, hill_zero]; simpa using e2
      · obtain ⟨i, o, hh, -⟩ := turn_of_gt hc
        have hs : step (p 0) = 0 := step_of_ge (by simp only [cornerTime] at hc; linarith)
        refine Or.inl ⟨p 0, hx, rfl, ?_, ?_⟩
        · rw [o, e1, cornerTime]; ring
        · rw [i, o, hh, hill_zero, hs]; norm_num at e2 ⊢; exact e2
      · obtain ⟨i, o, hh, -⟩ := turn_of_lt (show cornerTime (p 0) < -3 by linarith)
        refine Or.inr ⟨p 0, ⟨hx.1, by linarith [hx.2]⟩, rfl, ?_, ?_⟩
        · rw [i, e1, cornerTime]; ring
        · rw [i, o, hh, hill_zero]; norm_num at e2 ⊢; exact e2
    all_goals
      have hc : cornerTime (-(1 / 8) + t / 128) = t := by simp only [cornerTime]; ring
      obtain ⟨hb, hs⟩ := profiles_of_abs_cornerTime_le (x := -(1 / 8) + t / 128)
        (by rw [hc]; exact abs_le.2 ht)
    · rw [chartPoint_turnRibbon_two_one (abs_le.2 ht) hσ, smoothedA, mem_union, mem_band]
      refine Or.inl ⟨-(1 / 8) + t / 128, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp,
        (by simp only [hb, hc]; simp; ring), ?_⟩
      simp only [hs, hc]
      simp [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    · rw [chartPoint_turnRibbon_three_zero (abs_le.2 ht) hσ, smoothedA, mem_union, mem_band,
        mem_band]
      refine Or.inr ⟨-(1 / 8) + t / 128, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp,
        (by simp only [hb, hc]; simp; ring), ?_⟩
      simp only [hc]
      simp [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
  · intro hp
    simp only [smoothedA, mem_union, mem_band, id] at hp
    rcases le_or_gt |cornerTime (p 0)| 3 with hle | hlt
    · obtain ⟨hb, hs⟩ := profiles_of_abs_cornerTime_le hle
      refine Or.inr ?_
      rcases hp with ⟨x, -, rfl, e1, e2⟩ | ⟨x, -, rfl, e1, e2⟩
      · rw [hb] at e1
        rw [hs] at e2
        refine Or.inl ⟨_, ⟨(cornerTime (p 0), 4 * (p 2 - (hill (turnOut (cornerTime (p 0))) -
          hill (turnIn (cornerTime (p 0))) - 1))), ⟨abs_le.1 hle, ?_⟩, rfl⟩, ?_⟩
        · obtain ⟨a, b⟩ := abs_le.1 e2
          constructor <;> linarith
        · rw [chartPoint_turnRibbon_two_one hle (by
            obtain ⟨a, b⟩ := abs_le.1 e2
            constructor <;> linarith)]
          ext k
          fin_cases k <;> simp [e1, cornerTime] <;> ring
      · rw [hb] at e1
        refine Or.inr ⟨_, ⟨(cornerTime (p 0), 4 * (p 2 - (hill (turnIn (cornerTime (p 0))) -
          hill (turnOut (cornerTime (p 0))) - 1))), ⟨abs_le.1 hle, ?_⟩, rfl⟩, ?_⟩
        · obtain ⟨a, b⟩ := abs_le.1 e2
          constructor <;> linarith
        · rw [chartPoint_turnRibbon_three_zero hle (by
            obtain ⟨a, b⟩ := abs_le.1 e2
            constructor <;> linarith)]
          ext k
          fin_cases k <;> simp [e1, cornerTime] <;> ring
    · refine Or.inl ⟨?_, hlt⟩
      simp only [crossed, mem_union, mem_band, id]
      rcases hp with ⟨x, hx, rfl, e1, e2⟩ | ⟨x, hx, rfl, e1, e2⟩ <;>
        rcases lt_abs.1 hlt with hc | hc
      · obtain ⟨i, o, hh, -⟩ := turn_of_gt hc
        have hs : step (p 0) = 0 := step_of_ge (by simp only [cornerTime] at hc; linarith)
        rw [o] at e1
        rw [i, o, hh, hill_zero, hs] at e2
        refine Or.inr ⟨p 0, hx, rfl, ?_, ?_⟩
        · rw [e1, cornerTime]; ring
        · norm_num at e2 ⊢; exact e2
      · obtain ⟨i, o, hh, -⟩ := turn_of_lt (show cornerTime (p 0) < -3 by linarith)
        rw [o] at e1
        rw [i, o, hh, hill_zero] at e2
        refine Or.inl ⟨p 0, ⟨hx.1, by linarith [hx.2]⟩, rfl, ?_, ?_⟩
        · rw [e1]; ring
        · simpa using e2
      · obtain ⟨i, o, hh, -⟩ := turn_of_gt hc
        have hs : step (p 0) = 0 := step_of_ge (by simp only [cornerTime] at hc; linarith)
        rw [i] at e1
        rw [i, o, hh, hill_zero] at e2
        refine Or.inl ⟨p 0, hx, rfl, ?_, ?_⟩
        · rw [e1]; ring
        · simpa [hs] using e2
      · obtain ⟨i, o, hh, -⟩ := turn_of_lt (show cornerTime (p 0) < -3 by linarith)
        rw [i] at e1
        rw [i, o, hh, hill_zero] at e2
        refine Or.inr ⟨p 0, ⟨hx.1, ?_⟩, rfl, ?_, ?_⟩
        · simp only [cornerTime] at hc; linarith
        · rw [e1, cornerTime]; ring
        · norm_num at e2 ⊢; exact e2

/-- **The smoothing `B` in the ball.** -/
theorem smoothedB_eq : crossed \ chartPoint '' standardBall ∪
    chartPoint '' (ribbonBSmoothing ∩ standardBall) = smoothedB := by
  rw [crossed_sdiff_eq, ribbonBSmoothing_inter_standardBall, image_union]
  have hsmall : ∀ {t : ℝ}, |t| ≤ 3 → (bump (aroundX t) = 1 ∧ step (aroundX t) = 0) ∧
      bump (middleX t) = 1 := by
    intro t ht
    have h1 := one_le_smoothAbs t
    have h2 := smoothAbs_le t
    refine ⟨⟨bump_of_abs_le (abs_le.2 ?_), step_of_ge ?_⟩, bump_of_abs_le (abs_le.2 ?_)⟩ <;>
      simp only [aroundX, middleX] <;> first | (constructor <;> linarith) | linarith
  ext p
  constructor
  · rintro (⟨hp, hlt⟩ | ⟨_, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, rfl⟩)
    · simp only [crossed, smoothedB, mem_union, mem_band, id] at hp ⊢
      rcases hp with ⟨x, hx, rfl, e1, e2⟩ | ⟨x, hx, rfl, e1, e2⟩ <;>
        rcases lt_abs.1 hlt with hc | hc <;> set θ := cornerTime (p 0) with hθ
      · obtain ⟨i, o, hh, habs⟩ := turn_of_lt (show -θ < -3 by linarith)
        have hX : middleX (-θ) = p 0 := by
          rw [middleX, habs, hθ, cornerTime]; ring
        have hs : step (p 0) = 0 := step_of_ge (by simp only [hθ, cornerTime] at hc; linarith)
        refine Or.inr ⟨-θ, ⟨?_, ?_⟩, hX.symm, ?_, ?_⟩
        · simp only [hθ, cornerTime]; linarith [hx.2]
        · linarith
        · rw [hX, o, e1]; ring
        · rw [i, o, hh, hill_zero]; simpa [hs] using e2
      · obtain ⟨i, o, hh, habs⟩ := turn_of_gt (show 3 < -θ by linarith)
        have hX : aroundX (-θ) = p 0 := by
          rw [aroundX, habs, hθ, cornerTime]; ring
        refine Or.inl ⟨-θ, ⟨?_, ?_⟩, hX.symm, ?_, ?_⟩
        · linarith
        · simp only [hθ, cornerTime]; linarith [hx.1]
        · rw [hX, i, e1]; ring
        · rw [hX, i, o, hh, hill_zero]; simpa using e2
      · obtain ⟨i, o, hh, habs⟩ := turn_of_gt hc
        have hX : middleX θ = p 0 := by
          rw [middleX, habs, hθ, cornerTime]; ring
        refine Or.inr ⟨θ, ⟨?_, ?_⟩, hX.symm, ?_, ?_⟩
        · linarith
        · simp only [hθ, cornerTime]; linarith [hx.2]
        · rw [hX, o, e1, hθ, cornerTime]; ring
        · rw [i, o, hh, hill_zero]; norm_num at e2 ⊢; exact e2
      · obtain ⟨i, o, hh, habs⟩ := turn_of_lt (show θ < -3 by linarith)
        have hX : aroundX θ = p 0 := by
          rw [aroundX, habs, hθ, cornerTime]; ring
        refine Or.inl ⟨θ, ⟨?_, ?_⟩, hX.symm, ?_, ?_⟩
        · simp only [hθ, cornerTime]; linarith [hx.1]
        · linarith
        · rw [hX, i, e1, hθ, cornerTime]; ring
        · rw [i, o, hh, hill_zero]; norm_num at e2 ⊢; exact e2
    · obtain ⟨⟨hb, hs⟩, -⟩ := hsmall (abs_le.2 ht)
      rw [chartPoint_turnRibbon_three_two (abs_le.2 ht) hσ, smoothedB, mem_union, mem_band]
      refine Or.inl ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp,
        by simp [hb]; ring, ?_⟩
      simp [hs, abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    · obtain ⟨-, hb⟩ := hsmall (abs_le.2 ht)
      rw [chartPoint_turnRibbon_zero_one (abs_le.2 ht) hσ, smoothedB, mem_union, mem_band,
        mem_band]
      refine Or.inr ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp,
        by simp [hb]; ring, ?_⟩
      simp [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
  · intro hp
    simp only [smoothedB, mem_union, mem_band] at hp
    rcases hp with ⟨t, ht, e0, e1, e2⟩ | ⟨t, ht, e0, e1, e2⟩ <;>
      rcases le_or_gt |t| 3 with hle | hlt
    · obtain ⟨⟨hb, hs⟩, -⟩ := hsmall hle
      rw [hb] at e1
      rw [hs] at e2
      refine Or.inr (Or.inl ⟨_, ⟨(t, 4 * (p 2 - (hill (turnIn t) - hill (turnOut t) - 1))),
        ⟨abs_le.1 hle, ?_⟩, rfl⟩, ?_⟩)
      · obtain ⟨a, b⟩ := abs_le.1 e2
        constructor <;> linarith
      · rw [chartPoint_turnRibbon_three_two hle (by
          obtain ⟨a, b⟩ := abs_le.1 e2
          constructor <;> linarith)]
        ext k
        fin_cases k <;> simp [e0, e1]
        ring
    · refine Or.inl ?_
      rcases lt_abs.1 hlt with hc | hc
      · obtain ⟨i, o, hh, habs⟩ := turn_of_gt hc
        have hθ : cornerTime (p 0) = -t := by rw [e0, aroundX, habs, cornerTime]; ring
        refine ⟨?_, ?_⟩
        · simp only [crossed, mem_union, mem_band, id]
          rw [i] at e1
          rw [i, o, hh, hill_zero] at e2
          refine Or.inl ⟨p 0, ⟨?_, ?_⟩, rfl, ?_, ?_⟩
          · rw [e0, aroundX, habs]; linarith [ht.2]
          · rw [e0, aroundX, habs]; linarith
          · rw [e1, e0]; ring
          · rw [e0]; simpa using e2
        · rw [hθ, abs_neg, abs_of_pos (by linarith)]; exact hc
      · obtain ⟨i, o, hh, habs⟩ := turn_of_lt (show t < -3 by linarith)
        have hθ : cornerTime (p 0) = t := by rw [e0, aroundX, habs, cornerTime]; ring
        refine ⟨?_, ?_⟩
        · simp only [crossed, mem_union, mem_band, id]
          rw [i] at e1
          rw [i, o, hh, hill_zero] at e2
          refine Or.inr ⟨p 0, ⟨?_, ?_⟩, rfl, ?_, ?_⟩
          · rw [e0, aroundX, habs]; linarith [ht.1]
          · rw [e0, aroundX, habs]; linarith
          · rw [e1, e0, aroundX, habs]; ring
          · norm_num at e2 ⊢; exact e2
        · rw [hθ, abs_of_neg (by linarith)]; linarith
    · obtain ⟨-, hb⟩ := hsmall hle
      rw [hb] at e1
      refine Or.inr (Or.inr ⟨_, ⟨(t, 4 * (p 2 - (hill (turnOut t) - hill (turnIn t) - 1))),
        ⟨abs_le.1 hle, ?_⟩, rfl⟩, ?_⟩)
      · obtain ⟨a, b⟩ := abs_le.1 e2
        constructor <;> linarith
      · rw [chartPoint_turnRibbon_zero_one hle (by
          obtain ⟨a, b⟩ := abs_le.1 e2
          constructor <;> linarith)]
        ext k
        fin_cases k <;> simp [e0, e1]
        ring
    · refine Or.inl ?_
      rcases lt_abs.1 hlt with hc | hc
      · obtain ⟨i, o, hh, habs⟩ := turn_of_gt hc
        have hθ : cornerTime (p 0) = t := by rw [e0, middleX, habs, cornerTime]; ring
        refine ⟨?_, ?_⟩
        · simp only [crossed, mem_union, mem_band, id]
          rw [o] at e1
          rw [i, o, hh, hill_zero] at e2
          refine Or.inr ⟨p 0, ⟨?_, ?_⟩, rfl, ?_, ?_⟩
          · rw [e0, middleX, habs]; linarith
          · rw [e0, middleX, habs]; linarith [ht.2]
          · rw [e1, e0, middleX, habs]; ring
          · norm_num at e2 ⊢; exact e2
        · rw [hθ, abs_of_pos (by linarith)]; exact hc
      · obtain ⟨i, o, hh, habs⟩ := turn_of_lt (show t < -3 by linarith)
        have hθ : cornerTime (p 0) = -t := by rw [e0, middleX, habs, cornerTime]; ring
        have hs : step (p 0) = 0 := step_of_ge (by rw [e0, middleX, habs]; linarith)
        refine ⟨?_, ?_⟩
        · simp only [crossed, mem_union, mem_band, id]
          rw [o] at e1
          rw [i, o, hh, hill_zero] at e2
          refine Or.inl ⟨p 0, ⟨?_, ?_⟩, rfl, ?_, ?_⟩
          · rw [e0, middleX, habs]; linarith
          · rw [e0, middleX, habs]; linarith [ht.1]
          · rw [e1, e0]; ring
          · simpa [hs] using e2
        · rw [hθ, abs_neg, abs_of_neg (by linarith)]; linarith

end Skein.RogerYang.Quantum.Middle

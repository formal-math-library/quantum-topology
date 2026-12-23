/-
Coordinates of space about the core of a leaf of the star with twisted leaves.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackModel
import Canon.Lemmas.Clasper.RoundTube
import Canon.Lemmas.Links5.Proofs.TwistedStar.Curve
import Canon.Lemmas.Links5.Proofs.TwistedStar.RayMap

/-!
# Coordinates about the core of a leaf

The box of a leaf is read from the official annulus by `Clasper.ModelBridge.leafBack`.  Its
coordinates are spread out over all of space, and then the plane is stretched along the half lines
from the axis so that the core becomes round.

## Main definitions and results

* `Links5.TwistedStar.leafFrame`: the embedding of space into the box.
* `Links5.TwistedStar.coreFrame`: coordinates of the box in which the core is round.
* `Links5.TwistedStar.coreFrame_coreRibbon`: the ribbon about the core runs in the twisted leaf.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.TwistedStar

open Canon.UnknotTube (V contDiff_coord)
open Canon.PoincareStar
open Clasper Clasper.ModelBridge

/-! ### Spreading out the box -/

/-- A position along the slot, squeezed on the far side of the axis. -/
def slotPlace : ℝ → ℝ := mix (-1 / 2) 0 squeeze id

variable {x : ℝ}

theorem slotPlace_of_nonpos (h : x ≤ 0) : slotPlace x = squeeze x := by
  rcases le_or_gt x (-1 / 2) with h' | h'
  · exact mix_eq_left (by norm_num) h'
  · rw [slotPlace, mix, squeeze_eq_self (abs_le.2 ⟨by linarith, by linarith⟩), id]
    ring

theorem slotPlace_of_nonneg (h : 0 ≤ x) : slotPlace x = x := mix_eq_right (by norm_num) h

theorem exists_hasDerivAt_slotPlace (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt slotPlace d x := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeeze x
  exact exists_hasDerivAt_mix (by norm_num) h hd (hasDerivAt_id x) one_pos fun hx => by
    rw [squeeze_eq_self (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), id]

/-- The points of the box, from coordinates that run over all of space. -/
def spread (p : V) : V := !₂[slotPlace (p 0), breadth * squeeze (p 1), 18 / 100 * p 2]

theorem contDiff_spread : ContDiff ℝ ∞ spread := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_mix contDiff_squeeze contDiff_id).comp (contDiff_coord 0)
  · exact contDiff_const.mul (contDiff_squeeze.comp (contDiff_coord 1))
  · exact contDiff_const.mul (contDiff_coord 2)

theorem injective_spread : Injective spread := by
  intro p q h
  have h0 := congrArg (fun r : V => r 0) h
  have h1 := congrArg (fun r : V => r 1) h
  have h2 := congrArg (fun r : V => r 2) h
  simp [spread, breadth] at h0 h1 h2
  ext i
  fin_cases i
  · exact (strictMono_of_exists_hasDerivAt exists_hasDerivAt_slotPlace).injective h0
  · exact strictMono_squeeze.injective h1
  · exact h2

theorem posDerivAt_spread (p : V) : PosDerivAt spread p := by
  refine .of_triangular (contDiff_spread.differentiable (by simp) p) (Equiv.refl _)
    (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;> simp [spread] at hij ⊢
  · fin_cases i
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_slotPlace (p 0)
      exact ⟨d, hd, by simpa [spread] using
        HasDerivAt.comp_const_add (p 0) 0 (f := slotPlace) (by rwa [add_zero])⟩
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeeze (p 1)
      exact ⟨breadth * d, by norm_num [breadth, hd], by simpa [spread] using
        (HasDerivAt.comp_const_add (p 1) 0 (f := squeeze) (by rwa [add_zero])).const_mul breadth⟩
    · exact ⟨18 / 100, by norm_num, by
        simpa [spread] using ((hasDerivAt_id (0 : ℝ)).const_add (p 2)).const_mul (18 / 100)⟩

/-- The embedding of space into the box of a leaf. -/
def leafFrame (p : V) : V := endBack (spread p)

/-- Where the arm does not begin the plane of the leaf is flat. -/
theorem armRise_eq_zero (h : x ≤ 1) (y : ℝ) :
    armRise .diskLeaf x y = 0 := by
  have e : endUExt 1 = 1 := by
    rw [endUExt_eq (by norm_num), endU_eq_squeeze le_rfl, squeeze_eq_self (by norm_num)]
  have h1 : endX x ≤ 1 :=
    ((strictMono_of_exists_hasDerivAt endX_props.2.2.2).monotone (h.trans e.ge)).trans
      (endX_props.2.1 1).le
  simp [armRise, armLift, armSlope, step_eq_zero (by norm_num : (1 : ℝ) < 8 / 5) h1]

/-- On the far side of the axis the embedding keeps the horizontal coordinates. -/
theorem leafFrame_of_nonpos {p : V} (h0 : p 0 ≤ 0) (h0' : -8 / 5 ≤ p 0) (h1 : |p 1| ≤ 8 / 5)
    (h2 : |6 * p 2| ≤ 1) : leafFrame p = !₂[p 0, p 1, 6 * p 2] := by
  have hs : squeeze (p 0) ≤ 0 := by
    have := strictMono_squeeze.monotone h0
    rwa [squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at this
  have e0 : settle (squeeze (p 0)) = p 0 :=
    settle_squeeze (abs_le.2 ⟨by linarith, by linarith⟩)
  have e1 : settle (squeeze (p 1)) = p 1 := settle_squeeze h1
  have e2 : settle (6 * p 2) = 6 * p 2 := settle_eq_self h2
  have e3 : (100 * (18 / 100 * p 2) - 0) / 3 = 6 * p 2 := by ring
  have hb : breadth ≠ 0 := by norm_num [breadth]
  ext i
  fin_cases i <;>
    simp [leafFrame, endBack, endSettle, endSolve, spread, slotPlace_of_nonpos h0,
      slotStep_eq_zero (show squeeze (p 0) ≤ 79 / 50 by linarith),
      axisRun_bounds.1 (show squeeze (p 0) ≤ 79 / 50 by linarith),
      armRise_eq_zero (show squeeze (p 0) ≤ 1 by linarith), hb, e0, e1]
  rw [← e2, ← e3]
  ring_nf

/-- On the near side of the axis the embedding stays there. -/
theorem leafFrame_zero_nonneg {p : V} (h : 0 ≤ p 0) : 0 ≤ leafFrame p 0 := by
  have h0 : axisRun 0 0 = 0 := by
    rw [axisRun_bounds.1 (by norm_num), settle_eq_self (by norm_num)]
  have h1 := (strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun).monotone h
  simpa [leafFrame, endBack, endSettle, endSolve, spread, slotPlace_of_nonneg h, h0] using h1

/-! ### The ribbon -/

/-- The point of the plane over the direction `e` at the fraction `exp (-s / 32)` of the distance
of the core. -/
def coreRay (e : ℂ) (s : ℝ) : ℂ := ((coreDist e * Real.exp (-s / 32) : ℝ) : ℂ) * e

/-- Coordinates of the box in which the core is the round circle of radius `2`. -/
def coreFrame (p : ℝ × ℂ) : V := leafFrame (planeChart.symm (rayMap (rayFactor coreDist) p))

theorem exp_div_le {a : ℝ} (h : a ≤ 1) : Real.exp (a / 32) ≤ 16 / 15 := by
  have h1 := Real.add_one_le_exp (-(a / 32))
  rw [Real.exp_neg] at h1
  have h2 : (15 / 16 : ℝ) ≤ (Real.exp (a / 32))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h2
  exact h2.trans (by norm_num)

/-- On the far side of the axis the points near the core keep their coordinates. -/
theorem leafFrame_coreDist {e : ℂ} (he : ‖e‖ = 1) (h : e.re ≤ 0) {a b : ℝ} (ha : a ≤ 1)
    (hb : |6 * b| ≤ 1) :
    leafFrame (planeChart.symm (b, ((coreDist e * Real.exp (a / 32) : ℝ) : ℂ) * e)) =
      !₂[coreDist e * Real.exp (a / 32) * e.re, coreDist e * Real.exp (a / 32) * e.im, 6 * b] := by
  have h0 := coreDist_ge he
  have h1 := coreDist_le he h
  have h2 := exp_div_le ha
  have h3 := Real.exp_pos (a / 32)
  set r := coreDist e * Real.exp (a / 32) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 8 / 5 := by nlinarith
  have hx := abs_le.1 ((Complex.abs_re_le_norm e).trans he.le)
  have hy := (Complex.abs_im_le_norm e).trans he.le
  have e0 : planeChart.symm (b, (r : ℂ) * e) = !₂[r * e.re, r * e.im, b] := by
    rw [planeChart_symm_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rw [e0, leafFrame_of_nonpos]
  · simp
  · simpa using mul_nonpos_of_nonneg_of_nonpos hr0 h
  · show -8 / 5 ≤ r * e.re
    nlinarith
  · show |r * e.im| ≤ 8 / 5
    rw [abs_mul, abs_of_nonneg hr0]
    nlinarith [abs_nonneg e.im]
  · exact hb

/-- **The ribbon about the core runs in the twisted leaf.** -/
theorem coreFrame_coreRibbon {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    coreFrame (roundTube (t, coreRibbon (Complex.exp (t * Complex.I)) * s)) =
      twist (1 : ℤ) (leafFrame (planeChart.symm
        (0, coreRay (Complex.exp (t * Complex.I)) s))) := by
  set e := Complex.exp (t * Complex.I) with he'
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  obtain ⟨hs0, hs1⟩ := hs
  have hρ := coreDist_ge he
  -- a point beside the core
  have hround : ∀ w : ℂ, -1 ≤ w.re → coreFrame (roundTube (t, w)) = leafFrame (planeChart.symm
      (-w.im, ((coreDist e * Real.exp (2 * w.re) : ℝ) : ℂ) * e)) := fun w hw => by
    rw [coreFrame, roundTube, ← he', rayMap_rayFactor _ _ he (by linarith),
      show 2 * (2 + w.re) - 4 = 2 * w.re by ring]
  by_cases h : 0 ≤ e.re ∨ -e.re ≤ 4 * |e.im|
  · have hw : coreRibbon e * s = ((-(s / 64) : ℝ) : ℂ) := by
      rw [coreRibbon, coreTurn_eq_one h]
      push_cast
      ring
    rw [hw, hround _ (by rw [Complex.ofReal_re]; linarith), Complex.ofReal_im, Complex.ofReal_re,
      neg_zero, show 2 * -(s / 64) = -s / 32 by ring, twist_eq_self]
    · rfl
    · by_cases hre : 0 ≤ e.re
      · refine Or.inl (leafFrame_zero_nonneg ?_)
        rw [planeChart_symm_apply, coreRay, Complex.re_ofReal_mul]
        exact mul_nonneg (by positivity) hre
      · refine Or.inr ?_
        have h' := h.resolve_left hre
        rw [coreRay, leafFrame_coreDist he (not_le.1 hre).le (by linarith) (by norm_num)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hr0 : 0 ≤ coreDist e * Real.exp (-s / 32) := by positivity
        rw [abs_mul, abs_of_nonneg hr0]
        nlinarith
  · obtain ⟨hre, hlt⟩ := not_or.1 h
    rw [not_le] at hre hlt
    have hx : e.re ≤ -9 / 10 := by
      have := re_sq_add_im_sq he
      nlinarith [sq_abs e.im, abs_nonneg e.im]
    set θ := Canon.PoincareStar.twistAngle (e.im / e.re) with hθ
    have hturn : coreTurn e = ⟨Real.cos θ, -Real.sin θ⟩ := by
      rw [coreTurn, if_pos hre, ← Complex.ofReal_neg]
      exact Complex.ext ((Complex.exp_ofReal_mul_I_re _).trans (Real.cos_neg _))
        ((Complex.exp_ofReal_mul_I_im _).trans (Real.sin_neg _))
    have hwre : (coreRibbon e * s).re = -(s * Real.cos θ) / 64 := by
      rw [mul_comm, Complex.re_ofReal_mul, coreRibbon, Complex.neg_re, Complex.re_ofReal_mul, hturn]
      ring
    have hwim : (coreRibbon e * s).im = s * Real.sin θ / 64 := by
      rw [mul_comm, Complex.im_ofReal_mul, coreRibbon, Complex.neg_im, Complex.im_ofReal_mul, hturn]
      ring
    have hcos := abs_le.1 (Real.abs_cos_le_one θ)
    have hsin := abs_le.1 (Real.abs_sin_le_one θ)
    have hsc : -1 ≤ s * Real.cos θ ∧ s * Real.cos θ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hss : -1 ≤ s * Real.sin θ ∧ s * Real.sin θ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rw [hround _ (by rw [hwre]; linarith), hwre, hwim,
      show 2 * (-(s * Real.cos θ) / 64) = -(s * Real.cos θ) / 32 by ring,
      leafFrame_coreDist he hre.le (by linarith) (by rw [abs_le]; constructor <;> linarith),
      coreRay, leafFrame_coreDist he hre.le (by linarith) (by norm_num)]
    have hhair := coreDist_mul_re hx
    have hh0 := (hairAt_neg (e.im / e.re)).ne
    have hE := Real.exp_pos (-s / 32)
    have ht : coreDist e * Real.exp (-s / 32) * e.im / (coreDist e * Real.exp (-s / 32) * e.re) =
        e.im / e.re := mul_div_mul_left _ _ (by positivity)
    have hneg : coreDist e * Real.exp (-s / 32) * e.re < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hre
    have hU : Real.log (coreDist e * Real.exp (-s / 32) * e.re / hairAt (e.im / e.re)) =
        -s / 32 := by
      rw [← hhair, show coreDist e * Real.exp (-s / 32) * e.re / (coreDist e * e.re) =
        Real.exp (-s / 32) from ?_, Real.log_exp]
      have : coreDist e ≠ 0 := by positivity
      field_simp [hre.ne]
    ext i
    fin_cases i <;> simp [twist, hneg, twistFormula, planeU, ht, hU, ← hθ]
    · rw [← hhair]
      ring_nf
    · rw [← hhair]
      have := hre.ne
      field_simp
    · ring

end Links5.TwistedStar

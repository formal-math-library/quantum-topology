/-
The plane of a leaf about its core: the ribbon in the annulus and the disc bounded by the core.
-/
import Canon.Lemmas.Links5.Proofs.TwistedStar.LeafFrame

/-!
# The disc bounded by the core of a leaf

Near the core the coordinates `Links5.TwistedStar.leafFrame` read the plane of the official annulus.
The core and the ribbon lie in the annulus, and the disc that the core bounds touches the end of the
edge in one point.

## Main definitions and results

* `Links5.TwistedStar.planePlace`: the point of the official plane.
* `Links5.TwistedStar.planePlace_coreRay_mem`: the ribbon lies in the annulus.
* `Links5.TwistedStar.re_planePlace_le`: the disc reaches the end of the edge in one point.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Links5.TwistedStar

open Canon.UnknotTube (V)
open Clasper Clasper.ModelBridge Published5.SpecialLeaf

/-- The point of the official plane that is read as the point `ζ`. -/
def planePlace (ζ : ℂ) : ℂ := ⟨slotPlace ζ.re, breadth * squeeze ζ.im⟩

theorem spread_planeChart_symm (ζ : ℂ) :
    spread (planeChart.symm (0, ζ)) = planeChart.symm (0, planePlace ζ) := by
  ext i
  fin_cases i <;> simp [spread, planeChart_symm_apply, planePlace]

theorem holeDist_planePlace (ζ : ℂ) :
    holeDist (planeChart.symm (0, planePlace ζ)) = slotPlace ζ.re ^ 2 + squeeze ζ.im ^ 2 := by
  simp [holeDist, planeChart_symm_apply, planePlace, breadth]

/-- Off the middle of the annulus the coordinates read the official plane. -/
theorem leafFrame_eq_leafBack {ζ : ℂ} (h : 16 / 25 ≤ slotPlace ζ.re ^ 2 + squeeze ζ.im ^ 2) :
    leafFrame (planeChart.symm (0, ζ)) = leafBack (planeChart.symm (0, planePlace ζ)) := by
  rw [leafFrame, spread_planeChart_symm, leafBack, holePush_eq_self]
  rwa [holeDist_planePlace]

theorem abs_squeeze_le (x : ℝ) : |squeeze x| ≤ 101 / 100 * |x| := by
  rcases le_or_gt |x| 1 with h | h
  · rw [squeeze_eq_self h]
    linarith [abs_nonneg x]
  · linarith [abs_squeeze_lt x]

theorem min_le_abs_squeeze (x : ℝ) : min |x| 1 ≤ |squeeze x| :=
  le_abs_squeeze (min_le_right _ _) (min_le_left _ _)

theorem min_le_abs_slotPlace (x : ℝ) : min |x| 1 ≤ |slotPlace x| := by
  rcases le_total x 0 with h | h
  · rw [slotPlace_of_nonpos h]
    exact min_le_abs_squeeze x
  · rw [slotPlace_of_nonneg h]
    exact min_le_left _ _

/-- A point at some distance from the axis is read off the middle of the annulus. -/
theorem le_slotPlace_sq_add {ζ : ℂ} (h : 4 / 5 ≤ ‖ζ‖) :
    16 / 25 ≤ slotPlace ζ.re ^ 2 + squeeze ζ.im ^ 2 := by
  have h0 := Complex.sq_norm ζ
  rw [Complex.normSq_apply, ← abs_mul_abs_self ζ.re, ← abs_mul_abs_self ζ.im] at h0
  have h1 := min_le_abs_slotPlace ζ.re
  have h2 := min_le_abs_squeeze ζ.im
  rw [← sq_abs (slotPlace ζ.re), ← sq_abs (squeeze ζ.im)]
  rcases le_total |ζ.re| 1 with a | a
  · rcases le_total |ζ.im| 1 with b | b
    · rw [min_eq_left a] at h1
      rw [min_eq_left b] at h2
      nlinarith [abs_nonneg ζ.re, abs_nonneg ζ.im, norm_nonneg ζ]
    · rw [min_eq_right b] at h2
      nlinarith [sq_nonneg |slotPlace ζ.re|]
  · rw [min_eq_right a] at h1
    nlinarith [sq_nonneg |squeeze ζ.im|]

/-- The ribbon lies in the annulus. -/
theorem planePlace_coreRay_mem {e : ℂ} (he : ‖e‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    4 / 5 ≤ ‖coreRay e s‖ ∧ ((0 : ℝ), planePlace (coreRay e s)) ∈ stdAnnulus := by
  have hρ := coreDist_ge he
  have h1 : Real.exp (-s / 32) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
  have h2 : 31 / 32 ≤ Real.exp (-s / 32) := by linarith [Real.add_one_le_exp (-s / 32), hs.2]
  set r := coreDist e * Real.exp (-s / 32) with hr
  have hr0 : 0 ≤ r := by positivity
  have hn : ‖coreRay e s‖ = r := by
    rw [coreRay, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
  have hr1 : 4 / 5 ≤ r := by nlinarith
  have h3 := le_slotPlace_sq_add (hn ▸ hr1)
  have hre : (coreRay e s).re = r * e.re := Complex.re_ofReal_mul _ _
  have him : (coreRay e s).im = r * e.im := Complex.im_ofReal_mul _ _
  have hle : slotPlace (coreRay e s).re ^ 2 + (breadth * squeeze (coreRay e s).im) ^ 2 ≤ 4 := by
    have hb : breadth ^ 2 ≤ 311 / 200 := by norm_num [breadth]
    rcases le_or_gt e.re 0 with h | h
    · rw [slotPlace_of_nonpos (by rw [hre]; exact mul_nonpos_of_nonneg_of_nonpos hr0 h), mul_pow,
        ← sq_abs (squeeze (coreRay e s).re), ← sq_abs (squeeze (coreRay e s).im)]
      have h4 := (abs_squeeze_lt (coreRay e s).re).le
      have h5 := (abs_squeeze_lt (coreRay e s).im).le
      have h6 : |squeeze (coreRay e s).re| ^ 2 ≤ 21 / 20 := by
        nlinarith [abs_nonneg (squeeze (coreRay e s).re)]
      have h7 : |squeeze (coreRay e s).im| ^ 2 ≤ 21 / 20 := by
        nlinarith [abs_nonneg (squeeze (coreRay e s).im)]
      nlinarith [sq_nonneg |squeeze (coreRay e s).im|]
    · have hx := (Complex.re_le_norm e).trans he.le
      have hy := re_sq_add_im_sq he
      have h5 : squeeze (coreRay e s).im ^ 2 ≤ (101 / 100) ^ 2 * (r ^ 2 * e.im ^ 2) := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_squeeze_le (coreRay e s).im) 2
        rwa [sq_abs, mul_pow, sq_abs, him, mul_pow, ← him] at this
      have h6 : r * (8 - 3 * e.re) ≤ 10 := by
        have h7 : r ≤ coreDist e := mul_le_of_le_one_right (by positivity) h1
        rw [coreDist_of_ge (by linarith)] at h7
        exact (le_div_iff₀ (by linarith)).1 h7
      have h8 : r ^ 2 * (8 - 3 * e.re) ^ 2 ≤ 100 := by
        have := pow_le_pow_left₀ (mul_nonneg hr0 (by linarith)) h6 2
        rw [mul_pow] at this
        linarith
      have h9 : 25 * (e.re ^ 2 + 8 / 5 * e.im ^ 2) ≤ (8 - 3 * e.re) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hx) (show 0 ≤ 24 - 24 * e.re by linarith)]
      have h10 := mul_le_mul_of_nonneg_left h9 (sq_nonneg r)
      rw [slotPlace_of_nonneg (by rw [hre]; exact mul_nonneg hr0 h.le), mul_pow, hre, mul_pow]
      have h11 : breadth ^ 2 * squeeze (coreRay e s).im ^ 2 ≤ 8 / 5 * (r ^ 2 * e.im ^ 2) := by
        nlinarith [sq_nonneg (squeeze (coreRay e s).im), mul_nonneg (sq_nonneg r) (sq_nonneg e.im)]
      nlinarith
  have hsq := Complex.sq_norm (planePlace (coreRay e s))
  rw [Complex.normSq_apply, ← sq, ← sq] at hsq
  have hnorm : ‖planePlace (coreRay e s)‖ ≤ 2 :=
    le_of_sq_le_sq (by rw [hsq]; exact hle.trans (by norm_num)) (by norm_num)
  refine ⟨hn ▸ hr1, ⟨rfl, hnorm.trans (by norm_num), fun k => ?_⟩, ?_⟩
  · refine (Complex.re_le_norm _).trans ?_
    rwa [norm_mul, Complex.norm_conj, norm_slotDir, one_mul]
  · have h4 : 1 ≤ breadth ^ 2 := by norm_num [breadth]
    have h5 : (planePlace (coreRay e s)).re ^ 2 + (planePlace (coreRay e s)).im ^ 2 =
        slotPlace (coreRay e s).re ^ 2 + breadth ^ 2 * squeeze (coreRay e s).im ^ 2 := by
      rw [← mul_pow]
      rfl
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (squeeze (coreRay e s).im)]

/-- The point of the core at the end of the edge. -/
theorem planePlace_two : coreRay 1 0 = 2 ∧ planePlace 2 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [coreRay, coreDist_of_ge (by norm_num)]
    norm_num
  · refine Complex.ext ?_ ?_
    · exact slotPlace_of_nonneg (by norm_num)
    · simp [planePlace, squeeze_eq_self]

theorem rayFactor_two (ρ : ℂ → ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    rayFactor ρ (((2 : ℝ) : ℂ) * e) = ρ e / 2 := by
  have h : ‖((2 : ℝ) : ℂ) * e‖ = 2 := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg two_pos.le]
  rw [rayFactor, h, planeDirection_mul he two_pos, cutOff_of_ge one_le_two,
    show (2 * 2 - 4 : ℝ) = 0 by norm_num, Real.exp_zero]
  ring

/-- **The disc bounded by the core reaches the end of the edge in one point.** -/
theorem re_planePlace_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    slotPlace (rayFactor coreDist ζ * ζ.re) ≤ 2 ∧
      (slotPlace (rayFactor coreDist ζ * ζ.re) = 2 → ζ = 2) := by
  have hm := rayFactor_pos (ρ := coreDist) (fun e he => coreDist_ge he) ζ
  rcases le_or_gt ζ.re 0 with h | h
  · have h1 : slotPlace (rayFactor coreDist ζ * ζ.re) < 2 := by
      rw [slotPlace_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le h)]
      linarith [(abs_lt.1 (abs_squeeze_lt (rayFactor coreDist ζ * ζ.re))).2]
    exact ⟨h1.le, fun h2 => absurd h2 h1.ne⟩
  have hζ0 : ζ ≠ 0 := fun h0 => by simp [h0] at h
  have hn := norm_pos_iff.2 hζ0
  set e := planeDirection ζ with hedef
  have he : ‖e‖ = 1 := norm_planeDirection hζ0
  have hζe : (‖ζ‖ : ℂ) * e = ζ := norm_mul_planeDirection hζ0
  have hre : ζ.re = ‖ζ‖ * e.re := by
    conv_lhs => rw [← hζe]
    exact Complex.re_ofReal_mul _ _
  have hx0 : 0 < e.re := (mul_pos_iff_of_pos_left hn).1 (hre ▸ h)
  have hx1 := (Complex.re_le_norm e).trans he.le
  have h1 : rayFactor coreDist ζ ≤ coreDist e / 2 := by
    rw [← rayFactor_two coreDist he]
    conv_lhs => rw [← hζe]
    exact monotoneOn_rayFactor (fun e he => coreDist_ge he) (norm_ne_zero_iff.1 (by rw [he]; simp))
      (mem_Ioi.2 hn) (mem_Ioi.2 two_pos) hζ
  rw [coreDist_of_ge (by linarith)] at h1
  have h2 : rayFactor coreDist ζ * e.re ≤ (1 + e.re) / 2 := by
    refine (mul_le_mul_of_nonneg_right h1 hx0.le).trans ?_
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : rayFactor coreDist ζ * ζ.re ≤ ‖ζ‖ * ((1 + e.re) / 2) := by
    rw [hre, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 hn.le
  rw [slotPlace_of_nonneg (mul_nonneg hm.le h.le)]
  refine ⟨by nlinarith, fun h4 => ?_⟩
  have hx : e.re = 1 := by nlinarith
  have hr : ‖ζ‖ = 2 := by nlinarith
  have hy : e.im = 0 := by
    have := re_sq_add_im_sq he
    rw [hx] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  rw [← hζe, hr, show e = 1 from Complex.ext hx hy]
  norm_num

end Links5.TwistedStar

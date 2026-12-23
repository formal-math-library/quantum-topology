/-
The shells of the model of a box are spheres about the poles.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelMap
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.PoleFacts

/-!
# The shells of the sum model

In the chart at the pole of sign `τ` the latitude of a point at distance `r` from the centre is
`τ / r` and its direction is that of the point.  So for `r ≤ 1 / 8` the spread latitude is
`2 τ / r`, the spread latitudes beyond `16` are taken in these balls only, and the inversion of
the ball keeps the directions from one pole to the other.

## Main results

* `SeibergWitten.TorsionSide.BallCut.modelLatitude_poleChart`: the latitude in the balls.
* `SeibergWitten.TorsionSide.BallCut.latLong_poleChart_invertBall`,
  `BallCut.modelLatitude_poleChart_invertBall`: the pairing of the two shells.
* `SeibergWitten.TorsionSide.BallCut.exists_poleChart_of_le_modelLatitude`: the converse.
-/

open Complex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {τ s : ℝ}

theorem sqrt_sizeSq_smul {d : ℝ} (hd : 0 ≤ d) (X : ℝ × ℂ) :
    √(sizeSq (d • X)) = d * √(sizeSq X) := by
  rw [sizeSq_smul, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd]

theorem sizeSq_pos {X : ℝ × ℂ} (hX : X ≠ 0) : 0 < sizeSq X := by
  refine lt_of_le_of_ne (by simp only [sizeSq]; positivity) fun h => hX ?_
  simp only [sizeSq] at h
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
  exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1)
    (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

theorem sqrt_sizeSq_invertBall (X : ℝ × ℂ) :
    √(sizeSq (invertBall X)) = (√(sizeSq X))⁻¹ := by
  rw [← Real.sqrt_inv]
  congr 1
  rw [invertBall, sizeSq_smul, show sizeSq (-X.1, X.2) = sizeSq X by simp [sizeSq], sq, mul_assoc]
  rcases eq_or_ne (sizeSq X) 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h, mul_one]

theorem poleDist_polePoint (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    poleDist (polePoint τ s X) = (√(1 + sizeSq X))⁻¹ * √(sizeSq X) := by
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [poleDist, ← Real.sqrt_sq (inv_nonneg.2 (sqrt_one_add_sizeSq_pos X).le),
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [polePoint, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Complex.normSq_eq_norm_sq, normSq_add_mul_I, smul_re, add_re, ofReal_re, mul_re, I_re, I_im,
    ofReal_im, smul_eq_mul, mul_zero, mul_one, sub_zero, add_zero]
  rw [sizeSq, ← Complex.normSq_eq_norm_sq, normSq_apply, neg_sq, hτ2, hs2]
  ring

theorem polePoint_re (X : ℝ × ℂ) :
    (polePoint τ s X).1.re = (√(1 + sizeSq X))⁻¹ * (s * X.2.im) := by
  simp [polePoint]

theorem latLong_poleChart (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    latLong (toBall (poleChart τ s X)) = (τ / √(sizeSq X),
      (√(sizeSq X) + s * X.2.im)⁻¹ • (((-τ * X.1 : ℝ) : ℂ) + X.2.re * I)) := by
  have hR := (sqrt_one_add_sizeSq_pos X).ne'
  rw [toBall_poleChart hτ hs, latLong, poleDist_polePoint hτ hs, polePoint_re]
  refine Prod.ext ?_ ?_
  · simp only [polePoint, Prod.smul_fst, smul_im, add_im, ofReal_im, mul_im, I_im, ofReal_re, I_re,
      smul_eq_mul, zero_add, mul_one, zero_mul, add_zero]
    rw [mul_div_mul_left _ _ (inv_ne_zero hR)]
  · rw [polePoint, Prod.smul_snd, smul_smul, ← mul_add, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel₀ hR, mul_one]

theorem mem_modelNorth_poleChart (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    poleChart τ s X ∈ modelNorth ↔ 0 < √(sizeSq X) + s * X.2.im := by
  simp only [modelNorth, Set.mem_ofPred_eq, toBall_poleChart hτ hs, poleDist_polePoint hτ hs,
    polePoint_re, ← mul_add, mul_pos_iff_of_pos_left (inv_pos.2 (sqrt_one_add_sizeSq_pos X))]

theorem share_poleChart (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    (toBall (poleChart τ s X)).1.re / poleDist (toBall (poleChart τ s X)) =
      s * X.2.im / √(sizeSq X) := by
  rw [toBall_poleChart hτ hs, poleDist_polePoint hτ hs, polePoint_re,
    mul_div_mul_left _ _ (inv_ne_zero (sqrt_one_add_sizeSq_pos X).ne')]

/-- **The spread latitude in the balls.** -/
theorem modelLatitude_poleChart (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) {X : ℝ × ℂ}
    (h0 : 0 < √(sizeSq X)) (h1 : √(sizeSq X) ≤ 1 / 8) :
    modelLatitude (poleChart τ s X) = τ * 2 / √(sizeSq X) := by
  have hlat := congrArg Prod.fst (latLong_poleChart hτ hs X)
  simp only [latLong] at hlat
  have habs : 8 ≤ |τ / √(sizeSq X)| := by
    rw [abs_div, abs_of_pos h0, show |τ| = 1 by rcases hτ with rfl | rfl <;> norm_num,
      le_div_iff₀ h0]
    linarith
  rw [modelLatitude, hlat, spread_of_ge habs]
  ring

/-! ### The pairing -/

theorem poleChart_mem_modelNorth_invertBall (hs : s = 1 ∨ s = -1) {d : ℝ} (hd : 0 < d)
    {X : ℝ × ℂ} (hX : X ≠ 0) :
    poleChart 1 s (d • X) ∈ modelNorth ↔ poleChart (-1) s (d • invertBall X) ∈ modelNorth := by
  have hr : 0 < √(sizeSq X) := Real.sqrt_pos.2 (sizeSq_pos hX)
  rw [mem_modelNorth_poleChart (Or.inl rfl) hs, mem_modelNorth_poleChart (Or.inr rfl) hs,
    sqrt_sizeSq_smul hd.le, sqrt_sizeSq_smul hd.le, sqrt_sizeSq_invertBall]
  simp only [invertBall, Prod.smul_snd, smul_im, smul_eq_mul]
  rw [← Real.sq_sqrt (sizeSq_pos hX).le,
    show d * (√(√(sizeSq X) ^ 2))⁻¹ + s * (d * ((√(sizeSq X) ^ 2)⁻¹ * X.2.im)) =
      d * ((√(sizeSq X) ^ 2)⁻¹ * (√(sizeSq X) + s * X.2.im)) by
        rw [Real.sqrt_sq hr.le]; field_simp,
    Real.sqrt_sq hr.le, show d * √(sizeSq X) + s * (d * X.2.im) = d * (√(sizeSq X) + s * X.2.im) by
      ring, mul_pos_iff_of_pos_left hd, mul_pos_iff_of_pos_left hd,
    mul_pos_iff_of_pos_left (by positivity)]

/-- **The directions of paired points agree.** -/
theorem latLong_poleChart_invertBall (hs : s = 1 ∨ s = -1) {d : ℝ} (hd : 0 < d) {X : ℝ × ℂ}
    (hX : X ≠ 0) :
    (latLong (toBall (poleChart 1 s (d • X)))).2 =
      (latLong (toBall (poleChart (-1) s (d • invertBall X)))).2 := by
  set r := √(sizeSq X) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (sizeSq_pos hX)
  have hsq : r ^ 2 = sizeSq X := Real.sq_sqrt (sizeSq_pos hX).le
  set k := r⁻¹ ^ 2
  have hk : (sizeSq X)⁻¹ = k := by rw [← hsq]; exact (inv_pow r 2).symm
  have hk0 : k ≠ 0 := pow_ne_zero 2 (inv_ne_zero hr.ne')
  rw [latLong_poleChart (Or.inl rfl) hs, latLong_poleChart (Or.inr rfl) hs,
    sqrt_sizeSq_smul hd.le, sqrt_sizeSq_smul hd.le, sqrt_sizeSq_invertBall, ← hrdef]
  simp only [invertBall, hk, Prod.smul_fst, Prod.smul_snd, smul_im, smul_re, smul_eq_mul]
  rw [show d * r⁻¹ + s * (d * (k * X.2.im)) = k * (d * r + s * (d * X.2.im)) by
      simp only [k]; field_simp,
    show ((-(-1) * (d * (k * -X.1)) : ℝ) : ℂ) + (d * (k * X.2.re) : ℝ) * I =
      k • (((-1 * (d * X.1) : ℝ) : ℂ) + (d * X.2.re : ℝ) * I) by
      rw [real_smul]; push_cast; ring,
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hk0, mul_one]

/-- The spread latitudes of paired points. -/
theorem modelLatitude_poleChart_invertBall (hs : s = 1 ∨ s = -1) {d : ℝ} (hd : 0 < d) {X : ℝ × ℂ}
    (hX : X ≠ 0) (h1 : d * √(sizeSq X) ≤ 1 / 8) (h2 : d / √(sizeSq X) ≤ 1 / 8) :
    modelLatitude (poleChart 1 s (d • X)) = 2 / (d * √(sizeSq X)) ∧
      modelLatitude (poleChart (-1) s (d • invertBall X)) = -(2 * √(sizeSq X) / d) := by
  have hr : 0 < √(sizeSq X) := Real.sqrt_pos.2 (sizeSq_pos hX)
  have e1 := sqrt_sizeSq_smul hd.le X
  have e2 : √(sizeSq (d • invertBall X)) = d / √(sizeSq X) := by
    rw [sqrt_sizeSq_smul hd.le, sqrt_sizeSq_invertBall, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [modelLatitude_poleChart (Or.inl rfl) hs (by rw [e1]; positivity) (e1 ▸ h1), e1, one_mul]
  · rw [modelLatitude_poleChart (Or.inr rfl) hs (by rw [e2]; positivity) (e2 ▸ h2), e2]
    field_simp

/-! ### The converse -/

/-- A point of the sphere on the side of the pole is in its chart. -/
theorem polePoint_poleCoord (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) {v : ℂ × ℂ}
    (hv : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1) (hS : 0 < τ * v.1.im) :
    √(sizeSq (poleCoord τ s v)) = poleDist v / (τ * v.1.im) ∧
      polePoint τ s (poleCoord τ s v) = v := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set m := τ * v.1.im
  have hsize : sizeSq (poleCoord τ s v) = (‖v.2‖ ^ 2 + v.1.re ^ 2) / m ^ 2 := by
    have hin : sizeSq (-τ * v.2.re, ((v.2.im : ℝ) : ℂ) + ((s * v.1.re : ℝ) : ℂ) * I) =
        ‖v.2‖ ^ 2 + v.1.re ^ 2 := by
      rw [sizeSq, ← Complex.normSq_eq_norm_sq, normSq_add_mul_I, ← Complex.normSq_eq_norm_sq,
        normSq_apply]
      linear_combination v.2.re ^ 2 * hτ2 + v.1.re ^ 2 * hs2
    rw [poleCoord, sizeSq_smul, hin, inv_pow, inv_mul_eq_div]
  have h1 : 1 + sizeSq (poleCoord τ s v) = (1 / m) ^ 2 := by
    rw [hsize]
    field_simp
    rw [← Complex.normSq_eq_norm_sq, normSq_apply] at hv
    have : m ^ 2 = v.1.im ^ 2 := by rw [mul_pow, sq τ, hτ2, one_mul]
    rw [this]
    linear_combination hv
  refine ⟨?_, ?_⟩
  · rw [hsize, Real.sqrt_div' _ (sq_nonneg m), Real.sqrt_sq hS.le, poleDist]
  · rw [polePoint, h1, Real.sqrt_sq (by positivity), one_div, inv_inv]
    have hm : v.1.im ≠ 0 := right_ne_zero_of_mul hS.ne'
    rcases hτ with rfl | rfl <;> rcases hs with rfl | rfl <;>
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [poleCoord, m] <;>
      field_simp

/-- **Beyond `16` the spread latitude is taken in the balls only.** -/
theorem exists_poleChart_of_le_modelLatitude (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1)
    {p : ℝ × ℂ} {c : ℝ} (hc : 16 ≤ c) (hp : c ≤ τ * modelLatitude p) :
    ∃ X : ℝ × ℂ, 0 < √(sizeSq X) ∧ √(sizeSq X) ≤ 2 / c ∧ p = poleChart τ s X := by
  set v := toBall p with hvdef
  set x := v.1.im / poleDist v with hxdef
  set g := axisGain (v.1.re / poleDist v) with hgdef
  have hν : v.1.re / poleDist v ≤ 1 :=
    div_le_one_of_le₀ ((le_abs_self _).trans (Real.abs_le_sqrt (by
      linarith [sq_nonneg ‖v.2‖]))) (Real.sqrt_nonneg _)
  obtain ⟨hg1, hg2⟩ := axisGain_mem hν
  have hspread : c ≤ spread g (τ * x) := by
    rcases hτ with rfl | rfl
    · simpa [modelLatitude, ← hvdef, ← hxdef, ← hgdef] using hp
    · rw [neg_one_mul, spread_neg]
      simpa [modelLatitude, ← hvdef, ← hxdef, ← hgdef] using hp
  have h8 : 8 ≤ τ * x := by
    refine (strictMono_spread (g := g) (by linarith) (by linarith)).le_iff_le.1 ?_
    rw [spread_of_ge (show (8 : ℝ) ≤ |8| by norm_num)]
    linarith
  rw [spread_of_ge (h8.trans (le_abs_self _))] at hspread
  have hρ : 0 < poleDist v := by
    refine (Real.sqrt_nonneg _).lt_of_ne fun h => ?_
    rw [hxdef, poleDist, ← h, div_zero, mul_zero] at h8
    norm_num at h8
  have hS : 0 < τ * v.1.im := by
    have h := mul_pos (show 0 < τ * x by linarith) hρ
    rwa [hxdef, mul_assoc, div_mul_cancel₀ _ hρ.ne'] at h
  obtain ⟨hsize, hpt⟩ := polePoint_poleCoord hτ hs (sq_norm_toBall p) hS
  refine ⟨poleCoord τ s v, by rw [hsize]; positivity, ?_, ?_⟩
  · rw [hsize, show poleDist v / (τ * v.1.im) = 1 / (τ * x) by rw [hxdef]; field_simp,
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · rw [poleChart, hpt, ofBall_toBall]

end SeibergWitten.TorsionSide.BallCut

end

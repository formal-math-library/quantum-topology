/-
The volumes of small straight simplices.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance

/-!
# Small simplices

The volume of a straight simplex of hyperbolic space of a small size is at most a multiple of the
cube of the size, and some simplices attain a multiple of it.

## Main results

* `RefinedNotions.exists_small_simplex`
-/

noncomputable section

open Canon Canon.UpperHalfSpace3 Set

namespace RefinedNotions

/-- Near `(0, 1)` the form of a point is Lipschitz in the distance. -/
theorem norm_lorentzPoint_sub_le {p : Canon.UpperHalfSpace3} (hp : dist default p ≤ 1) :
    ‖lorentzPoint p - lorentzPoint default‖ ≤ 4 * dist default p := by
  set r := dist default p
  have hr : 0 ≤ r := dist_nonneg
  have h1 : lorentzPoint p 0 + lorentzPoint p 1 = 2 * Real.cosh r := formTrace_lorentzPoint p
  have h2 := (lorentzPoint_mem p).2
  have hs : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.2 hr
  have hc : Real.cosh r - 1 ≤ Real.sinh r := by
    have := Real.cosh_sub_sinh r
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hr)
    linarith
  have hc' := Real.one_le_cosh r
  have hs' : Real.sinh r ≤ 2 * r := by
    have e1 := abs_le.1 (Real.abs_exp_sub_one_le (x := r) (by rwa [abs_of_nonneg hr]))
    have e2 := abs_le.1 (Real.abs_exp_sub_one_le (x := -r) (by rwa [abs_neg, abs_of_nonneg hr]))
    rw [abs_neg] at e2
    rw [abs_of_nonneg hr] at e1 e2
    rw [Real.sinh_eq]
    linarith [e1.2, e2.1]
  have hq := Real.cosh_sq r
  have h3 : (lorentzPoint p 0 - lorentzPoint p 1) ^ 2 / 4 + lorentzPoint p 2 ^ 2 +
      lorentzPoint p 3 ^ 2 = Real.sinh r ^ 2 := by
    have : (lorentzPoint p 0 + lorentzPoint p 1) ^ 2 = 4 * Real.cosh r ^ 2 := by rw [h1]; ring
    nlinarith
  have a1 := abs_le_of_sq_le_sq' (a := (lorentzPoint p 0 - lorentzPoint p 1) / 2)
    (by nlinarith [sq_nonneg (lorentzPoint p 2), sq_nonneg (lorentzPoint p 3)]) hs
  have a2 := abs_le_of_sq_le_sq' (a := lorentzPoint p 2)
    (by nlinarith [sq_nonneg (lorentzPoint p 0 - lorentzPoint p 1),
      sq_nonneg (lorentzPoint p 3)]) hs
  have a3 := abs_le_of_sq_le_sq' (a := lorentzPoint p 3)
    (by nlinarith [sq_nonneg (lorentzPoint p 0 - lorentzPoint p 1),
      sq_nonneg (lorentzPoint p 2)]) hs
  have hd : lorentzPoint (default : Canon.UpperHalfSpace3) = ![1, 1, 0, 0] := by
    simp [lorentzPoint_eq, default_eq, axisPoint]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs, abs_le, hd]
  fin_cases k <;> simp <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The volume of a small simplex is at most a multiple of the cube of its size. -/
theorem exists_abs_straightVolume_le : ∃ (A : ℝ) (r₀ : ℝ), 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
    ∀ v : Fin 4 → Canon.UpperHalfSpace3, (∀ i j, dist (v i) (v j) ≤ r) →
      |straightVolume fun i => lorentzPoint (v i)| ≤ A * r ^ 3 := by
  obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near one_pos
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Fin 3 → Fin 4 → ℝ) 8).exists_bound_of_continuousOn
    continuous_basePointDet.continuousOn
  set g := gramVolume (formGram fun _ : Fin 4 => lorentzPoint default)
  refine ⟨2 * A * (|g| + 1), min 1 (δ / 8), lt_min one_pos (by positivity), fun r hr v hv => ?_⟩
  have hr1 := hr.2.trans_le (min_le_left _ _)
  have hr2 := (lt_div_iff₀ (by positivity)).1 (hr.2.trans_le (min_le_right _ _))
  obtain ⟨s, hs⟩ := exists_smul_eq_default (v 0)
  set x : Fin 4 → Fin 4 → ℝ := fun i => lorentzPoint (s • v i) with hx
  have e : (straightVolume fun i => lorentzPoint (v i)) = straightVolume x := by
    rw [← straightVolume_congr s]
    simp only [hx, lorentzPoint_smul]
  have hd : ∀ i, ‖x i - lorentzPoint default‖ ≤ 4 * r := fun i => by
    have : dist default (s • v i) ≤ r := by
      rw [← hs, dist_smul]
      exact hv 0 i
    exact (norm_lorentzPoint_sub_le (this.trans hr1.le)).trans (by linarith)
  set d : Fin 3 → Fin 4 → ℝ := fun j => r⁻¹ • (x j.succ - x j.castSucc) with hd'
  have hdx : x = stepTuple (lorentzPoint default) (r • d) := by
    have h0 : x 0 = lorentzPoint default := by rw [hx]; simp only [hs]
    funext k
    fin_cases k <;> simp [stepTuple, hd', smul_smul, mul_inv_cancel₀ hr.1.ne', h0]
  have hd8 : ‖d‖ ≤ 8 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => by
    rw [hd', norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr.1, inv_mul_le_iff₀ hr.1]
    calc _ = ‖(x j.succ - lorentzPoint default) - (x j.castSucc - lorentzPoint default)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hd j.succ, hd j.castSucc])
  obtain ⟨hmem, hg⟩ := hnear (r • d) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    nlinarith [hr.1])
  rw [e, hdx, straightVolume_stepTuple hmem, abs_mul, abs_mul, abs_mul, abs_two,
    abs_of_pos (pow_pos hr.1 3)]
  have hA' := hA d (mem_closedBall_zero_iff.2 hd8)
  rw [Real.norm_eq_abs] at hA'
  have hgg : |gramVolume (formGram (stepTuple (lorentzPoint default) (r • d)))| ≤ |g| + 1 := by
    have := abs_sub_abs_le_abs_sub
      (gramVolume (formGram (stepTuple (lorentzPoint default) (r • d)))) g
    linarith
  have := hr.1
  have := (abs_nonneg _).trans hA'
  calc 2 * r ^ 3 * |basePointDet d| *
        |gramVolume (formGram (stepTuple (lorentzPoint default) (r • d)))|
      ≤ 2 * r ^ 3 * A * (|g| + 1) := by gcongr
    _ = _ := by ring

/-- Some small simplices have a volume of at least a multiple of the cube of their size. -/
theorem exists_le_straightVolume : ∃ (a : ℝ) (r₀ : ℝ), 0 < a ∧ 0 < r₀ ∧ ∀ r ∈ Ioo 0 r₀,
    ∃ x : Fin 4 → Canon.UpperHalfSpace3, (∀ i j, dist (x i) (x j) ≤ r) ∧
      a * r ^ 3 ≤ straightVolume fun i => lorentzPoint (x i) := by
  set g := gramVolume (formGram fun _ : Fin 4 => lorentzPoint default)
  have hg0 : 0 < g := gramVolume_basePoint_pos
  obtain ⟨δ, hδ, hnear⟩ := exists_gramVolume_near (half_pos hg0)
  refine ⟨g / 4, min 1 δ, by positivity, lt_min one_pos hδ, fun r hr => ?_⟩
  have hr1 := hr.2.trans_le (min_le_left _ _)
  have hr2 := hr.2.trans_le (min_le_right _ _)
  obtain ⟨c, rfl⟩ : ∃ c, r = 2 * c := ⟨r / 2, by ring⟩
  have hc : 0 < c := by linarith [hr.1]
  set d : Fin 3 → Fin 4 → ℝ := ![![c, 0, 0, 1], ![0, 0, 1, -1], ![2, 0, -1, 0]] with hd
  have hdet : basePointDet d = 2 + c := by
    rw [basePointDet, show (Fin.cons (lorentzPoint default) d : Fin 4 → Fin 4 → ℝ) =
        ![lorentzPoint default, d 0, d 1, d 2] by
      funext k; fin_cases k <;> rfl]
    simp [hd, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      lorentzPoint_eq, default_eq, axisPoint]
  have hd2 : ‖d‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j =>
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
    refine abs_le.2 ⟨?_, ?_⟩ <;> fin_cases j <;> fin_cases k <;> simp [hd] <;> linarith
  obtain ⟨hmem, hg⟩ := hnear (c • d) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    nlinarith)
  set x : Fin 4 → Canon.UpperHalfSpace3 := ![default, ⟨c * Complex.I, 1, one_pos⟩,
    ⟨c, 1, one_pos⟩, ⟨0, 1 + c, by linarith⟩] with hx
  have hh : ∀ i, 1 ≤ (x i).height := fun i => by
    fin_cases i <;> simp [hx, default_eq, axisPoint, hc.le]
  refine ⟨x, fun i j => ?_, ?_⟩
  · have h1 : 1 ≤ √((x i).height * (x j).height) :=
      Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (hh i) (hh j))
    have h2 : dist (x i).toEuclidean (x j).toEuclidean ≤ 2 * c := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq_dist_toEuclidean]
      fin_cases i <;> fin_cases j <;> simp [hx, default_eq, axisPoint] <;> nlinarith
    have h3 := Real.self_le_sinh_iff.2
      (div_nonneg (dist_nonneg (x := x i) (y := x j)) zero_le_two)
    rw [sinh_half_dist, le_div_iff₀ (by positivity)] at h3
    nlinarith [dist_nonneg (x := x i) (y := x j)]
  · have e : (fun i => lorentzPoint (x i)) = fun i =>
        (x i).height⁻¹ • stepTuple (lorentzPoint default) (c • d) i := by
      funext i
      rw [lorentzPoint_eq]
      congr 1
      funext k
      fin_cases i <;> fin_cases k <;>
        simp [hx, hd, stepTuple, lorentzPoint_eq, default_eq, axisPoint, Complex.normSq_apply] <;>
        ring
    rw [e, straightVolume_smul fun i => inv_pos.2 (x i).height_pos, straightVolume_stepTuple hmem,
      hdet]
    calc g / 4 * (2 * c) ^ 3 = 2 * c ^ 3 * 2 * (g / 2) := by ring
      _ ≤ _ := by
        gcongr
        · linarith
        · linarith [(abs_lt.1 hg).1]

/-- **Some small simplices have a volume comparable to all of their size.** -/
theorem exists_small_simplex : ∃ (C : ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
    ∃ x : Fin 4 → Canon.UpperHalfSpace3, (∀ i j, dist (x i) (x j) ≤ ε) ∧
      0 < straightVolume (fun i => lorentzPoint (x i)) ∧
      ∀ v : Fin 4 → Canon.UpperHalfSpace3, (∀ i j, dist (v i) (v j) ≤ 30 * ε) →
        |straightVolume fun i => lorentzPoint (v i)| ≤
          C * straightVolume fun i => lorentzPoint (x i) := by
  obtain ⟨A, r₁, hr₁, hA⟩ := exists_abs_straightVolume_le
  obtain ⟨a, r₂, ha, hr₂, hx⟩ := exists_le_straightVolume
  refine ⟨27000 * |A| / a, min (r₁ / 30) r₂, lt_min (by positivity) hr₂, fun ε hε => ?_⟩
  obtain ⟨x, hxd, hxv⟩ := hx ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have h3 : 0 < ε ^ 3 := pow_pos hε.1 3
  refine ⟨x, hxd, (mul_pos ha h3).trans_le hxv, fun v hv => ?_⟩
  have h30 := (lt_div_iff₀ (by norm_num)).1 (hε.2.trans_le (min_le_left _ _))
  calc _ ≤ A * (30 * ε) ^ 3 := hA (30 * ε) ⟨by linarith [hε.1], by linarith⟩ v hv
    _ ≤ |A| * (30 * ε) ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self A) (by have := hε.1; positivity)
    _ = 27000 * |A| / a * (a * ε ^ 3) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxv (by positivity)

end RefinedNotions

end

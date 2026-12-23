import Canon.Lemmas.Tangle.Closure.Curves

/-!
# Pulling a finger out of every component of a link

Every link is isotopic to a link of which, beyond a plane `x = b`, only `n` nested arcs of
parabolas in the plane `y = 0` remain, one of each component.  The arcs are pulled out along
the lines of the general position, parallel to the `x`-axis, and are then made planar by moving
their heights and their depths.

## Main results

* `TangleB.exists_coords_finger`: the link with the `n` fingers.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace TangleB

variable {n : ℕ}

/-- A smooth periodic cut-off, `1` where `cos t > 0` and `|k sin t| ≤ r` and `0` where not
`cos t > 0` and `|k sin t| < 2 r`. -/
noncomputable def windowCut (k r t : ℝ) : ℝ :=
  Real.smoothTransition (2 * Real.cos t) *
    Real.smoothTransition ((4 * r ^ 2 - (k * Real.sin t) ^ 2) / (3 * r ^ 2))

/-- The cut-off is smooth. -/
theorem contDiff_windowCut (k r : ℝ) : ContDiff ℝ ∞ (windowCut k r) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul Real.contDiff_cos)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_const.mul Real.contDiff_sin).pow 2)).div_const _))

/-- The cut-off has the period of the circle. -/
theorem windowCut_periodic (k r : ℝ) : Function.Periodic (windowCut k r) (2 * Real.pi) := by
  intro t
  simp only [windowCut, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The cut-off takes values between `0` and `1`. -/
theorem windowCut_mem_Icc (k r t : ℝ) : windowCut k r t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- Where the cut-off is not zero the parameter lies in the window of twice the width. -/
theorem inWindow_of_windowCut_ne_zero {k r t : ℝ} (hr : 0 < r) (h : windowCut k r t ≠ 0) :
    InCurveWindow k (2 * r) t := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  refine ⟨?_, ?_⟩
  · by_contra hc
    exact h1 (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hc]))
  · by_contra hc
    have h4 : (2 * r) ^ 2 ≤ (k * Real.sin t) ^ 2 := by
      rw [← sq_abs (k * Real.sin t)]
      exact pow_le_pow_left₀ (by linarith) (not_lt.1 hc) 2
    exact h2 (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

/-- The cut-off is `1` on the window of its width. -/
theorem windowCut_eq_one {k r t : ℝ} (hr : 0 < r) (hk : 4 * r ≤ k) (hc : 0 < Real.cos t)
    (h : |k * Real.sin t| ≤ r) : windowCut k r t = 1 := by
  have hsq : (k * Real.sin t) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs (k * Real.sin t)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hs : Real.sin t ^ 2 ≤ 1 / 16 := by
    have h1 : (4 * r) ^ 2 * Real.sin t ^ 2 ≤ k ^ 2 * Real.sin t ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hk 2) (sq_nonneg _)
    nlinarith [sq_pos_of_pos hr]
  rw [windowCut, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · nlinarith [Real.sin_sq_add_cos_sq t]

/-- Where the cut-off vanishes so does its derivative. -/
theorem deriv_windowCut_eq_zero {k r t : ℝ} (h : windowCut k r t = 0) :
    deriv (windowCut k r) t = 0 :=
  IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun s => h.trans_le (windowCut_mem_Icc k r s).1)

/-- A parameter of a narrower window lies in every wider one. -/
theorem InCurveWindow.mono {k r r' t : ℝ} (h : InCurveWindow k r t) (hr : r ≤ r') : InCurveWindow k r' t :=
  ⟨h.1, h.2.trans_le hr⟩

/-- In a window of width `r` the square of `k sin t` is less than `r ^ 2`. -/
theorem InCurveWindow.sq_lt {k r t : ℝ} (h : InCurveWindow k r t) : (k * Real.sin t) ^ 2 < r ^ 2 := by
  rw [← sq_abs (k * Real.sin t)]
  exact pow_lt_pow_left₀ h.2 (abs_nonneg _) two_ne_zero

/-- The windows are open. -/
theorem eventually_inWindow {k r t : ℝ} (h : InCurveWindow k r t) : ∀ᶠ s in 𝓝 t, InCurveWindow k r s :=
  ((continuous_const.continuousAt.eventually_lt Real.continuous_cos.continuousAt h.1).and
    ((continuous_const.mul Real.continuous_sin).abs.continuousAt.eventually_lt
      continuous_const.continuousAt h.2)).mono fun _ hs => ⟨hs.1, hs.2⟩

/-- The derivative of a function moved towards another one by a cut-off. -/
theorem deriv_add_mul_cut {f g χ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hχ : ContDiff ℝ ∞ χ) (u t : ℝ) :
    deriv (fun s => f s + u * (χ s * (g s - f s))) t =
      deriv f t + u * (deriv χ t * (g t - f t) + χ t * (deriv g t - deriv f t)) := by
  have df := (hf.differentiable (by simp) t).hasDerivAt
  exact (df.fun_add ((((hχ.differentiable (by simp) t).hasDerivAt).fun_mul
    (((hg.differentiable (by simp) t).hasDerivAt).fun_sub df)).const_mul u)).deriv

/-- **Fingers.**  Every link is isotopic to a link with coordinates `X`, `Y`, `Z` of which the
half-space `x > b` contains only arcs with parameters in the window `|k sin t| < 1`, and on this
window the component `i` is the arc `x = b + 1 + i - (n + 1) u²`, `y = 0`, `z = u` of a parabola,
where `u = k sin t`. -/
theorem exists_coords_finger (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (k b : ℝ) (X Y Z : Fin n → ℝ → ℝ), 64 ≤ k ∧ IsCoordLink X Y Z ∧ HasCoords L X Y Z ∧
      (∀ i t, b < X i t → InCurveWindow k 1 t) ∧
      ∀ i t, InCurveWindow k 1 t →
        X i t = b + 1 + i - (n + 1) * (k * Real.sin t) ^ 2 ∧ Y i t = 0 ∧
          Z i t = k * Real.sin t := by
  obtain ⟨k, X, Y, Z, hk, hS, hL, hdY, hY, hYZ⟩ := exists_coords_general_position L
  -- a bound for the coordinate `x`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i t, X i t ≤ R := by
    have h : ∀ i, ∃ R : ℝ, ∀ t, X i t ≤ R := fun i => by
      obtain ⟨R, hR⟩ := ((hS.perX i).compact_of_continuous Real.two_pi_pos.ne'
        (hS.contX i).continuous).bddAbove
      exact ⟨R, fun t => hR (mem_range_self t)⟩
    choose R hR using h
    obtain ⟨R', hR'⟩ := Finite.bddAbove_range R
    exact ⟨R', fun i t => (hR i t).trans (hR' (mem_range_self i))⟩
  set A : ℝ := R + 65 * (n + 1) with hA
  set P : Fin n → ℝ → ℝ := fun i t => A + i - (n + 1) * (k * Real.sin t) ^ 2 with hP
  set u : ℝ → ℝ := fun t => k * Real.sin t with hu
  have hin : ∀ i : Fin n, ((i : ℕ) : ℝ) + 1 ≤ n := fun i => by exact_mod_cast i.isLt
  have hi0 : ∀ i : Fin n, (0 : ℝ) ≤ ((i : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hPsm : ∀ i, ContDiff ℝ ∞ (P i) := fun i =>
    contDiff_const.sub (contDiff_const.mul ((contDiff_const.mul Real.contDiff_sin).pow 2))
  have husm : ContDiff ℝ ∞ u := contDiff_const.mul Real.contDiff_sin
  have hPper : ∀ i, Function.Periodic (P i) (2 * Real.pi) := fun i t => by
    simp only [hP, Real.sin_add_two_pi]
  have huper : Function.Periodic u (2 * Real.pi) := fun t => by simp only [hu, Real.sin_add_two_pi]
  have hsame : ∀ {s t : ℝ}, 0 < Real.cos s → 0 < Real.cos t → u s = u t →
      ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun hs ht h =>
    exists_sub_eq_of_sin_eq hs ht (mul_left_cancel₀ (by linarith : k ≠ 0) h)
  -- first the coordinate `x`
  set χ := windowCut k 16 with hχ
  set X' : Fin n → ℝ → ℝ := fun i t => X i t + χ t * (P i t - X i t) with hX'
  have hχwin : ∀ t, χ t ≠ 0 → InCurveWindow k 32 t := fun t h =>
    (inWindow_of_windowCut_ne_zero (by norm_num) h).mono (by norm_num)
  have hS1 : ∀ v ∈ Icc (0 : ℝ) 1,
      IsCoordLink (fun i t => X i t + v * (χ t * (P i t - X i t))) Y Z := by
    intro v _
    refine ⟨fun i => (hS.contX i).add (contDiff_const.mul ((contDiff_windowCut k 16).mul
      ((hPsm i).sub (hS.contX i)))), hS.contY, hS.contZ,
      fun i t => by simp only [hS.perX i t, hPper i t, hχ, windowCut_periodic k 16 t],
      hS.perY, hS.perZ, fun i t h0 h1 => ?_, fun i j s t h0 h1 h2 => ?_⟩
    · by_cases hc : χ t = 0
      · rw [deriv_add_mul_cut (hS.contX i) (hPsm i) (contDiff_windowCut k 16),
          deriv_windowCut_eq_zero hc, show windowCut k 16 t = 0 from hc] at h0
        exact hS.immersed i t (by linarith) h1
      · exact absurd h1 (hdY i t (hχwin t hc))
    · by_cases hs : χ s = 0
      · by_cases ht : χ t = 0
        · simp only [hs, ht, zero_mul, mul_zero, add_zero] at h0
          exact hS.inj i j s t h0 h1 h2
        · obtain ⟨hji, m, hm⟩ := hYZ j i t s (hχwin t ht) h1.symm h2.symm
          exact ⟨hji.symm, -m, by push_cast; linarith⟩
      · exact hYZ i j s t (hχwin s hs) h1 h2
  have e1 : (fun i t => X i t + (1 : ℝ) * (χ t * (P i t - X i t))) = X' := by
    funext i t; simp only [hX', one_mul]
  have hSX : IsCoordLink X' Y Z := e1 ▸ hS1 1 (right_mem_Icc.2 zero_le_one)
  have hLX : HasCoords L X' Y Z := by
    have h := exists_isotopicB_of_coordFamily (L := L)
      (fun v i t => X i t + v * (χ t * (P i t - X i t))) (fun _ => Y) (fun _ => Z)
      (fun i => ((hS.contX i).comp contDiff_snd).add (contDiff_fst.mul
        (((contDiff_windowCut k 16).comp contDiff_snd).mul
          (((hPsm i).comp contDiff_snd).sub ((hS.contX i).comp contDiff_snd)))))
      (fun i => (hS.contY i).comp contDiff_snd) (fun i => (hS.contZ i).comp contDiff_snd)
      hS1 (by simpa using hL)
    rwa [e1] at h
  have hXeq : ∀ i t, InCurveWindow k 16 t → X' i t = P i t := fun i t h => by
    simp only [hX', hχ, windowCut_eq_one (by norm_num) (by linarith) h.1 h.2.le]
    ring
  have hfar : ∀ i t, R < X' i t → InCurveWindow k 16 t := by
    intro i t h
    by_cases hc : χ t = 0
    · simp only [hX', hc, zero_mul, add_zero] at h
      linarith [hR i t]
    · by_contra hw
      obtain ⟨hc0, hc1⟩ := windowCut_mem_Icc k 16 t
      have h16 : (256 : ℝ) ≤ (k * Real.sin t) ^ 2 := by
        have h' : (16 : ℝ) ≤ |k * Real.sin t| := not_lt.1 fun h' => hw ⟨(hχwin t hc).1, h'⟩
        rw [← sq_abs (k * Real.sin t)]
        nlinarith
      have hPR : P i t ≤ R := by
        simp only [hP, hA]
        nlinarith [hin i, mul_le_mul_of_nonneg_left h16 (by linarith : (0 : ℝ) ≤ n + 1)]
      have : X' i t ≤ R := by
        simp only [hX']
        nlinarith [hR i t]
      linarith
  have hPlow : ∀ i t {r : ℝ}, InCurveWindow k r t → A - (n + 1) * r ^ 2 < P i t := fun i t r h => by
    simp only [hP]
    nlinarith [h.sq_lt, hi0 i]
  -- then the coordinate `z`
  set ψ := windowCut k 4 with hψ
  set Z' : Fin n → ℝ → ℝ := fun i t => Z i t + ψ t * (u t - Z i t) with hZ'
  have hψwin : ∀ t, ψ t ≠ 0 → InCurveWindow k 8 t := fun t h =>
    (inWindow_of_windowCut_ne_zero (by norm_num) h).mono (by norm_num)
  have hψR : ∀ i t, ψ t ≠ 0 → R < X' i t := fun i t h => by
    rw [hXeq i t ((hψwin t h).mono (by norm_num))]
    have := hPlow i t (hψwin t h)
    simp only [hA] at this
    linarith
  have hS2 : ∀ v ∈ Icc (0 : ℝ) 1,
      IsCoordLink X' Y fun i t => Z i t + v * (ψ t * (u t - Z i t)) := by
    intro v _
    refine ⟨hSX.contX, hS.contY, fun i => (hS.contZ i).add (contDiff_const.mul
      ((contDiff_windowCut k 4).mul (husm.sub (hS.contZ i)))), hSX.perX, hS.perY,
      fun i t => by simp only [hS.perZ i t, huper t, hψ, windowCut_periodic k 4 t],
      fun i t h0 h1 h2 => ?_, fun i j s t h0 h1 h2 => ?_⟩
    · by_cases hc : ψ t = 0
      · rw [deriv_add_mul_cut (hS.contZ i) husm (contDiff_windowCut k 4),
          deriv_windowCut_eq_zero hc, show windowCut k 4 t = 0 from hc] at h2
        exact hSX.immersed i t h0 h1 (by linarith)
      · exact hdY i t ((hψwin t hc).mono (by norm_num)) h1
    · by_cases hmoved : ψ s = 0 ∧ ψ t = 0
      · simp only [hmoved.1, hmoved.2, zero_mul, mul_zero, add_zero] at h2
        exact hSX.inj i j s t h0 h1 h2
      · have hR' : R < X' i s := by
          rcases not_and_or.1 hmoved with h | h
          · exact hψR i s h
          · rw [h0]; exact hψR j t h
        exact hY i j s t ((hfar i s hR').mono (by norm_num))
          ((hfar j t (h0 ▸ hR')).mono (by norm_num)) h1
  have e2 : (fun i t => Z i t + (1 : ℝ) * (ψ t * (u t - Z i t))) = Z' := by
    funext i t; simp only [hZ', one_mul]
  have hSZ : IsCoordLink X' Y Z' := e2 ▸ hS2 1 (right_mem_Icc.2 zero_le_one)
  have hLZ : HasCoords L X' Y Z' := by
    have h := exists_isotopicB_of_coordFamily (L := L) (fun _ => X') (fun _ => Y)
      (fun v i t => Z i t + v * (ψ t * (u t - Z i t)))
      (fun i => (hSX.contX i).comp contDiff_snd) (fun i => (hS.contY i).comp contDiff_snd)
      (fun i => ((hS.contZ i).comp contDiff_snd).add (contDiff_fst.mul
        (((contDiff_windowCut k 4).comp contDiff_snd).mul
          ((husm.comp contDiff_snd).sub ((hS.contZ i).comp contDiff_snd)))))
      hS2 (by simpa using hLX)
    rwa [e2] at h
  have hZeq : ∀ i t, InCurveWindow k 4 t → Z' i t = u t := fun i t h => by
    simp only [hZ', hψ, windowCut_eq_one (by norm_num) (by linarith) h.1 h.2.le]
    ring
  -- last the coordinate `y`
  set φ := windowCut k 1 with hφ
  set Y' : Fin n → ℝ → ℝ := fun i t => Y i t + φ t * (0 - Y i t) with hY'
  have hφwin : ∀ t, φ t ≠ 0 → InCurveWindow k 2 t := fun t h =>
    (inWindow_of_windowCut_ne_zero (by norm_num) h).mono (by norm_num)
  have hmid : ∀ i t, A - 4 * (n + 1) < X' i t →
      InCurveWindow k 4 t ∧ X' i t = P i t ∧ Z' i t = u t := by
    intro i t h
    have h16 := hfar i t (by simp only [hA] at h; linarith)
    have hXP := hXeq i t h16
    have hw : InCurveWindow k 4 t := by
      refine ⟨h16.1, abs_lt_of_sq_lt_sq ?_ (by norm_num)⟩
      rw [hXP] at h
      simp only [hP] at h
      nlinarith [hin i]
    exact ⟨hw, hXP, hZeq i t hw⟩
  have hφR : ∀ i t, φ t ≠ 0 → A - 4 * (n + 1) < X' i t := fun i t h => by
    rw [hXeq i t ((hφwin t h).mono (by norm_num))]
    have := hPlow i t (hφwin t h)
    linarith
  have hS3 : ∀ v ∈ Icc (0 : ℝ) 1,
      IsCoordLink X' (fun i t => Y i t + v * (φ t * (0 - Y i t))) Z' := by
    intro v _
    refine ⟨hSZ.contX, fun i => (hS.contY i).add (contDiff_const.mul
      ((contDiff_windowCut k 1).mul (contDiff_const.sub (hS.contY i)))), hSZ.contZ, hSX.perX,
      fun i t => by simp only [hS.perY i t, hφ, windowCut_periodic k 1 t], hSZ.perZ,
      fun i t h0 h1 h2 => ?_, fun i j s t h0 h1 h2 => ?_⟩
    · by_cases hc : φ t = 0
      · rw [deriv_add_mul_cut (hS.contY i) (g := fun _ => (0 : ℝ)) contDiff_const
          (contDiff_windowCut k 1), deriv_windowCut_eq_zero hc,
          show windowCut k 1 t = 0 from hc] at h1
        exact hSZ.immersed i t h0 (by linarith) h2
      · have hev : Z' i =ᶠ[𝓝 t] u :=
          (eventually_inWindow ((hφwin t hc).mono (by norm_num : (2 : ℝ) ≤ 4))).mono
            fun s hs => hZeq i s hs
        rw [hev.deriv_eq, hu, ((Real.hasDerivAt_sin t).const_mul k).deriv] at h2
        exact absurd h2 (mul_ne_zero (by linarith) (hφwin t hc).1.ne')
    · by_cases hmoved : φ s = 0 ∧ φ t = 0
      · simp only [hmoved.1, hmoved.2, zero_mul, mul_zero, add_zero] at h1
        exact hSZ.inj i j s t h0 h1 h2
      · have hA' : A - 4 * (n + 1) < X' i s := by
          rcases not_and_or.1 hmoved with h | h
          · exact hφR i s h
          · rw [h0]; exact hφR j t h
        obtain ⟨hws, hXs, hZs⟩ := hmid i s hA'
        obtain ⟨hwt, hXt, hZt⟩ := hmid j t (h0 ▸ hA')
        have huu : u s = u t := hZs.symm.trans (h2.trans hZt)
        refine ⟨?_, hsame hws.1 hwt.1 huu⟩
        rw [hXs, hXt] at h0
        simp only [hu] at huu
        simp only [hP, huu] at h0
        have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective h')
  have e3 : (fun i t => Y i t + (1 : ℝ) * (φ t * (0 - Y i t))) = Y' := by
    funext i t; simp only [hY', one_mul]
  have hSY : IsCoordLink X' Y' Z' := e3 ▸ hS3 1 (right_mem_Icc.2 zero_le_one)
  have hLY : HasCoords L X' Y' Z' := by
    have h := exists_isotopicB_of_coordFamily (L := L) (fun _ => X')
      (fun v i t => Y i t + v * (φ t * (0 - Y i t))) (fun _ => Z')
      (fun i => (hSX.contX i).comp contDiff_snd)
      (fun i => ((hS.contY i).comp contDiff_snd).add (contDiff_fst.mul
        (((contDiff_windowCut k 1).comp contDiff_snd).mul
          (contDiff_const.sub ((hS.contY i).comp contDiff_snd)))))
      (fun i => (hSZ.contZ i).comp contDiff_snd) hS3 (by simpa using hLZ)
    rwa [e3] at h
  refine ⟨k, A - 1, X', Y', Z', hk, hSY, hLY, fun i t h => ?_, fun i t h => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨hw, hXP, -⟩ := hmid i t (by linarith)
    refine ⟨hw.1, abs_lt_of_sq_lt_sq ?_ zero_le_one⟩
    rw [hXP] at h
    simp only [hP] at h
    nlinarith [hin i]
  · rw [hXeq i t (h.mono (by norm_num))]
    simp only [hP]
    ring
  · simp only [hY', hφ, windowCut_eq_one (r := 1) (by norm_num) (by linarith) h.1 h.2.le]
    ring
  · exact hZeq i t (h.mono (by norm_num))

end TangleB

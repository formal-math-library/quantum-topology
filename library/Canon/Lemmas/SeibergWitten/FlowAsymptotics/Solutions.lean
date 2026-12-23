/-
Solutions with a large perturbation are near vacua.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.VacuumDensity
import Canon.Lemmas.SeibergWitten.LargeField.MeanEnergy
import Canon.Lemmas.SeibergWitten.LargeField.Slice

/-!
# Solutions are near vacua

Let `φ = α + β` be the spinor of a solution on a closed three-manifold with the perturbation
`r v - b` for large `r`.  For a suitable constant `c` the function `1 - |α|² + c / r` bounds the
distance of the solution from the vacua.  Its integral is bounded by the integral of the curvature
along `v`.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_isVacuumDensity`: the density of a solution.
* `SeibergWitten.FlowAsymptotics.exists_isVacuumDensity_family`: the same constant for all
  structures of a smooth family with parameters in a compact set.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Single

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {r B : ℝ}
  {x : MonopoleFloer.Field Y} {y : Y}

/-- The twisted derivative is the covariant derivative up to terms of order zero. -/
theorem norm_twistedDeriv_le (k : Fin 3) (hB : ‖spinCoeff he k y‖ ≤ B)
    (hB' : ‖baseConnection he u k y‖ ≤ B) :
    ‖twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k x.2 y‖ ≤
      gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y + 2 * B * ‖x.2 y‖ := by
  have h1 : twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k x.2 y =
      covariantPath he u (fun _ => x.1) (some k) (fun _ => x.2) 0 y -
        ((1 / 2 : ℝ) • spinCoeff he k y * x.2 y + x.2 y * baseConnection he u k y) := by
    simp only [twistedDeriv, covariantPath, leftForm, rightForm, pathDeriv, mul_sub, mul_smul_comm]
    abel
  rw [h1]
  refine (norm_sub_le _ _).trans (add_le_add (norm_covariantPath_le _ _ _) ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_smul, Real.norm_of_nonneg one_half_pos.le]
  have h2 := mul_le_mul_of_nonneg_right hB (norm_nonneg (x.2 y))
  have h3 := mul_le_mul_of_nonneg_right hB' (norm_nonneg (x.2 y))
  have h4 := mul_nonneg (norm_nonneg (spinCoeff he k y)) (norm_nonneg (x.2 y))
  linarith

/-- The exterior derivative of the form of a solution, by the parts `α` and `β` of its spinor. -/
theorem abs_frameCurl_le (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hx : IsPath he u v b r fun _ => x)
    (hr : 0 ≤ r) (k : Fin 3) :
    |frameCurl he (fun k y => x.1 y k) k y| ≤
      r * (2 * (‖alphaPath he u v (fun _ => x) 0 y‖ * ‖betaPath he u v (fun _ => x) 0 y‖) +
        |‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 - 1| + ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) +
      |b y k| + |areaComponent e (direction he u) (k + 1) (k + 2) y| := by
  have h1 : frameCurl he (fun k y => x.1 y k) k y =
      starCurvature he u x.1 y k + areaComponent e (direction he u) (k + 1) (k + 2) y := by
    simp only [frameCurl, starCurvature, SeibergWitten.curvature, areaComponent]
    ring
  have h2 := abs_spinorVector_sub_le (hv1 y) (hn y) (x.2 y) k
  have h3 := abs_apply_le_one (hv1 y) k
  rw [h1, (isPath_const_iff.1 hx).2.1 y k]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)
  rw [abs_mul, abs_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ?_ hr
  change |_ - (‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 -
    ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) * v y k| ≤ 2 * (‖alphaPath he u v (fun _ => x) 0 y‖ *
      ‖betaPath he u v (fun _ => x) 0 y‖) at h2
  set m := ‖alphaPath he u v (fun _ => x) 0 y‖
  set s := ‖betaPath he u v (fun _ => x) 0 y‖
  have h4 : spinorVector (direction he u y) (x.2 y) k - v y k =
      (spinorVector (direction he u y) (x.2 y) k - (m ^ 2 - s ^ 2) * v y k) +
        ((m ^ 2 - 1) * v y k - s ^ 2 * v y k) := by ring
  rw [h4, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add h2 ((abs_sub _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h3
  · rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_of_le_one_right (sq_nonneg s) h3

/-- **The density of a solution**: the function `1 - |α|² + c / r` for a constant `c` that bounds
the coefficients of the structure. -/
theorem isVacuumDensity_of_le {c K : ℝ} (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hx : IsPath he u v b r fun _ => x) (hr : 1 ≤ r) (hc : 0 ≤ c)
    (hK : 3 + 3 * c + 32 * c ^ 2 ≤ K) {f : Y → ℝ}
    (hf : f = fun y => 1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + c / r)
    (h0 : ∀ y, ‖x.2 y‖ ^ 2 - 1 ≤ f y) (h2 : ∀ y, ‖x.2 y‖ ^ 2 ≤ 2)
    (hβ : ∀ y, r * ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ c * f y)
    (hα : ∀ y, gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y ^ 2 ≤
      c * (r * f y))
    (hβ' : ∀ y, gradientNorm he u (fun _ => x.1) (betaPath he u v fun _ => x) 0 y ≤ c)
    (hS : ∀ k y, ‖spinCoeff he k y‖ ≤ c) (hQ : ∀ k y, ‖baseConnection he u k y‖ ≤ c)
    (hA : ∀ i j y, |areaComponent e (direction he u) i j y| ≤ c) (hb : ∀ k y, |b y k| ≤ c) :
    IsVacuumDensity he u K r (x.1, √r • x.2) f := by
  have hr0 : 0 < r := by linarith
  have hcr : 0 ≤ c / r := by positivity
  have hs : IsSmoothFunctionFamily (alphaPath he u v fun _ => x) :=
    isSmoothFunctionFamily_alphaPath hdir hv hx.smooth
  have hs2 := isSmoothFunctionFamily_norm_sq hs
  have hN (y : Y) := norm_sq_spinor_eq (he := he) (u := u) (z := fun _ => x) hn hv1 0 y
  have hfy (y : Y) : f y = 1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + c / r := congrFun hf y
  have hf0 (y : Y) : 0 ≤ f y := by
    rcases le_total 1 (‖x.2 y‖ ^ 2) with h | h
    · linarith [h0 y]
    · linarith [hfy y, hN y, sq_nonneg ‖betaPath he u v (fun _ => x) 0 y‖]
  have hf1 (y : Y) : f y ≤ 1 + c := by
    have : c / r ≤ c := div_le_self hc hr
    linarith [hfy y, sq_nonneg ‖alphaPath he u v (fun _ => x) 0 y‖]
  have hm (y : Y) : ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ ‖x.2 y‖ ^ 2 := by
    linarith [hN y, sq_nonneg ‖betaPath he u v (fun _ => x) 0 y‖]
  have hc2 := sq_nonneg c
  have hK0 : 0 ≤ K := by linarith
  refine ⟨?_, hf0, fun y => (hf1 y).trans (by linarith), fun k y => ?_, fun k y => ?_, fun y => ?_,
    fun k y => ?_⟩
  · rw [hf]
    exact (contMDiff_const.sub (hs2.contMDiff 0)).add contMDiff_const
  · have h3 := congrFun (congrFun (pathDeriv_comp (e := e) (φ := fun p => 1 - p + c / r)
      (by fun_prop) hs2 (some k)) 0) y
    have h4 : deriv (fun p : ℝ => 1 - p + c / r) (‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) =
        -1 := by simp
    have h5 := abs_pathDeriv_norm_sq_le (a := fun _ => x.1) hdir hn hs (some k) 0 y
    rw [h4, neg_one_mul] at h3
    have h6 : frameDeriv e k f y = _ := (congrArg (fun f => frameDeriv e k f y) hf).trans h3
    rw [h6, abs_neg]
    refine h5.trans (abs_le_of_sq_le_sq' ?_ (by positivity) |>.2)
    have h7 : ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 *
        gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y ^ 2 ≤
          2 * (c * (r * (1 + c))) :=
      mul_le_mul ((hm y).trans (h2 y)) ((hα y).trans (by gcongr; exact hf1 y)) (sq_nonneg _)
        zero_le_two
    have h8 : (3 + 3 * c) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr0.le]
    nlinarith [mul_le_mul_of_nonneg_right h8 hr0.le, mul_nonneg hc hr0.le]
  · refine (abs_frameCurl_le hv1 hn hx hr0.le k).trans ?_
    have h3 := hβ y
    have h4 := hm y
    have h5 := hN y
    set m := ‖alphaPath he u v (fun _ => x) 0 y‖
    set s := ‖betaPath he u v (fun _ => x) 0 y‖
    have hm0 : 0 ≤ m := norm_nonneg _
    have hs0 : 0 ≤ s := norm_nonneg _
    have hrf : 0 ≤ r * f y := mul_nonneg hr0.le (hf0 y)
    have h6 : |m ^ 2 - 1| ≤ f y := abs_le.2 ⟨by linarith [hfy y], by linarith [h0 y]⟩
    have h7 : (r * s) ^ 2 ≤ c * (r * f y) := by
      calc _ = r * (r * s ^ 2) := by ring
        _ ≤ r * (c * f y) := by gcongr
        _ = _ := by ring
    have h8 : m * (r * s) ≤ 3 / 2 * (r * s) := by
      gcongr
      nlinarith [h2 y]
    have h9 : r * |m ^ 2 - 1| ≤ r * f y := by gcongr
    have h10 : f y ≤ r * f y := le_mul_of_one_le_left (hf0 y) hr
    have h11 : c * f y ≤ c * (r * f y) := by gcongr
    have h12 : 0 ≤ c ^ 2 * (r * f y) := by positivity
    nlinarith [hb k y, hA (k + 1) (k + 2) y, sq_nonneg (r * s - 1),
      mul_le_mul_of_nonneg_right hK (add_nonneg hrf zero_le_one)]
  · have h3 : r - ‖√r • x.2 y‖ ^ 2 = r * (1 - ‖x.2 y‖ ^ 2) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr0.le]
      ring
    refine (congrArg abs h3).trans_le ?_
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left
      (abs_le.2 ⟨by linarith [h0 y], by linarith [hfy y, hm y]⟩) hr0.le
  · have hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) x.2 y :=
      (isPath_const_iff.1 hx).1.2.mdifferentiableAt (by simp)
    have h3 : twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k
        (√r • x.2) y = √r • twistedDeriv e (fun y => imQ (direction he u y))
          (fun k y => x.1 y k / 2) k x.2 y := by
      have h4 : frameDeriv e k (√r • x.2) y = √r • frameDeriv e k x.2 y :=
        frameDeriv_clm_apply e k (√r • ContinuousLinearMap.id ℝ ℍ[ℝ]) hφ
      rw [twistedDeriv, h4, twistedDeriv, smul_sub, Pi.smul_apply, smul_mul_assoc, smul_comm]
    have h4 := norm_twistedDeriv_le (x := x) (u := u) k (hS k y) (hQ k y)
    have h5 := gradientNorm_add_le (he := he) (u := u) (a := fun _ => x.1) hs
      (isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hx.smooth) 0 y
    simp only [alphaPath_add_betaPath] at h5
    have h6 : c * ‖x.2 y‖ ≤ c * (3 / 2) := by
      gcongr
      nlinarith [h2 y, norm_nonneg (x.2 y)]
    change ‖twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k
      (√r • x.2) y‖ ^ 2 ≤ _
    rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr0.le, mul_comm K,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    have h7 : ‖twistedDeriv e (fun y => imQ (direction he u y)) (fun k y => x.1 y k / 2) k x.2 y‖ ≤
        gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y + 4 * c := by
      linarith [hβ' y]
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 := hα y
    set A := gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y
    have h10 : 0 ≤ r * f y := mul_nonneg hr0.le (hf0 y)
    have h11 := mul_le_mul_of_nonneg_right hK (add_nonneg h10 zero_le_one)
    have h12 : 0 ≤ c ^ 2 * (r * f y) := by positivity
    nlinarith [sq_nonneg (A - 4 * c), mul_nonneg hc h10]

/-- The integral of the density of a solution. -/
theorem mul_integral_le [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {c : ℝ}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hx : IsPath he u v b r fun _ => x) (hr : 0 < r) (hb : ∀ k y, |b y k| ≤ c) :
    r * ∫ y, (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 + c / r) ∂frameVolume e ≤
      4 * c * (frameVolume e).real univ - ∫ y, v y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e := by
  have hs := isSmoothFunctionFamily_alphaPath hdir hv hx.smooth
  have h1 : Continuous fun y => ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 :=
    ((isSmoothFunctionFamily_norm_sq hs).contMDiff 0).continuous
  have ha : IsSmoothFunctionFamily fun _ : ℝ => x.1 := hx.smooth.1
  have h2 : Continuous fun y => v y ⬝ᵥ starCurvature he u x.1 y :=
    continuous_finsetSum _ fun k _ => (contMDiff_pi_space.1 hv k).continuous.mul
      ((isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).contMDiff 0).continuous
  have h3 : Integrable (fun _ : Y => 4 * c) (frameVolume e) :=
    integrable_frameVolume he continuous_const
  rw [← integral_const_mul]
  refine (integral_mono (integrable_frameVolume he (by fun_prop))
    (h3.sub (integrable_frameVolume he h2)) fun y => ?_).trans_eq ?_
  · have h4 : v y ⬝ᵥ starCurvature he u x.1 y =
        r * (‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 - ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 - 1) +
          v y ⬝ᵥ b y := by
      have h5 := sum_spinorVector_mul (direction he u y) (v y) (x.2 y)
      have h6 : starCurvature he u x.1 y =
          r • (spinorVector (direction he u y) (x.2 y) - v y) + b y :=
        funext fun k => (isPath_const_iff.1 hx).2.1 y k
      rw [h6, dotProduct_add, dotProduct_smul, dotProduct_sub, hv1, dotProduct_comm,
        smul_eq_mul]
      exact congrArg (fun p => r * (p - 1) + v y ⬝ᵥ b y) h5
    have h5 (k : Fin 3) : v y k * b y k ≤ c := by
      refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_apply_le_one (hv1 y) k)).trans (hb k y)
    have h6 : v y ⬝ᵥ b y ≤ 3 * c := by
      rw [dotProduct, Fin.sum_univ_three]
      linarith [h5 0, h5 1, h5 2]
    have h7 : r * (c / r) = c := mul_div_cancel₀ c hr.ne'
    simp only [Pi.sub_apply]
    rw [h4, mul_add, h7]
    linarith [mul_nonneg hr.le (sq_nonneg ‖betaPath he u v (fun _ => x) 0 y‖)]
  · rw [integral_sub' h3 (integrable_frameVolume he h2), integral_const, smul_eq_mul, mul_comm]

end Single

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Solutions are near vacua** off a set of small volume, with one constant for a smooth family of
structures. -/
theorem exists_isVacuumDensity_family {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Set W} {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
    {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
    (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
    (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1)
    (hb : IsSmoothFunctionFamily b) : ∃ K, ∀ w ∈ M, ∀ r ≥ K, ∀ x,
      IsPath (he w) (u w) (v w) (b w) r (fun _ => x) → ∃ f,
        IsVacuumDensity (he w) (u w) K r (x.1, √r • x.2) f ∧ r * ∫ y, f y ∂frameVolume (e w) ≤
          K - ∫ y, v w y ⬝ᵥ starCurvature (he w) (u w) x.1 y ∂frameVolume (e w) := by
  have hdir' (w : W) := hdir.contMDiff w
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_norm_sq_spinor_le_family hE hdir' hn hM hv hv1 hb
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_norm_sq_betaPath_le_family hE hdir' hn hM hv hv1 hb
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_gradientNorm_slice_le_family hE hdir' hn hM hv hv1 hb
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_of_isCompact hM (hE.spinCoeff he)
  have hN : IsSmoothFunctionFamily fun w y => imQ (direction (he w) (u w) y) :=
    hdir.clm_comp imQCLM
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_le_of_isCompact hM
    (f := fun k w => baseConnection (he w) (u w) k) fun k => (isSmoothFunctionFamily_bilin
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hE.frameDeriv hN k) hN).const_smul (-(1 / 2))
  obtain ⟨A, hA0, hA⟩ := exists_norm_le_of_isCompact hM
    (f := fun (p : Fin 3 × Fin 3) w => areaComponent (e w) (direction (he w) (u w)) p.1 p.2)
    fun p => contMDiff_dotProduct hdir
      (contMDiff_cross (hE.frameDeriv hdir p.1) (hE.frameDeriv hdir p.2))
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_isCompact hM (f := fun k w y => b w y k)
    (contMDiff_pi_space.1 hb)
  obtain ⟨V, hV0, hV⟩ : ∃ V, 0 ≤ V ∧ ∀ w ∈ M, (frameVolume (e w)).real univ ≤ V := by
    obtain ⟨e₀, he₀, h⟩ := hE
    obtain ⟨C, hC, h1⟩ := exists_bound_frameVolume_family he₀ he h hM
    exact ⟨_, by positivity, fun w hw => (h1 w hw).2⟩
  set c := 2 * κ₁ + κ₂ + κ₃ + S + Q + A + B
  have hc : 0 ≤ c := by positivity
  refine ⟨3 + 3 * c + 32 * c ^ 2 + 4 * c * V, fun w hw r hr x hx => ?_⟩
  have hr' : 3 + 3 * c ≤ r := by
    have : 0 ≤ 32 * c ^ 2 + 4 * c * V := by positivity
    linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨C, hC, -⟩ := exists_slice_le (hdir' w) hx
  have hN1 (y : Y) := h₁ w hw r hr0 _ C hx (fun _ y => hC y) 0 y
  have hN2 (y : Y) := norm_sq_spinor_eq (he := he w) (u := u w) (z := fun _ => x) (hn w) (hv1 w) 0 y
  set f : Y → ℝ := fun y => 1 - ‖alphaPath (he w) (u w) (v w) (fun _ => x) 0 y‖ ^ 2 + c / r with hf
  have hf1 (y : Y) : κ₁ / r ≤ f y := by
    have h1 : 2 * (κ₁ / r) ≤ c / r := by
      rw [← mul_div_assoc]
      gcongr
      linarith
    linarith [hN1 y, hN2 y, sq_nonneg ‖betaPath (he w) (u w) (v w) (fun _ => x) 0 y‖]
  have hf0 (y : Y) : 0 ≤ f y := (by positivity : 0 ≤ κ₁ / r).trans (hf1 y)
  have hκ {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ c) (y : Y) :
      κ * (1 - ‖alphaPath (he w) (u w) (v w) (fun _ => x) 0 y‖ ^ 2 + κ / r) ≤ c * f y := by
    have h1 : κ / r ≤ c / r := by gcongr
    exact (mul_le_mul_of_nonneg_left (by linarith) h0).trans (mul_le_mul_of_nonneg_right h (hf0 y))
  refine ⟨f, isVacuumDensity_of_le (hdir' w) (hn w) (hv.contMDiff w) (hv1 w) hx hr1 hc
    (by linarith [mul_nonneg hc hV0]) hf (fun y => by linarith [hN1 y, hf1 y]) (fun y => ?_)
    (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun k y => (hS k w hw y).trans (by linarith))
    (fun k y => (hQ k w hw y).trans (by linarith))
    (fun i j y => (hA (i, j) w hw y).trans (by linarith))
    (fun k y => (hB k w hw y).trans (by linarith)), ?_⟩
  · have h1 : κ₁ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    linarith [hN1 y]
  · exact (h₂ w hw r (by linarith) _ C hx (fun _ y => hC y) 0 y).trans (hκ hκ₂.le (by linarith) y)
  · refine (h₃ w hw r (by linarith) x hx 0 y).1.trans ?_
    rw [mul_right_comm, mul_left_comm c, mul_comm r]
    exact mul_le_mul_of_nonneg_right (hκ hκ₃.le (by linarith) y) hr0.le
  · exact (h₃ w hw r (by linarith) x hx 0 y).2.trans (by linarith)
  · have h1 := mul_integral_le (hdir' w) (hv.contMDiff w) (hv1 w) hx hr0
      (fun k y => (hB k w hw y).trans (by linarith : B ≤ c))
    have h2 := mul_le_mul_of_nonneg_left (hV w hw) (by positivity : 0 ≤ 4 * c)
    have h3 : 0 ≤ 3 + 3 * c + 32 * c ^ 2 := by positivity
    linarith

/-- **Solutions are near vacua** off a set of small volume. -/
theorem exists_isVacuumDensity {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : ∃ K, ∀ r ≥ K, ∀ x,
      IsPath he u v b r (fun _ => x) → ∃ f,
        IsVacuumDensity he u K r (x.1, √r • x.2) f ∧ r * ∫ y, f y ∂frameVolume e ≤
          K - ∫ y, v y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e := by
  obtain ⟨K, h⟩ := exists_isVacuumDensity_family (W := ℝ) (he := fun _ => he) (u := fun _ => u)
    (isFrameFamily_const he) (LargeField.isSmoothFunctionFamily_const hdir) (fun _ => hn)
    isCompact_singleton (LargeField.isSmoothFunctionFamily_const hv) (fun _ => hv1)
    (LargeField.isSmoothFunctionFamily_const hb)
  exact ⟨K, h 0 rfl⟩

end SeibergWitten.FlowAsymptotics

/-
The extended Hessian on multiples of a zero mode in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LinearisedDecay
import Canon.Lemmas.SeibergWitten.SpinorFlow.LoopField
import Canon.Lemmas.SeibergWitten.VortexLine.Along
import Canon.Lemmas.SeibergWitten.VortexLine.OperatorBound
import Canon.Lemmas.SeibergWitten.VortexLine.SmallFamily
import Canon.Lemmas.SeibergWitten.VortexLine.TubeHessian

/-!
# The extended Hessian on the zero modes of a vortex

Near a vortex along a closed orbit the extended Hessian sends a multiple of a zero mode of the
linearised vortex equation to its derivative along the orbit, up to terms of order one and a small
remainder.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.sliceOperator_loopField`: the formula.
* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_norm_sub_le`: the estimate.
-/

open Complex MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex StableMappingClass.Moduli
open EmbeddedContact.Ends (loops loopDeriv hasDerivAt_loop)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

section Plane

variable {q : ℂ → ℂ} {f : ℂ → ℝ} {x : ℂ → EuclideanSpace ℂ (Fin 2)} {z μ : ℂ} {ν κ : ℝ}

/-- The derivative along the linear vector field of a product with a real function. -/
theorem transport_smul (hf : DifferentiableAt ℝ f z) (hx : DifferentiableAt ℝ x z) :
    transport q ν μ (fun w => f w • x w) z =
      f z • transport q ν μ x z + fderiv ℝ f z (flow ν μ z) • x z := by
  have h1 : ∀ i, fderiv ℝ (fun w => f w • x w i) z (flow ν μ z) =
      f z • fderiv ℝ (fun w => x w i) z (flow ν μ z) + fderiv ℝ f z (flow ν μ z) • x z i :=
    fun i => by
      have hxi : DifferentiableAt ℝ (fun w => x w i) z := ((EuclideanSpace.proj i :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp z hx
      rw [fderiv_fun_smul hf hxi]
      rfl
  simp only [transport, along_eq, PiLp.smul_apply, h1]
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

theorem bracketFirst_smul_left (r : ℝ) (x y : EuclideanSpace ℂ (Fin 2)) :
    bracketFirst κ (r • x) y = r • bracketFirst κ x y := by
  ext i
  fin_cases i
  · simp [bracketFirst]
    ring
  · simp [bracketFirst]
    ring

theorem bracketFirst_smul_right (r : ℝ) (x y : EuclideanSpace ℂ (Fin 2)) :
    bracketFirst κ x (r • y) = r • bracketFirst κ x y := by
  ext i
  fin_cases i
  · simp [bracketFirst]
    ring
  · simp [bracketFirst]
    ring

theorem bracketFirst_add_right (x y y' : EuclideanSpace ℂ (Fin 2)) :
    bracketFirst κ x (y + y') = bracketFirst κ x y + bracketFirst κ x y' := by
  ext i
  fin_cases i
  · simp [bracketFirst]
    ring
  · simp [bracketFirst]
    ring

theorem norm_bracketFirst_le (hκ : 0 ≤ κ) (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖bracketFirst κ x y‖ ≤ 2 * √κ * (‖x‖ * ‖y‖) := by
  refine le_of_sq_le_sq ((norm_bracketFirst_sq_le hκ _ _).trans_eq ?_) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hκ]
  ring

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivative of the cut-off function vanishes near the orbit. -/
theorem LinearTube.exists_norm_fderiv_cutoff_le_mul (T : LinearTube e) :
    ∃ D, 0 ≤ D ∧ ∀ z, ‖fderiv ℝ T.cutoff z‖ ≤ D * ‖z‖ := by
  obtain ⟨M, hM1, hM⟩ := T.exists_norm_fderiv_cutoff_le
  have hr := T.radius_pos
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  refine ⟨M * (3 / T.radius), by positivity, fun z => ?_⟩
  rcases lt_or_ge ‖z‖ (T.radius / 3) with h | h
  · have h2 : T.cutoff =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      exact T.cutoff_eq_one (le_of_lt hw)
    rw [h2.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
    positivity
  · refine (hM z).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hM0 ?_
    rw [div_mul_eq_mul_div, one_le_div hr]
    linarith

theorem LinearTube.hasFDerivAt_cutoff (T : LinearTube e) {ρ : ℝ} (hρ : ρ ≠ 0) (w : ℂ) :
    HasFDerivAt (fun w : ℂ => ρ * T.cutoff (w / ρ)) (fderiv ℝ T.cutoff (w / ρ)) w := by
  have h4 : (fun w : ℂ => w / ρ) = ((ρ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) :=
    funext fun w => by simp [div_eq_inv_mul]
  have h5 := ((T.contDiff_cutoff.differentiable (by simp) (w / ρ)).hasFDerivAt.comp w
    (h4 ▸ ContinuousLinearMap.hasFDerivAt _)).const_mul ρ
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [hρ]

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {κ ρ : ℝ}
  {q α : ℂ → ℂ} {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {m : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The extended Hessian on a multiple of a zero mode. -/
theorem LinearTube.IsAdapted.sliceOperator_loopField (hT : T.IsAdapted he u v b) (hρ : 0 < ρ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {w : MonopoleFloer.Field Y}
    (hw : IsSmoothField w) (hxy : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → extendedSection (0, w) (T p) =
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
        (ρ * √(2 * κ)) • pairValue (x p.1 (ρ * p.2)) (y p.1 (ρ * p.2)))
    (hm : ContDiff ℝ ∞ m) (s : loops) {t : ℝ} {z : ℂ} (hz : ‖z‖ < ρ * T.radius) :
    sliceOperator hn isSmoothMap_zero hw (T.loopField ρ he hm s) (T (T.period * t, z / ρ)) =
      pairValue ((ρ * T.cutoff (z / ρ)) • (I • ((T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t) • m z +
          transport q (T.rotation (T.period * t)) (T.shear (T.period * t))
            ((s : ℝ → ℂ) t • m) z) +
          bracketFirst κ ((s : ℝ → ℂ) t • m z) (ρ • y (T.period * t) z)) +
        fderiv ℝ T.cutoff (z / ρ) (flow (T.rotation (T.period * t)) (T.shear (T.period * t)) z) •
          I • (s : ℝ → ℂ) t • m z)
      (ρ • (linearised κ q α (fun w => (ρ * T.cutoff (w / ρ)) • (s : ℝ → ℂ) t • m w) z +
        (√(2 * κ) : ℂ) • !₂[I * (conj (x (T.period * t) z 1) *
            ((ρ * T.cutoff (z / ρ)) • (s : ℝ → ℂ) t • m z) 1),
          -(I * (x (T.period * t) z 0 * ((ρ * T.cutoff (z / ρ)) • (s : ℝ → ℂ) t • m z) 1 +
            ((ρ * T.cutoff (z / ρ)) • (s : ℝ → ℂ) t • m z) 0 * x (T.period * t) z 1))])) := by
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hz' : ‖z / (ρ : ℂ)‖ < T.radius := by
    rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀' hρ]
  set x' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2) := fun t z =>
    (ρ * T.cutoff (z / ρ)) • (s : ℝ → ℂ) (t / T.period) • m z with hx'
  have h1 := hT.sliceOperator_eq (x' := x') (y' := fun _ _ => 0) hρ hn hw hxy
    (V := T.loopField ρ he hm s) (fun p hp => by
      rw [T.loopField_apply ρ hp]
      simp only [hx', mul_div_cancel_left₀ _ hρ']
      rfl) (p := (T.period * t, z / ρ)) hz'
  have hl : T.period * t / T.period = t := mul_div_cancel_left₀ _ T.period_pos.ne'
  have h2 : x' (T.period * t) = fun w => (ρ * T.cutoff (w / ρ)) • (s : ℝ → ℂ) t • m w := by
    simp only [hx', hl]
  have h3 := T.hasFDerivAt_cutoff hρ.ne'
  have h6 : deriv (fun τ => x' τ z) (T.period * t) =
      (ρ * T.cutoff (z / ρ)) • (T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t) • m z := by
    have h7 := (hasDerivAt_loop s (T.period * t / T.period)).scomp (T.period * t)
      ((hasDerivAt_id (T.period * t)).div_const T.period)
    rw [hl, one_div] at h7
    exact ((h7.smul_const (m z)).const_smul (ρ * T.cutoff (z / ρ))).deriv
  have h7 : DifferentiableAt ℝ (fun w => (s : ℝ → ℂ) t • m w) z :=
    (hm.differentiable (by simp) z).const_smul ((s : ℝ → ℂ) t)
  have h8 : adjointLinearised κ q α (fun _ => 0) z = 0 := by
    ext i
    fin_cases i <;> simp [adjointLinearised, del, wirtinger, wirtingerBar]
  have h9 : ∀ x : EuclideanSpace ℂ (Fin 2), bracketFirst κ x 0 = 0 := fun x => by
    ext i
    fin_cases i <;> simp [bracketFirst]
  rw [h1]
  simp only [mul_div_cancel₀ _ hρ']
  congr 1
  · rw [operatorFirst, h6, h2, transport_smul (h3 z).differentiableAt h7, (h3 z).fderiv, h8, h9,
      zero_add, zero_add, bracketFirst_smul_left, bracketFirst_smul_right]
    change _ = (ρ * T.cutoff (z / ρ)) • (I • (_ + transport q (T.rotation (T.period * t))
      (T.shear (T.period * t)) (fun w => (s : ℝ → ℂ) t • m w) z) + _) + _
    generalize transport q _ _ _ z = A
    generalize bracketFirst κ _ _ = B
    ext i
    simp
    ring
  · rw [operatorSecond, h2]
    have h10 : cotransport q (T.rotation (T.period * t)) (T.shear (T.period * t)) (fun _ => 0) z =
        0 := by
      ext i
      fin_cases i <;> simp [cotransport, along_eq]
    rw [h10, deriv_const, add_zero, smul_zero, sub_zero]
    simp

/-- The terms of the extended Hessian that vanish with the difference from a vortex. -/
private theorem norm_bilinear_le (x x' : EuclideanSpace ℂ (Fin 2)) :
    ‖(!₂[I * (conj (x 1) * x' 1), -(I * (x 0 * x' 1 + x' 0 * x 1))] : EuclideanSpace ℂ (Fin 2))‖ ≤
      2 * (‖x‖ * ‖x'‖) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : ‖x 0 * x' 1 + x' 0 * x 1‖ ^ 2 ≤ (‖x 0‖ * ‖x' 1‖ + ‖x' 0‖ * ‖x 1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])) 2
  rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq x,
    EuclideanSpace.norm_sq_eq x', Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_neg, norm_I,
    RCLike.norm_conj, one_mul]
  nlinarith [sq_nonneg (‖x 0‖ * ‖x' 0‖ - ‖x 1‖ * ‖x' 1‖), sq_nonneg (‖x 0‖ * ‖x' 0‖),
    sq_nonneg (‖x 0‖ * ‖x' 1‖), sq_nonneg (‖x 1‖ * ‖x' 0‖), sq_nonneg (‖x 1‖ * ‖x' 1‖)]

theorem norm_pairValue_le (x y : EuclideanSpace ℂ (Fin 2)) : ‖pairValue x y‖ ≤ ‖x‖ + ‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_pairValue_sq]
  nlinarith [norm_nonneg x, norm_nonneg y]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- A pair near the vortex in the letters of the tube. -/
private theorem exists_letters (T : LinearTube e) (hκ : 0 < κ) (hρ : 0 < ρ) {C : ℝ}
    {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {w : MonopoleFloer.Field Y}
    (hwv : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → ‖extendedSection (0, w) (T p) -
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
        √(2 * κ) • pairValue 0 (η p.1 (ρ * p.2))‖ * ρ ≤ C * (1 + ‖ρ * p.2‖ ^ 2)) :
    ∃ x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2), (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius →
      extendedSection (0, w) (T p) = vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
        (ρ * √(2 * κ)) • pairValue (x p.1 (ρ * p.2)) (y p.1 (ρ * p.2))) ∧
      ∀ t z, ‖z‖ < ρ * T.radius → ρ ^ 2 * √(2 * κ) * ‖x t z‖ ≤ C * (1 + ‖z‖ ^ 2) ∧
        ρ * √(2 * κ) * ‖ρ • y t z - η t z‖ ≤ C * (1 + ‖z‖ ^ 2) := by
  set k := √(2 * κ) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hρ' := ofReal_ne_zero.2 hρ.ne'
  set Δ : ℝ × ℂ → SpinorPair := fun p => extendedSection (0, w) (T (p.1, p.2 / ρ)) -
    vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) (p.2 / ρ) with hΔ
  refine ⟨fun t z => (ρ * k)⁻¹ • firstPart (Δ (t, z)), fun t z => (ρ * k)⁻¹ • secondPart (Δ (t, z)),
    fun p hp => ?_, fun t z hz => ?_⟩
  · have h4 := map_smul pairEquiv (ρ * k)⁻¹ (firstPart (Δ (p.1, ρ * p.2)),
      secondPart (Δ (p.1, ρ * p.2)))
    rw [Prod.smul_mk, pairEquiv_apply, pairEquiv_apply, pairValue_parts] at h4
    simp only [h4]
    rw [smul_inv_smul₀ (by positivity)]
    simp only [hΔ, mul_div_cancel_left₀ _ hρ']
    rw [add_sub_cancel]
  · have h1 := hwv (t, z / ρ) (by
      rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀' hρ])
    simp only [mul_div_cancel₀ _ hρ'] at h1
    set V := Δ (t, z) - k • pairValue 0 (η t z) with hV
    have h2 : pairEquiv.symm V = pairEquiv.symm (Δ (t, z)) - k • (0, η t z) := by
      rw [hV, map_sub, map_smul]
      exact congrArg _ (congrArg _ (pairEquiv.symm_apply_apply (0, η t z)))
    have h3 : firstPart V = firstPart (Δ (t, z)) := (congrArg Prod.fst h2).trans (by
      rw [Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero]
      rfl)
    have h4 : secondPart V = secondPart (Δ (t, z)) - k • η t z := congrArg Prod.snd h2
    have h5 := norm_parts_sq V
    have h6 : ‖firstPart V‖ ≤ ‖V‖ := le_of_sq_le_sq (by nlinarith [sq_nonneg ‖secondPart V‖])
      (norm_nonneg _)
    have h7 : ‖secondPart V‖ ≤ ‖V‖ := le_of_sq_le_sq (by nlinarith [sq_nonneg ‖firstPart V‖])
      (norm_nonneg _)
    have h8 : secondPart (Δ (t, z)) = secondPart V + k • η t z := by rw [h4, sub_add_cancel]
    constructor
    · refine le_trans (Eq.le ?_) ((mul_le_mul_of_nonneg_right h6 hρ.le).trans h1)
      rw [norm_smul, norm_inv, norm_mul, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hk0.le, h3]
      field_simp
    · refine le_trans (Eq.le ?_) ((mul_le_mul_of_nonneg_right h7 hρ.le).trans h1)
      have h9 : ρ • (ρ * k)⁻¹ • secondPart (Δ (t, z)) - η t z = k⁻¹ • secondPart V := by
        rw [h8, smul_smul, smul_add, smul_smul]
        rw [show ρ * (ρ * k)⁻¹ = k⁻¹ by field_simp, inv_mul_cancel₀ hk0.ne', one_smul,
          add_sub_cancel_right]
      rw [h9, norm_smul, norm_inv, Real.norm_of_nonneg hk0.le]
      field_simp

/-- **The extended Hessian on a multiple of a zero mode, up to small terms.** -/
theorem LinearTube.IsAdapted.exists_norm_sub_le (hT : T.IsAdapted he u v b) (hκ : 0 < κ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hm : ContDiff ℝ ∞ m)
    (hm0 : ∀ z, linearised κ q α m z = 0) {C : ℝ} (hC : 0 ≤ C) : ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ →
      ∀ (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → ‖extendedSection (0, w) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
          √(2 * κ) • pairValue 0 (η p.1 (ρ * p.2))‖ * ρ ≤ C * (1 + ‖ρ * p.2‖ ^ 2)) →
      ∀ (s : loops) (t : ℝ) (z : ℂ), ‖z‖ < ρ * T.radius →
        ‖sliceOperator hn isSmoothMap_zero hw (T.loopField ρ he hm s) (T (T.period * t, z / ρ)) -
          firstPair ((ρ * T.cutoff (z / ρ)) •
            (I • ((T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t) • m z +
              transport q (T.rotation (T.period * t)) (T.shear (T.period * t))
                ((s : ℝ → ℂ) t • m) z) +
              bracketFirst κ ((s : ℝ → ℂ) t • m z) (η (T.period * t) z)))‖ ≤
          K * ((1 + ‖z‖ ^ 2) * ‖m z‖) * ‖(s : ℝ → ℂ) t‖ := by
  obtain ⟨D, hD0, hD⟩ := T.exists_norm_fderiv_cutoff_le_mul
  obtain ⟨B, hB⟩ := T.exists_norm_le
  have hk0 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * √κ * (C / √(2 * κ)) + 2 * |B| * D + 3 * D + 2 * C, by positivity,
    fun ρ hρ η w hw hwv s t z hz => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨x, y, h1, h2⟩ := exists_letters T hκ hρ0 hwv
  rw [hT.sliceOperator_loopField hρ0 hn hw h1 hm s hz]
  obtain ⟨h3, h4⟩ := h2 (T.period * t) z hz
  clear h1 h2 hwv
  obtain ⟨hν, hμ⟩ := hB (T.period * t)
  generalize T.rotation (T.period * t) = ν at *
  generalize T.shear (T.period * t) = μ at *
  generalize x (T.period * t) z = x at *
  generalize y (T.period * t) z = y at *
  generalize η (T.period * t) z = η at *
  generalize transport q _ _ _ z = A at *
  generalize (loopDeriv s : ℝ → ℂ) t = s' at *
  set X := (s : ℝ → ℂ) t • m z with hX
  have hXn : ‖X‖ = ‖(s : ℝ → ℂ) t‖ * ‖m z‖ := norm_smul _ _
  have e1 : ∀ a b a' : EuclideanSpace ℂ (Fin 2), pairValue a b - firstPair a' =
      pairValue (a - a') b := fun a b a' => by
    have := map_sub pairEquiv (a, b) (a', 0)
    rw [Prod.mk_sub_mk, sub_zero] at this
    exact this.symm
  have e2 : bracketFirst κ X (ρ • y) = bracketFirst κ X (ρ • y - η) + bracketFirst κ X η := by
    rw [← bracketFirst_add_right, sub_add_cancel]
  have e3 : ∀ (r d : ℝ) (a b c : EuclideanSpace ℂ (Fin 2)), r • (a + (b + c)) + d • I • X -
      r • (a + c) = r • b + d • I • X := fun r d a b c => by module
  rw [e1, e2, e3]
  refine (norm_pairValue_le _ _).trans ?_
  have hχ := T.cutoff_mem_Icc (z / ρ)
  have hz2 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg ‖z‖]
  have hzρ : ‖z / (ρ : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ0.le]
    exact div_le_self (norm_nonneg z) hρ
  have n1 : ‖(ρ * T.cutoff (z / ρ)) • bracketFirst κ X (ρ • y - η)‖ ≤
      2 * √κ * (C / √(2 * κ)) * (1 + ‖z‖ ^ 2) * ‖X‖ := by
    have h5 := norm_bracketFirst_le hκ.le X (ρ • y - η)
    have h6 : ρ * ‖ρ • y - η‖ ≤ C / √(2 * κ) * (1 + ‖z‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
      linarith
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hχ.1]
    calc ρ * T.cutoff (z / ρ) * ‖bracketFirst κ X (ρ • y - η)‖
        ≤ ρ * 1 * (2 * √κ * (‖X‖ * ‖ρ • y - η‖)) := by gcongr; exact hχ.2
      _ = 2 * √κ * ‖X‖ * (ρ * ‖ρ • y - η‖) := by ring
      _ ≤ 2 * √κ * ‖X‖ * (C / √(2 * κ) * (1 + ‖z‖ ^ 2)) := by gcongr
      _ = _ := by ring
  have n2 : ‖fderiv ℝ T.cutoff (z / ρ) (flow ν μ z) • I • X‖ ≤
      2 * |B| * D * (1 + ‖z‖ ^ 2) * ‖X‖ := by
    rw [norm_smul, norm_smul, norm_I, one_mul]
    have h5 := norm_flow_le (hν.trans (le_abs_self B)) (hμ.trans (le_abs_self B)) (le_refl ‖z‖)
    refine mul_le_mul_of_nonneg_right (((fderiv ℝ T.cutoff (z / ρ)).le_opNorm _).trans ?_)
      (norm_nonneg _)
    calc ‖fderiv ℝ T.cutoff (z / ρ)‖ * ‖flow ν μ z‖ ≤ D * ‖z‖ * (2 * |B| * ‖z‖) := by
          gcongr
          exact (hD _).trans (by gcongr)
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg B) hD0]
  have n3 : ‖ρ • linearised κ q α (fun w => (ρ * T.cutoff (w / ρ)) • (s : ℝ → ℂ) t • m w) z‖ ≤
      3 * D * (1 + ‖z‖ ^ 2) * ‖X‖ := by
    have h5 : HasFDerivAt (fun w : ℂ => ρ * T.cutoff (w / ρ)) (fderiv ℝ T.cutoff (z / ρ)) z :=
      T.hasFDerivAt_cutoff hρ0.ne' z
    have h6 : linearised κ q α ((s : ℝ → ℂ) t • m) z = 0 := by
      have h7 := linearised_add_smul (κ := κ) (q := q) (α := α) hm hm ((s : ℝ → ℂ) t - 1) z
      rwa [hm0, smul_zero, add_zero, sub_smul, one_smul, add_sub_cancel] at h7
    have h7 := norm_linearised_smul_le (κ := κ) (q := q) (α := α) h5.differentiableAt
      ((hm.differentiable (by simp) z).const_smul ((s : ℝ → ℂ) t))
    have h8 : ‖wirtinger (fun w => ((ρ * T.cutoff (w / ρ) : ℝ) : ℂ)) z‖ ≤ D * ‖z / (ρ : ℂ)‖ := by
      refine le_trans ?_ (hD _)
      have h9 : HasFDerivAt (fun w => ((ρ * T.cutoff (w / ρ) : ℝ) : ℂ)) _ z :=
        ofRealCLM.hasFDerivAt.comp z h5
      rw [wirtinger, h9.fderiv, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos, mul_two]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      have h10 : ∀ v : ℂ, ‖v‖ = 1 → ‖(ofRealCLM.comp (fderiv ℝ T.cutoff (z / ρ))) v‖ ≤
          ‖fderiv ℝ T.cutoff (z / ρ)‖ := fun v hv => by
        have := (fderiv ℝ T.cutoff (z / ρ)).le_opNorm v
        rw [hv, mul_one] at this
        simpa using this
      exact add_le_add (h10 1 norm_one) (h10 I norm_I)
    have h9 : ‖linearised κ q α (fun w => (ρ * T.cutoff (w / ρ)) • (s : ℝ → ℂ) t • m w) z‖ ≤
        3 * (D * ‖z / (ρ : ℂ)‖ * ‖X‖) := by
      refine le_of_sq_le_sq (h7.trans ?_) (by positivity)
      have h11 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h8 2)
        (sq_nonneg ‖X‖)
      rw [h6, norm_zero, show ((s : ℝ → ℂ) t • m) z = X from rfl]
      nlinarith [sq_nonneg (D * ‖z / (ρ : ℂ)‖ * ‖X‖)]
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    have h10 : ρ * ‖z / (ρ : ℂ)‖ = ‖z‖ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, mul_div_cancel₀ _ hρ0.ne']
    calc ρ * ‖_‖ ≤ ρ * (3 * (D * ‖z / (ρ : ℂ)‖ * ‖X‖)) := by gcongr
      _ = 3 * D * (ρ * ‖z / (ρ : ℂ)‖) * ‖X‖ := by ring
      _ ≤ _ := by rw [h10]; gcongr
  have n4 : ‖ρ • (√(2 * κ) : ℂ) • (!₂[I * (conj (x 1) * ((ρ * T.cutoff (z / ρ)) • X) 1),
      -(I * (x 0 * ((ρ * T.cutoff (z / ρ)) • X) 1 + ((ρ * T.cutoff (z / ρ)) • X) 0 * x 1))] :
        EuclideanSpace ℂ (Fin 2))‖ ≤ 2 * C * (1 + ‖z‖ ^ 2) * ‖X‖ := by
    rw [norm_smul, norm_smul, norm_real, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hk0.le]
    calc ρ * (√(2 * κ) * ‖_‖) ≤ ρ * (√(2 * κ) * (2 * (‖x‖ * (ρ * ‖X‖)))) := by
          gcongr
          refine (norm_bilinear_le _ _).trans ?_
          gcongr
          rw [norm_smul, norm_mul, Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hχ.1]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hρ0.le hχ.2) (norm_nonneg _)
      _ = 2 * (ρ ^ 2 * √(2 * κ) * ‖x‖) * ‖X‖ := by ring
      _ ≤ 2 * (C * (1 + ‖z‖ ^ 2)) * ‖X‖ := by gcongr
      _ = _ := by ring
  rw [smul_add]
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2))
    ((norm_add_le _ _).trans (add_le_add n3 n4))).trans_eq ?_
  rw [hXn]
  ring

end SeibergWitten.VortexLine

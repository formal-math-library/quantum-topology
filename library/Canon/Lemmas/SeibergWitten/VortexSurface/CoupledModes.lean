/-
Products of the linearised Seiberg-Witten equations with modes, at approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfacePart
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitModes

/-!
# The linearised equations and modes

Near a holomorphic curve the formal adjoint of the linearised Seiberg-Witten equations is nearly the
formal adjoint of the linearised equation of the curve: its product with the mode of a normal field
is that of the variation with the mode of the value of the normal field. The error does not depend
on the fields. The same is true at approximate solutions.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_unitMode_sub_le`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ w : ℝ → Y → ℝ}

/-- The sum of the errors at the explicit fields. -/
private theorem mul_abs_sub_le_of_errors {ρ c C₁ C₂ C₃ N n a b m q r I J Q T : ℝ} (hρ : 0 < ρ)
    (hc : 0 < c) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hN : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbn : b ≤ n)
    (hr : 0 ≤ r) (h1 : ρ * r ≤ C₁ * N) (h2 : ρ * |I - c ^ 2 * J| ≤ C₁ * N * n)
    (h3 : |T - J| ≤ C₂ / ρ * (a * b)) (h4 : a ≤ 2 * m) (h5 : c * m ≤ (1 + |C₁|) * N)
    (h6 : |Q| ≤ r * q) (h7 : q ≤ C₃ * b) : ρ * |c⁻¹ * I - (Q + c * T)| ≤
      (c⁻¹ * |C₁| + C₂ * (2 * (1 + |C₁|)) + |C₁| * C₃) * N * n := by
  have hn : 0 ≤ n := hb.trans hbn
  have k1 : ρ * |c⁻¹ * I - c * J| ≤ c⁻¹ * |C₁| * N * n := by
    have h8 : c⁻¹ * I - c * J = c⁻¹ * (I - c ^ 2 * J) := by field_simp
    rw [h8, abs_mul, abs_of_pos (inv_pos.2 hc), mul_left_comm, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (inv_pos.2 hc).le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C₁) (mul_nonneg hN hn)
  have k2 : ρ * |c * (T - J)| ≤ C₂ * (2 * (1 + |C₁|)) * N * n := by
    rw [abs_mul, abs_of_pos hc]
    calc ρ * (c * |T - J|) ≤ ρ * (c * (C₂ / ρ * (2 * m * n))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans
            (mul_le_mul_of_nonneg_left (mul_le_mul h4 hbn hb (ha.trans h4)) (by positivity))) hc.le)
              hρ.le
      _ = 2 * C₂ * n * (c * m) := by field_simp
      _ ≤ 2 * C₂ * n * ((1 + |C₁|) * N) := by gcongr
      _ = _ := by ring
  have k3 : ρ * |Q| ≤ |C₁| * C₃ * N * n := by
    calc ρ * |Q| ≤ ρ * (r * (C₃ * n)) := by
          refine mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left (h7.trans ?_) hr))
            hρ.le
          exact mul_le_mul_of_nonneg_left hbn hC₃
      _ = ρ * r * (C₃ * n) := by ring
      _ ≤ |C₁| * N * (C₃ * n) := mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) hN)) (by positivity)
      _ = _ := by ring
  have h8 : c⁻¹ * I - (Q + c * T) = (c⁻¹ * I - c * J) - c * (T - J) - Q := by ring
  rw [h8]
  have h9 := (abs_sub (c⁻¹ * I - c * J - c * (T - J)) Q).trans
    (add_le_add_left (abs_sub (c⁻¹ * I - c * J) (c * (T - J))) _)
  linarith [mul_le_mul_of_nonneg_left h9 hρ.le]

/-- Products with modes at the explicit fields, for variations near the curve. -/
private theorem exists_abs_sub_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hg : IsProfile κ g) (hκ : 0 < κ) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (V : ℝ → Y → SpinorPair)
      (η x : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → IsTestField Ω V → IsTestField univ η →
      IsTestField Ω (spread σ d foot η) →
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField univ x →
      (∀ t y, σ t y = 0 →
        x t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
        let L := pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) V
        ρ * |(∫ p : ℝ × Y, ⟪L p.1 p.2, unitMode he u v κ g σ d foot η ρ p.1 p.2⟫
              ∂(volume.prod (frameVolume e))) -
            ∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ g σ d foot x ρ p.1 p.2⟫
              ∂(volume.prod (frameVolume e))| ≤
          C * (pathMean e V + pathMean e L) *
            √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C₁, ρ₁, h1⟩ := exists_abs_integral_mode_sub_le h.contMDiff_field h.field_ne_zero
    h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self h.isNormalSection h.isRetraction
    h.exists_norm_le hΩ hg hκ Subset.rfl hΩ
  obtain ⟨C₂, hC₂, h2⟩ := h.exists_abs_integral_unitComode_sub_le hg hκ
  obtain ⟨C₃, hC₃, h3⟩ := h.exists_pathMean_unitMode_le hg hκ
  obtain ⟨C₄, hC₄, h4⟩ := h.exists_abs_pathMean_unitMode_sub_le hg hκ
  have hc := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  obtain ⟨c, hc0, hcc⟩ : ∃ c > 0, c = √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) :=
    ⟨_, Real.sqrt_pos.2 hc, rfl⟩
  have hc2 : ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 = c ^ 2 := by rw [hcc, Real.sq_sqrt hc.le]
  refine ⟨c⁻¹ * |C₁| + C₂ * (2 * (1 + |C₁|)) + |C₁| * C₃, max 1 (max ρ₁ (2 * C₄)),
    by positivity, fun ρ V η x hρ hV hη hηΩ hηv hx hxη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, r1, r4⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  intro L
  obtain ⟨z, hz, hzΩ, hzc, e1, H⟩ := h1 ρ V r1 hV
  have hxc : IsConormal he u v σ x := fun t y h0 a b ha hb => by
    rw [hxη t y h0]
    exact isConormal_curveOperator hn hn1 h.contMDiff h.dotProduct_self h.isNormalSection
      h.isRetraction hη.1 hηΩ hηv t y h0 a b ha hb
  have hNη := isTestField_normalField (he := he) (u := u) hn h.contMDiff hηΩ
  have hxΩ : IsTestField Ω (spread σ d foot x) := isTestField_spread_of_tsupport hn hn1 h.contMDiff
    h.dotProduct_self h.isNormalSection h.isRetraction hΩ h.exists_norm_le hNη hx.1
      fun p h0 hp => by
        rw [hxη p.1 p.2 h0, curveOperator_congr (η' := fun _ _ => 0)
          (notMem_tsupport_iff_eventuallyEq.1 hp), curveOperator_zero]
  -- the spinors on the curve
  have hcm {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField Ω (spread σ d foot w)) :
      IsCompactPath (unitComode he u κ g σ d foot w ρ) :=
    ((isTestField_comode (κ := κ) (ρ := ρ) (he := he) hg hρ0 hn hn1 h.contMDiff h.dotProduct_self
      h.isNormalSection.contMDiff h.isNormalSection.imQ_mul hw).smul _).isCompactPath
  have hn0 {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w) (hwΩ : IsTestField Ω (spread σ d foot w)) :=
    curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
      h.isNormalSection h.isRetraction h.exists_norm_le hw hwΩ
  have hadd := curveIntegral_add hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
    h.isNormalSection h.isRetraction h.exists_norm_le
    (isCurveFunction_norm_sq h.isRetraction hη hηΩ) (isCurveFunction_norm_sq h.isRetraction hx hxΩ)
    1 1 (h := fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2) fun t y _ => by rw [one_mul, one_mul]
  have e2 := H η x hη hηΩ hηv hx hxη
  have e3 := h2 ρ z x hρ1 hz hzΩ hzc hx hxΩ hxc
  have e4 := (h4 ρ z hρ1 hz hzΩ).2 hzc
  have e5 := (h3 ρ 0 x 0 hρ1 le_rfl hx hxΩ (by simp) _ (.inr rfl)).1
  have e6 : √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) ≤
      √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2) := by
    rw [hadd, one_mul, one_mul]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hn0 hη hηΩ))
  have hU (t : ℝ) (y : Y) : comode he u κ g ρ σ (spread σ d foot z) t y =
      c • unitComode he u κ g σ d foot z ρ t y := by
    rw [unitComode, ← hcc, smul_inv_smul₀ hc0.ne']
  simp only [hU] at e1
  have hV' : IsCompactPath fun t y => V t y - c • unitComode he u κ g σ d foot z ρ t y :=
    hV.isCompactPath.sub ((hcm hzΩ).of_eq_zero ((hcm hzΩ).1.const_smul c) fun t y h => by
      rw [h, smul_zero])
  have e7 : ∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ g σ d foot x ρ p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) =
        (∫ p : ℝ × Y, ⟪V p.1 p.2 - c • unitComode he u κ g σ d foot z ρ p.1 p.2,
          unitComode he u κ g σ d foot x ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        c * ∫ p : ℝ × Y, ⟪unitComode he u κ g σ d foot z ρ p.1 p.2,
          unitComode he u κ g σ d foot x ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    rw [← integral_const_mul, ← integral_add (hV'.integrable_inner he (hcm hxΩ))
      (((hcm hzΩ).integrable_inner he (hcm hxΩ)).const_mul c)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [inner_sub_left, real_inner_smul_left]
    ring
  have e8 := hV'.abs_integral_inner_le he (hcm hxΩ)
  have hN : 0 ≤ pathMean e V + pathMean e L := add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  have hr := pathMean_nonneg (e := e) fun t y => V t y - c • unitComode he u κ g σ d foot z ρ t y
  have e9 : c * pathMean e (unitComode he u κ g σ d foot z ρ) ≤ (1 + |C₁|) *
      (pathMean e V + pathMean e L) := by
    have k1 := (hV.isCompactPath.norm_le_add he hV' (h := unitComode he u κ g σ d foot z ρ)
      (inv_pos.2 hc0).le (inv_pos.2 hc0).le fun t y => by
        rw [← mul_add, le_inv_mul_iff₀ hc0, ← Real.norm_of_nonneg hc0.le, ← norm_smul,
          Real.norm_of_nonneg hc0.le]
        have k2 := norm_sub_le (V t y) (V t y - c • unitComode he u κ g σ d foot z ρ t y)
        rwa [sub_sub_cancel] at k2).1
    rw [← mul_add, le_inv_mul_iff₀ hc0] at k1
    have k2 := (le_mul_of_one_le_left hr hρ1).trans
      (e1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) hN))
    linarith [pathMean_nonneg (e := e) L]
  have e10 : √(curveIntegral e σ foot fun t y => ‖z t y‖ ^ 2) ≤
      2 * pathMean e (unitComode he u κ g σ d foot z ρ) := by
    have k1 : C₄ / ρ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hρ0 two_pos]
      linarith
    have k2 := mul_le_mul_of_nonneg_right k1 (hn0 hz hzΩ)
    have k3 := neg_le_of_abs_le e4
    have k4 := pathMean_nonneg (e := e) (unitComode he u κ g σ d foot z ρ)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow]
    linarith [sq_nonneg (pathMean e (unitComode he u κ g σ d foot z ρ))]
  rw [e7]
  simp only [unitMode, real_inner_smul_right, integral_const_mul, ← hcc]
  rw [hc2] at e2
  exact mul_abs_sub_le_of_errors hρ0 hc0 hC₂ hC₃ hN (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) e6 hr
    e1 e2 e3 e10 e9 e8 e5

omit [T2Space Y] in
include he in
/-- An integral over three products. -/
private theorem abs_integral_le_of_products {a b a' b' a'' b'' : ℝ → Y → SpinorPair}
    (ha : IsCompactPath a) (hb : IsCompactPath b) (ha' : IsCompactPath a') (hb' : IsCompactPath b')
    (ha'' : IsCompactPath a'') (hb'' : IsCompactPath b'') {C : ℝ} (hC : 0 ≤ C) {F : ℝ × Y → ℝ}
    (hF : ∀ t y, |F (t, y)| ≤
      ‖a t y‖ * ‖b t y‖ + C * (‖a' t y‖ * ‖b' t y‖) + ‖a'' t y‖ * ‖b'' t y‖) :
    |∫ p, F p ∂(volume.prod (frameVolume e))| ≤ pathMean e a * pathMean e b +
      C * (pathMean e a' * pathMean e b') + pathMean e a'' * pathMean e b'' := by
  have i1 := ha.integrable_norm_mul_norm he hb
  have i2 := (ha'.integrable_norm_mul_norm he hb').const_mul C
  have i3 := ha''.integrable_norm_mul_norm he hb''
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((i1.add i2).add i3) (.of_forall fun p => hF p.1 p.2))).trans
      ?_
  rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul]
  exact add_le_add (add_le_add (ha.integral_norm_mul_norm_le he hb) (mul_le_mul_of_nonneg_left
    (ha'.integral_norm_mul_norm_le he hb') hC)) (ha''.integral_norm_mul_norm_le he hb'')

omit [T2Space Y] in
include he in
/-- Products of values `L` at `U` with a field, in terms of values at the field `χ • U`. -/
private theorem abs_sub_le_of_cutoff {U L L' L₀ m m' : ℝ → Y → SpinorPair} (hU : IsCompactPath U)
    (hL : IsCompactPath L) (hL' : IsCompactPath L') (hL₀ : IsCompactPath L₀) (hm : IsCompactPath m)
    (hm' : IsCompactPath m') {χ q : ℝ → Y → ℝ} (hχ : Continuous fun p : ℝ × Y => χ p.1 p.2)
    (hq : Continuous fun p : ℝ × Y => q p.1 p.2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t y, m t y ≠ 0 → ‖L' t y - χ t y • L t y‖ ≤ C * (|q t y| * ‖U t y‖)) :
    |(∫ p : ℝ × Y, ⟪L p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      |(∫ p : ℝ × Y, ⟪L₀ p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪χ p.1 p.2 • U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| +
      (pathMean e L * pathMean e (fun t y => (1 - χ t y) • m t y) +
        C * (pathMean e U * pathMean e fun t y => q t y • m t y) +
        pathMean e (fun t y => L₀ t y - L' t y) * pathMean e m) +
      pathMean e U * pathMean e fun t y => (1 - χ t y) • m' t y := by
  have hsmul {b : ℝ → Y → ℝ} (hb : Continuous fun p : ℝ × Y => b p.1 p.2) {W : ℝ → Y → SpinorPair}
      (hW : IsCompactPath W) : IsCompactPath fun t y => b t y • W t y :=
    hW.of_eq_zero (hb.smul hW.1) fun t y h => by rw [h, smul_zero]
  have hχc : Continuous fun p : ℝ × Y => 1 - χ p.1 p.2 := continuous_const.sub hχ
  have hχm := hsmul (b := fun t y => 1 - χ t y) hχc hm
  have hχm' := hsmul (b := fun t y => 1 - χ t y) hχc hm'
  have h1 := abs_integral_le_of_products (he := he) hL hχm hU (hsmul hq hm) (hL₀.sub hL') hm hC
    (F := fun p => ⟪L p.1 p.2 - L₀ p.1 p.2, m p.1 p.2⟫) fun t y => by
      by_cases h0 : m t y = 0
      · simp [h0]
      · have h2 : L t y - L₀ t y = (1 - χ t y) • L t y - (L' t y - χ t y • L t y) -
            (L₀ t y - L' t y) := by
          rw [sub_smul, one_smul]
          abel
        rw [h2, inner_sub_left, inner_sub_left, real_inner_smul_left, ← real_inner_smul_right]
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          (abs_real_inner_le_norm _ _) ((abs_real_inner_le_norm _ _).trans ?_)))
            (abs_real_inner_le_norm _ _))
        rw [norm_smul (q t y), Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right (h t y h0) (norm_nonneg _)).trans_eq ?_
        ring
  have h2 := hU.abs_integral_inner_le he hχm'
  have h3 : (∫ p : ℝ × Y, ⟪L p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
      ∫ p : ℝ × Y, ⟪U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      ((∫ p : ℝ × Y, ⟪L₀ p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪χ p.1 p.2 • U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
      (∫ p : ℝ × Y, ⟪L p.1 p.2 - L₀ p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
      ∫ p : ℝ × Y, ⟪U p.1 p.2, (1 - χ p.1 p.2) • m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    have k1 : ∫ p : ℝ × Y, ⟪L p.1 p.2 - L₀ p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
        (∫ p : ℝ × Y, ⟪L p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
          ∫ p : ℝ × Y, ⟪L₀ p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
      simp only [inner_sub_left]
      exact integral_sub (hL.integrable_inner he hm) (hL₀.integrable_inner he hm)
    have k2 : ∫ p : ℝ × Y, ⟪U p.1 p.2, (1 - χ p.1 p.2) • m' p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) =
        (∫ p : ℝ × Y, ⟪U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
          ∫ p : ℝ × Y, ⟪χ p.1 p.2 • U p.1 p.2, m' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
      rw [← integral_sub (hU.integrable_inner he hm') ((hsmul hχ hU).integrable_inner he hm')]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [k1, k2]
    ring
  rw [h3]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right h1 _)) h2)

/-- The sum of the errors at approximate solutions. -/
private theorem add_le_of_errors {a t b C₁ C₂ C₃ C₄ C₅ M u l v z r D S n α₀ α₁ α₂ α₃ E T T' : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hb : 0 ≤ b) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄) (h5 : 0 ≤ C₅) (hM : 0 ≤ M) (hu : 0 ≤ u) (hl : 0 ≤ l) (hn : 0 ≤ n)
    (hD0 : 0 ≤ D) (hv : v ≤ u) (hr : r ≤ C₅ * t * (u + l)) (hz : z ≤ l + M * u + C₃ * r)
    (hD : D ≤ C₄ * (a * z + (a + a) * v)) (hS : S ≤ z + D) (hα₀ : α₀ ≤ C₂ * n)
    (hα₁ : α₁ ≤ C₃ * C₂ * t * n) (hα₂ : α₂ ≤ b * t * n) (hα₃ : α₃ ≤ C₃ * C₂ * t * n)
    (hE : E ≤ C₁ * t * (v + S) * n) (hT : T ≤ l * α₁ + C₃ * (u * α₂) + D * α₀)
    (hT' : T' ≤ u * α₃) : E + T + T' ≤ (C₂ * C₄ * (3 + M) * a +
      (C₁ * (2 + M + C₃ * C₅ + C₄ * (3 + M) + C₄ * C₃ * C₅) + 2 * C₃ * C₂ + C₃ * b +
        C₂ * C₄ * C₃ * C₅) * t) * (u + l) * n := by
  obtain ⟨N, hN⟩ : ∃ N, N = u + l := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by linarith
  rw [← hN] at hr ⊢
  have e1 : z ≤ (1 + M) * N + C₃ * C₅ * t * N := by
    have k1 : M * u ≤ M * N := mul_le_mul_of_nonneg_left (by linarith) hM
    linarith [mul_le_mul_of_nonneg_left hr h3]
  have e2 : D ≤ C₄ * (3 + M) * a * N + C₄ * C₃ * C₅ * t * N := by
    have k1 : a * z + (a + a) * v ≤ (3 + M) * a * N + C₃ * C₅ * t * N := by
      have k2 := mul_le_mul_of_nonneg_left e1 ha
      have k3 : (a + a) * v ≤ (a + a) * N := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have k4 : a * (C₃ * C₅ * t * N) ≤ C₃ * C₅ * t * N :=
        mul_le_of_le_one_left (by positivity) ha1
      linarith
    linarith [mul_le_mul_of_nonneg_left k1 h4]
  have e3 : v + S ≤ (2 + M + C₃ * C₅ + C₄ * (3 + M) + C₄ * C₃ * C₅) * N := by
    have k1 : C₃ * C₅ * N * t ≤ C₃ * C₅ * N := mul_le_of_le_one_right (by positivity) ht1
    have k2 : C₄ * C₃ * C₅ * N * t ≤ C₄ * C₃ * C₅ * N := mul_le_of_le_one_right (by positivity) ht1
    have k3 : C₄ * (3 + M) * N * a ≤ C₄ * (3 + M) * N := mul_le_of_le_one_right (by positivity) ha1
    linarith
  have f1 : C₁ * t * (v + S) * n ≤
      C₁ * t * ((2 + M + C₃ * C₅ + C₄ * (3 + M) + C₄ * C₃ * C₅) * N) * n := by gcongr
  have f2 : l * α₁ ≤ N * (C₃ * C₂ * t * n) := by
    refine (mul_le_mul_of_nonneg_left hα₁ hl).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    positivity
  have f3 : C₃ * (u * α₂) ≤ C₃ * (N * (b * t * n)) := by
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hα₂ hu).trans
      (mul_le_mul_of_nonneg_right (by linarith) ?_)) h3
    positivity
  have f4 : D * α₀ ≤ (C₄ * (3 + M) * a * N + C₄ * C₃ * C₅ * t * N) * (C₂ * n) :=
    (mul_le_mul_of_nonneg_left hα₀ hD0).trans (mul_le_mul_of_nonneg_right e2 (by positivity))
  have f5 : u * α₃ ≤ N * (C₃ * C₂ * t * n) := by
    refine (mul_le_mul_of_nonneg_left hα₃ hu).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    positivity
  linarith

/-- The sum of the errors at approximate solutions, in terms of multiples of the errors. -/
private theorem le_of_errors {ρ a b C₁ C₂ C₃ C₄ C₅ M M' u l v z r s D S n n₁ n₂ α₀ α₁ α₂ α₃ E X : ℝ}
    (hρ : 1 ≤ ρ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (h4 : 0 ≤ C₄) (hM : 0 ≤ M) (hM' : C₂ * C₄ * (3 + M) ≤ M') (hu : 0 ≤ u) (hl : 0 ≤ l)
    (hD0 : 0 ≤ D) (hn₁ : 0 ≤ n₁) (hn₁n : n₁ ≤ n) (hn₂n : n₂ ≤ n) (hv : v ≤ 1 * u)
    (hr : ρ * r ≤ C₅ * (u + l)) (hs : s ≤ M * u + C₃ * r) (hz : z ≤ 1 * l + 1 * s)
    (hD : D ≤ C₄ * (a * z + (a + a) * v)) (hS : S ≤ 1 * z + 1 * D) (hα₀ : α₀ ≤ C₂ * n₁)
    (hα₁ : ρ * α₁ ≤ C₃ * C₂ * n₁) (hα₂ : ρ * α₂ ≤ b * n₁) (hα₃ : ρ * α₃ ≤ C₃ * C₂ * n₂)
    (hE : ρ * E ≤ C₁ * (v + S) * n)
    (hX : X ≤ E + (l * α₁ + C₃ * (u * α₂) + D * α₀) + u * α₃) :
    X ≤ (M' * a + (C₁ * (2 + M + C₃ * |C₅| + C₄ * (3 + M) + C₄ * C₃ * |C₅|) + 2 * C₃ * C₂ + C₃ * b +
      C₂ * C₄ * C₃ * |C₅|) / ρ) * (u + l) * n := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hn : 0 ≤ n := hn₁.trans hn₁n
  have hul : 0 ≤ u + l := add_nonneg hu hl
  have key {x y : ℝ} (h : ρ * x ≤ y) : x ≤ y * ρ⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀' hρ0]
  refine hX.trans ((add_le_of_errors (t := ρ⁻¹) (C₅ := |C₅|) (v := v) (S := S) (n := n) (M := M)
    (z := z) (r := r) ha ha1 (inv_pos.2 hρ0).le (inv_le_one_of_one_le₀ hρ) hb h1 h2 h3 h4
    (abs_nonneg _) hM hu hl hn hD0 (by linarith) ?_ (by linarith) hD (by linarith)
    (hα₀.trans (by gcongr)) ?_ ?_ ?_ ?_ le_rfl le_rfl).trans ?_)
  · refine (key hr).trans ?_
    rw [mul_right_comm]
    gcongr
    exact le_abs_self _
  · refine (key hα₁).trans ?_
    rw [mul_right_comm]
    gcongr
  · refine (key hα₂).trans ?_
    rw [mul_right_comm]
    gcongr
  · refine (key hα₃).trans ?_
    rw [mul_right_comm]
    gcongr
  · refine (key hE).trans_eq ?_
    ring
  · rw [div_eq_mul_inv]
    gcongr

/-- **The linearised equations and modes**: near a curve, the product of the formal adjoint of the
linearised equations with the mode of a normal field `η` is that of the variation with the mode of
the value `x` of the linearised equation of the curve at `η`. The function `w` measures the distance
from the end of the region where the section is normal. -/
theorem IsCurveSetting.exists_abs_integral_unitMode_sub_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ a > 0, M * a ≤ 1 → ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ η x : ℝ → Y → ℍ[ℝ])
      (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ a ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ a) → IsTestField univ U →
      IsTestField univ η → (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) →
      (∀ t y, σ t y = 0 → η t y ≠ 0 → 5 ≤ w t y) → IsTestField univ x →
      (∀ t y, σ t y = 0 →
        x t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
        |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ U p.1 p.2,
              unitMode he u v κ g σ d foot η ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
            ∫ p : ℝ × Y, ⟪U p.1 p.2, unitComode he u κ g σ d foot x ρ p.1 p.2⟫
              ∂(volume.prod (frameVolume e))| ≤
          (M * a + C / ρ) * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) *
            √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2) := by
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hd0 := h.isRetraction.pos
  obtain ⟨M, hM0, hcut⟩ := h.exists_cutoffs hσ hw (β := fun _ _ => 0)
    (hasBoundedDerivs_const he contMDiff_const) (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    fun t y _ h0 => (h0 rfl).elim
  have h' : IsCurveSetting he u v (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) σ P B d foot R :=
    { h with isNormalSection := h.isNormalSection_curveRegion hσ hw hwΩ }
  have hΩ' (x : ℝ) (p q : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (_ : ‖σ q.1 q.2‖ < d)
      (hpq : foot p = foot q) (h5 : p ∈ curveRegion σ d foot {p | x ≤ w p.1 p.2}) :
      q ∈ curveRegion σ d foot {p | x ≤ w p.1 p.2} := fun _ => hpq ▸ h5 hp
  obtain ⟨C₁, ρ₁, hC₁, h1⟩ := exists_abs_sub_le h' (hΩ' 1) hg hκ
  obtain ⟨C₂, hC₂, h2⟩ := h'.exists_pathMean_unitMode_le hg hκ
  have hσ₁ : IsNormalSection he u v {p | 1 ≤ w p.1 p.2} σ P B :=
    h.isNormalSection.mono fun p hp => hwΩ _ _ (zero_lt_one.trans_le hp)
  obtain ⟨C₄, hC₄, h4⟩ := hσ₁.exists_pathMean_sub_le h.contMDiff_field h.field_ne_zero hv
    h.dotProduct_self hg hκ hμ hm hμm (h.exists_abs_pathDeriv_le hσ hμ hw hwΩ hμσ)
  refine ⟨C₂ * C₄ * (3 + M) + M + 1 / d + C₄ + 1, by positivity, fun a ha hMa => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ : a ≤ d ∧ M * a ≤ 1 ∧ C₄ * a ≤ 1 ∧ a ≤ 1 := by
    have h5 : 0 ≤ C₂ * C₄ * (3 + M) * a := by positivity
    have h6 : 0 ≤ M * a := by positivity
    have h7 : 0 ≤ C₄ * a := by positivity
    have h8 : 0 ≤ 1 / d * a := by positivity
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    rw [← div_le_one hd0, div_eq_mul_one_div, mul_comm]
    linarith
  obtain ⟨χ, f, q, q', C₃, hC₃, ⟨hχ, -, hq, -⟩, hχs, hp⟩ := hcut a ha a1 a2
  choose hχ01 hf01 hq0 hq0' hβχ hfχ hχ' hf1 hfoot using hp
  obtain ⟨Q, hQ⟩ := hq.exists_norm_le []
  obtain ⟨C₅, ρ₅, h5⟩ := h.isNormalSection.exists_pathMean_smul_le_of_strength h.contMDiff_field
    h.field_ne_zero hv h.dotProduct_self hg hκ hμ hm hμm (by positivity : 0 < a / 6) hq
    fun t y h => (hq0 t y h).1
  refine ⟨C₁ * (2 + M + C₃ * |C₅| + C₄ * (3 + M) + C₄ * C₃ * |C₅|) + 2 * C₃ * C₂ +
    C₃ * (6 / a * |Q| * C₂) + C₂ * C₄ * C₃ * |C₅|, max (max 1 (1 / a)) (max ρ₁ ρ₅),
    fun ρ A φ η x U hρ hA hφ hAφ hU hη hηv hηw hx hxη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρa⟩, r1, r5⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hA₀, hφ₀⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self h.isNormalSection.contMDiff h.isNormalSection.contMDiff_form
    h.isNormalSection.contMDiff_spinor h.isNormalSection.imQ_mul
  -- the spinors on the curve
  have hη5 : IsTestField (curveRegion σ d foot {p | 5 ≤ w p.1 p.2}) (spread σ d foot η) :=
    isTestField_spread_of_mem hn hn1 h.contMDiff h.dotProduct_self h.isNormalSection h.isRetraction
      h.exists_norm_le (isClosed_le continuous_const hw.contMDiff.continuous)
      (fun p hp => hwΩ _ _ (lt_of_lt_of_le (by norm_num) hp)) hη hηw
  have h51 : curveRegion σ d foot {p | 5 ≤ w p.1 p.2} ⊆ curveRegion σ d foot {p | 1 ≤ w p.1 p.2} :=
    fun p hp hpd => (by norm_num : (1 : ℝ) ≤ 5).trans (hp hpd)
  have hx5 : IsTestField (curveRegion σ d foot {p | 5 ≤ w p.1 p.2}) (spread σ d foot x) :=
    isTestField_spread_of_tsupport hn hn1 h.contMDiff h.dotProduct_self
      (h'.isNormalSection.mono h51) h.isRetraction (hΩ' 5) h.exists_norm_le
      (isTestField_normalField (he := he) (u := u) hn h.contMDiff hη5) hx.1 fun p h0 hp => by
        rw [hxη p.1 p.2 h0, curveOperator_congr (η' := fun _ _ => 0)
          (notMem_tsupport_iff_eventuallyEq.1 hp), curveOperator_zero]
  have hη1 : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot η) :=
    ⟨hη5.1, hη5.2.1, hη5.2.2.trans h51⟩
  have hx1 : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot x) :=
    ⟨hx5.1, hx5.2.1, hx5.2.2.trans h51⟩
  have hw5 {x : ℝ → Y → ℍ[ℝ]}
      (hx : IsTestField (curveRegion σ d foot {p | 5 ≤ w p.1 p.2}) (spread σ d foot x)) (t : ℝ)
      (y : Y) (h0 : spread σ d foot x t y ≠ 0) :
      ‖σ t y‖ < d ∧ 5 ≤ w (foot (t, y)).1 (foot (t, y)).2 := by
    obtain ⟨h3, h4, -, -⟩ := hx.foot_mem h.isRetraction (p := (t, y)) h0
    exact ⟨h4, h3 h4⟩
  have hχσ {x : ℝ → Y → ℍ[ℝ]}
      (hx : IsTestField (curveRegion σ d foot {p | 5 ≤ w p.1 p.2}) (spread σ d foot x)) (t : ℝ)
      (y : Y) (h0 : spread σ d foot x t y ≠ 0) : |1 - χ t y| ≤ C₃ * ‖σ t y‖ :=
    ((hfoot t y (hw5 hx t y h0).1).1 (hw5 hx t y h0).2).2
  obtain ⟨m, hm'⟩ : ∃ m, m = unitMode he u v κ g σ d foot η ρ := ⟨_, rfl⟩
  obtain ⟨m', hm''⟩ : ∃ m, m = unitComode he u κ g σ d foot x ρ := ⟨_, rfl⟩
  obtain ⟨k0, k1⟩ := h2 ρ C₃ η (fun t y => 1 - χ t y) hρ1 hC₃ hη hη1 (hχσ hη5) m (.inl hm')
  have k2 := (h2 ρ (6 / a * |Q|) η q hρ1 (by positivity) hη hη1 (fun t y _ => by
    by_cases h0 : q t y = 0
    · rw [h0, abs_zero]
      positivity
    · have h6 := mul_le_mul_of_nonneg_left (hq0 t y h0).1 (by positivity : 0 ≤ 6 / a)
      rw [div_mul_div_cancel₀ ha.ne', div_self (by norm_num)] at h6
      refine ((hQ t y).trans (le_abs_self Q)).trans ?_
      linarith [mul_le_mul_of_nonneg_right h6 (abs_nonneg Q)]) m (.inl hm')).2
  obtain ⟨-, k3⟩ := h2 ρ C₃ x (fun t y => 1 - χ t y) hρ1 hC₃ hx hx1 (hχσ hx5) m' (.inr hm'')
  -- the parts of the variation
  have htest {b : ℝ → Y → ℝ} (hb : HasBoundedDerivs e b) {W : ℝ → Y → SpinorPair}
      (hW : IsTestField univ W) : IsTestField univ fun t y => b t y • W t y :=
    hW.smul_of_tsupport hb.contMDiff (subset_univ _)
  have hL {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) :
      IsTestField univ (pathHessian he u (-1) A φ W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ (-1)
  have hL₀ {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : IsTestField univ
      (pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA₀ hφ₀ (-1)
  have hV := htest hχ hU
  have hVχ : IsTestField ({p : ℝ × Y | 1 ≤ w p.1 p.2} ∩ {p | ‖σ p.1 p.2‖ < a})
      fun t y => χ t y • U t y :=
    hU.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp => ⟨one_le_two.trans hp.2, hp.1⟩)
  have hVc : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) fun t y => χ t y • U t y :=
    hU.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp hd => (hfoot _ _ hd).2 hp.1 hp.2)
  have e1 := h1 ρ _ η x r1 hVc hη hη1 hηv hx hxη
  have e4 := h4 (-1) a ρ a A φ _ (.inr rfl) a3 ((div_le_iff₀' ha).1 hρa) ha ha.le hA hφ
    (fun p hp _ => hAφ p (hwΩ _ _ (zero_lt_one.trans_le hp))) hVχ
  have e5 := h5 (-1) ρ A φ U (.inr rfl) r5 hA hφ (fun t y h => (hAφ _ (hwΩ _ _
    (zero_lt_one.trans_le (hq0 t y h).2))).imp (·.trans a4) (·.trans a4)) hU
  have hsm (t : ℝ) (y : Y) := pathHessian_smul (he := he) (u := u) (s := -1) (A := A) (φ := φ)
    (hχ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
      (hU.1.mdifferentiableAt (x := (t, y)) (by simp))
  have hz₁ := hU.pathMean_le_add he (htest hq hU) hM0 hC₃
    (F := fun t y => pathHessian he u (-1) A φ (fun t y => χ t y • U t y) t y -
      χ t y • pathHessian he u (-1) A φ U t y) fun t y => by
        rw [hsm, add_sub_cancel_left, norm_pathSymbol (.inr rfl), norm_smul, Real.norm_eq_abs,
          ← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (hχ' t y) (norm_nonneg _)
  have hz := (hL hU).pathMean_le_add he ((hL hV).sub (htest hχ (hL hU)))
    (F := pathHessian he u (-1) A φ fun t y => χ t y • U t y) zero_le_one zero_le_one fun t y => by
      rw [one_mul, one_mul]
      refine (norm_le_norm_add_norm_sub' _ (χ t y • pathHessian he u (-1) A φ U t y)).trans
        (add_le_add_left ?_ _)
      rw [norm_smul, Real.norm_of_nonneg (hχ01 t y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 t y).2
  have hS := (hL hV).pathMean_le_add he ((hL₀ hV).sub (hL hV))
    (F := pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      fun t y => χ t y • U t y) zero_le_one zero_le_one fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_add_norm_sub' _ _
  have hv' : pathMean e (fun t y => χ t y • U t y) ≤ 1 * pathMean e U :=
    pathMean_le_mul he zero_le_one hU fun t y => by
      rw [one_mul, norm_smul, Real.norm_of_nonneg (hχ01 t y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 t y).2
  have hmc : IsCompactPath m := hm' ▸ ((isTestField_mode hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self hσ.contMDiff hσ.imQ_mul
      (isTestField_normalField hn h.contMDiff hη1)).smul _).isCompactPath
  have hmc' : IsCompactPath m' := hm'' ▸ ((isTestField_comode hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self hσ.contMDiff hσ.imQ_mul hx1).smul _).isCompactPath
  have hfin := abs_sub_le_of_cutoff (he := he) (χ := χ) (q := q) hU.isCompactPath
    (hL hU).isCompactPath (hL hV).isCompactPath (hL₀ hV).isCompactPath hmc hmc'
    hχ.contMDiff.continuous hq.contMDiff.continuous hC₃ fun t y h0 => by
      obtain ⟨h6, h7⟩ := hw5 hη5 t y fun h8 => h0 (by
        rw [hm']
        simp [unitMode, mode, modeValue, normalVector, normalField, alphaPart, h8])
      have h8 := hfχ t y
      rw [((hfoot t y h6).1 h7).1, one_mul] at h8
      rw [hsm, add_sub_cancel_left, norm_pathSymbol (.inr rfl), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
  rw [← hm', ← hm''] at e1 ⊢
  have hadd := curveIntegral_add hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
    h'.isNormalSection h.isRetraction h.exists_norm_le
    (isCurveFunction_norm_sq h.isRetraction hη hη1) (isCurveFunction_norm_sq h.isRetraction hx hx1)
    1 1 (h := fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2) fun t y _ => by rw [one_mul, one_mul]
  rw [one_mul, one_mul] at hadd
  have hn0 {ζ : ℝ → Y → ℍ[ℝ]} (hζ : IsTestField univ ζ)
      (hζ1 : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot ζ)) :=
    curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
      h'.isNormalSection h.isRetraction h.exists_norm_le hζ hζ1
  exact le_of_errors hρ1 ha.le a4 (by positivity) hC₁ hC₂ hC₃ hC₄.le hM0
    (by linarith [one_div_pos.2 hd0]) (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _)
    (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (hadd ▸ le_add_of_nonneg_right (hn0 hx hx1)))
    (Real.sqrt_le_sqrt (hadd ▸ le_add_of_nonneg_left (hn0 hη hη1))) hv' e5 hz₁ hz e4 hS k0 k1 k2 k3
    e1 hfin

end SeibergWitten.VortexSurface

import Canon.Lemmas.Analysis.UnitaryGroup.Smearing
import Canon.Lemmas.StateIntegral.RegularisedPentagon
import Canon.Lemmas.StateIntegral.PhiProduct
import Canon.Lemmas.StateIntegral.WeylConvolution

/-!
# The pentagon relation of Faddeev's quantum dilogarithm as operators

For two strongly continuous unitary groups `U(s) = exp (isP)`, `V(t) = exp (itX)` in Weyl form
`U(s) V(t) = exp (ist/2π) V(t) U(s)` the unitary operators given by the functional calculus satisfy
`Φ_b(P) Φ_b(X) = Φ_b(X) Φ_b(P + X) Φ_b(P)`.

## Main results

* `StateIntegral.regularised_operator_pentagon`
* `StateIntegral.operator_pentagon`
-/

open MeasureTheory Filter Topology Complex
open scoped Real BoundedContinuousFunction

noncomputable section

namespace StateIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U V : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
/-- The group of the sum of a Weyl pair is a strongly continuous unitary group. -/
theorem weylSum_unitaryGroup (hU : UnitaryGroup U) (hV : UnitaryGroup V)
    (hweyl : ∀ s t v, U s (V t v) = exp (I * s * t / (2 * π)) • V t (U s v)) :
    UnitaryGroup (weylSum U V) where
  map_zero := by
    ext v
    simp [weylSum, hU.zero_apply, hV.zero_apply]
  map_add s t := by
    ext v
    simp only [weylSum, ContinuousLinearMap.mul_def, smul_apply, ContinuousLinearMap.comp_apply,
      map_smul]
    rw [hweyl, map_smul, hU.apply_apply, hV.apply_apply, smul_smul, smul_smul, ← exp_add,
      ← exp_add]
    congr 2
    push_cast
    ring
  norm_map t v := by
    rw [weylSum, smul_apply, norm_smul, ContinuousLinearMap.comp_apply, hV.norm_map, hU.norm_map,
      show I * (t : ℂ) ^ 2 / (4 * π) = ((t ^ 2 / (4 * π) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  continuous v := by
    simp only [weylSum, smul_apply, ContinuousLinearMap.comp_apply]
    exact (by fun_prop : Continuous fun t : ℝ => exp (I * t ^ 2 / (4 * π))).smul
      ((continuous_uncurry_of_isometry hV.norm_map hV.continuous).comp
        (continuous_id.prodMk (hU.continuous v)))

/-- Faddeev's function on the real line as a bounded continuous function. -/
def phiReal {b : ℝ} (hb : 0 < b) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => faddeevPhi b x)
    (continuous_faddeevPhi_real hb) 1 fun x => (norm_faddeevPhi_real hb x).le

/-- The value of the bounded continuous function `phiReal`. -/
theorem phiReal_apply {b : ℝ} (hb : 0 < b) (x : ℝ) : phiReal hb x = faddeevPhi b x := rfl

/-- The operator of Faddeev's function is unitary. -/
theorem calculus_phiReal_mem_unitary (hU : UnitaryGroup U) {b : ℝ} (hb : 0 < b) :
    hU.calculus (phiReal hb) ∈ unitary (H →L[ℂ] H) :=
  hU.calculus_mem_unitary fun x => norm_faddeevPhi_real hb x

variable {b : ℝ}

/-- **The regularised pentagon relation of operators.** -/
theorem regularised_operator_pentagon (hb : 0 < b) (hU : UnitaryGroup U) (hV : UnitaryGroup V)
    (hweyl : ∀ s t v, U s (V t v) = exp (I * s * t / (2 * π)) • V t (U s v))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < phiHalfWidth b) (hε'' : ε < b⁻¹)
    {g₁ g₂ L R : ℝ →ᵇ ℂ} (h₁ : ∀ x, g₁ x = regPhi b ε ε x)
    (h₂ : ∀ x, g₂ x = regPhi b ε (2 * ε) x) (hL : ∀ x, L x = pentagonLeft b ε x)
    (hR : ∀ x, R x = pentagonRight b ε x) (v : H) :
    (weylSum_unitaryGroup hU hV hweyl).calculus g₁ (hU.calculus g₁ v) =
      exp (-(I * ε ^ 2 / (4 * π))) •
        hV.calculus L (hU.calculus g₂ (hV.calculus R v)) := by
  have hπ : (2 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hτ : ε < 2 * π * ε := lt_mul_of_one_lt_left hε (by linarith)
  have hτ₂ : 2 * ε < 2 * π * ε := by nlinarith
  have hG₁ := integrable_regPhiFourier hb hε' hε hτ
  have hG₂ := integrable_regPhiFourier hb hε' (mul_pos two_pos hε) hτ₂
  have inv : ∀ τ, 0 < τ → τ < 2 * π * ε → ∀ x : ℝ, regPhi b ε τ x =
      ∫ t, regPhiFourier b ε τ t * exp ((t * x : ℝ) * I) := fun τ h h' x => by
    rw [← integral_regPhiFourier_mul_exp hb hε hε' hε'' h h' x]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    congr 2
    push_cast; ring
  rw [← hU.integral_smul_eq_calculus hG₁ (fun x => (h₁ x).trans (inv ε hε hτ x)),
    ← (weylSum_unitaryGroup hU hV hweyl).integral_smul_eq_calculus hG₁
      (fun x => (h₁ x).trans (inv ε hε hτ x)),
    integral_weylSum_integral hU.norm_map hV.norm_map hU.continuous hV.continuous
      (fun s t v => (hU.apply_apply s t v).symm) hweyl hG₁ hG₁ v,
    ← hU.integral_smul_eq_calculus hG₂ (fun x => (h₂ x).trans (inv _ (mul_pos two_pos hε) hτ₂ x)),
    ← ContinuousLinearMap.integral_comp_comm _ (hU.integrable_smul hG₂ _), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  set C : ℂ := exp (-(I * ε ^ 2 / (4 * π))) * regPhiFourier b ε (2 * ε) s with hC
  set S : C(ℝ, ℝ) := ⟨fun x => x - s / (2 * π), by fun_prop⟩
  have hcoef : Integrable fun c : ℝ => regPhiFourier b ε ε c * regPhiFourier b ε ε (s - c) *
      exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π))) := by
    obtain ⟨K, m, hm, hK⟩ := exists_bound_regPhiFourier hb hε' hε hτ
    refine Integrable.mul_bdd (c := 1) (hG₁.mul_bdd (c := K)
      ((continuous_regPhiFourier hb hε (hτ.trans (mul_lt_mul_of_pos_left hε' Real.two_pi_pos))).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun c => ?_)) (by fun_prop) (Eventually.of_forall fun c => ?_)
    · have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
      exact (hK _).trans (mul_le_of_le_one_right hK0
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (s - c)])))
    · rw [show I * ((c : ℂ) ^ 2 / (4 * π) - c * s / (2 * π)) =
        ((c ^ 2 / (4 * π) - c * s / (2 * π) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
  have hf : ∀ x, (C • (L.compContinuous S * R)) x = ∫ c : ℝ, regPhiFourier b ε ε c *
      regPhiFourier b ε ε (s - c) * exp (I * (c ^ 2 / (4 * π) - c * s / (2 * π))) *
        exp ((c * x : ℝ) * I) := fun x => by
    rw [BoundedContinuousFunction.coe_smul]
    simp only []
    rw [BoundedContinuousFunction.mul_apply,
      BoundedContinuousFunction.compContinuous_apply, smul_eq_mul, hL, hR, hC]
    refine (regularised_pentagon hb hε hε' hε'' s x).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only
    congr 2
    push_cast; ring
  rw [hV.integral_smul_eq_calculus hcoef hf]
  rw [map_smul, map_mul, smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    map_smul]
  have hcomm := hV.weyl_calculus (s / (2 * π)) (U s) (fun t w => by
    rw [hweyl]; congr 2; push_cast; ring) (L.compContinuous S) (hV.calculus R v)
  rw [hcomm]
  have e : (L.compContinuous S).compContinuous ⟨fun x => x + s / (2 * π), by fun_prop⟩ = L := by
    ext x; simp [S]
  rw [e, map_smul (hV.calculus L), smul_smul, hC]

/-- **The pentagon relation** `Φ_b(P) Φ_b(X) = Φ_b(X) Φ_b(P + X) Φ_b(P)` of a Weyl pair. -/
theorem operator_pentagon (hb : 0 < b) (hU : UnitaryGroup U) (hV : UnitaryGroup V)
    (hweyl : ∀ s t v, U s (V t v) = exp (I * s * t / (2 * π)) • V t (U s v)) :
    hU.calculus (phiReal hb) * hV.calculus (phiReal hb) =
      hV.calculus (phiReal hb) * (weylSum_unitaryGroup hU hV hweyl).calculus (phiReal hb) *
        hU.calculus (phiReal hb) := by
  set hW := weylSum_unitaryGroup hU hV hweyl
  set φ := phiReal hb with hφ
  obtain ⟨δ, hδ0, hδh, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < phiHalfWidth b ∧ δ < b⁻¹ := by
    obtain ⟨δ, h1, h2⟩ := exists_between (lt_min (phiHalfWidth_pos hb) (inv_pos.2 hb))
    exact ⟨δ, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  obtain ⟨K, hK0, hK⟩ := exists_bound_pentagon_factors hb hδh
  set ε : ℕ → ℝ := fun n => δ / (n + 1) with hεdef
  have hε0 : ∀ n, 0 < ε n := fun n => div_pos hδ0 (by positivity)
  have hεδ : ∀ n, ε n ≤ δ := fun n => div_le_self hδ0.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa [hεdef, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hb1 : ∀ n x, _ := fun n x => hK (ε n) x (hε0 n).le (hεδ n)
  have hεh : ∀ n, |ε n| < phiHalfWidth b := fun n => by
    rw [abs_of_pos (hε0 n)]; linarith [hεδ n]
  have he : ∀ n, |ε n / (2 * π)| < phiHalfWidth b := fun n => by
    rw [abs_of_pos (div_pos (hε0 n) Real.two_pi_pos)]
    exact (div_le_self (hε0 n).le (by linarith [Real.two_le_pi])).trans_lt
      ((le_abs_self _).trans_lt (hεh n))
  have cL : ∀ n, Continuous (pentagonLeft b (ε n)) := fun n => by
    have h := continuous_faddeevPhi_line (ε := -(ε n / (2 * π))) hb (by rw [abs_neg]; exact he n)
    refine Continuous.div (by fun_prop) ?_ fun x => faddeevPhi_ne_zero' hb (by
      rw [sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub, abs_neg]; exact he n)
    simpa [sub_eq_add_neg] using h
  let G₁ : ℕ → ℝ →ᵇ ℂ := fun n => .ofNormedAddCommGroup (regPhi b (ε n) (ε n))
    (continuous_regPhi hb (hεh n)) K fun x => (hb1 n x).1
  let G₂ : ℕ → ℝ →ᵇ ℂ := fun n => .ofNormedAddCommGroup (regPhi b (ε n) (2 * ε n))
    (continuous_regPhi hb (hεh n)) K fun x => (hb1 n x).2.1
  let L : ℕ → ℝ →ᵇ ℂ := fun n => .ofNormedAddCommGroup (pentagonLeft b (ε n)) (cL n) K
    fun x => (hb1 n x).2.2.1
  let R : ℕ → ℝ →ᵇ ℂ := fun n => .ofNormedAddCommGroup (pentagonRight b (ε n))
    (continuous_faddeevPhi_line hb (he n)) K fun x => (hb1 n x).2.2.2
  have nle : ∀ {f : ℝ → ℂ} (hc : Continuous f) (hf : ∀ x, ‖f x‖ ≤ K),
      ‖BoundedContinuousFunction.ofNormedAddCommGroup f hc K hf‖ ≤ K := fun hc hf =>
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hK0.le _
  have tG₁ : ∀ x, Tendsto (fun n => G₁ n x) atTop (𝓝 (φ x)) := fun x => by
    simpa [G₁, hφ, phiReal_apply, Function.comp_def] using (tendsto_regPhi hb 1 x).comp hεt
  have tG₂ : ∀ x, Tendsto (fun n => G₂ n x) atTop (𝓝 (φ x)) := fun x => by
    simpa [G₂, hφ, phiReal_apply, Function.comp_def] using (tendsto_regPhi hb 2 x).comp hεt
  have tL : ∀ x, Tendsto (fun n => L n x) atTop (𝓝 (star φ x)) := fun x => by
    have e : star φ x = (faddeevPhi b x)⁻¹ := by
      rw [BoundedContinuousFunction.star_apply, hφ, phiReal_apply,
        inv_eq_conj (norm_faddeevPhi_real hb x)]
      rfl
    rw [e]
    simpa [L, Function.comp_def] using (tendsto_pentagonLeft hb x).comp hεt
  have tR : ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (φ x)) := fun x => by
    exact ((tendsto_pentagonRight hb x).comp hεt).congr fun n => rfl
  have comp : ∀ {X : ℝ → H →L[ℂ] H} (hX : UnitaryGroup X) {F : ℕ → ℝ →ᵇ ℂ} {f : ℝ →ᵇ ℂ},
      (∀ n, ‖F n‖ ≤ K) → (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
      ∀ {w : ℕ → H} {w₀ : H}, Tendsto w atTop (𝓝 w₀) →
        Tendsto (fun n => hX.calculus (F n) (w n)) atTop (𝓝 (hX.calculus f w₀)) := by
    intro X hX F f hF hFf w w₀ hw
    have h1 := hX.tendsto_calculus hF hFf w₀
    have h2 : Tendsto (fun n => hX.calculus (F n) (w n - w₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (hX.norm_calculus_apply_le _ _).trans
        (mul_le_mul_of_nonneg_right (hF n) (norm_nonneg _))) ?_
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hw).const_mul K)
    simpa using h1.add h2
  have key : ∀ w, hW.calculus φ (hU.calculus φ w) =
      hV.calculus (star φ) (hU.calculus φ (hV.calculus φ w)) := fun w => by
    have l1 := comp hW (F := G₁) (fun n => nle _ _) tG₁
      (comp hU (F := G₁) (fun n => nle _ _) tG₁ (tendsto_const_nhds (x := w)))
    have r1 := comp hV (F := L) (fun n => nle _ _) tL (comp hU (F := G₂) (fun n => nle _ _) tG₂
      (comp hV (F := R) (fun n => nle _ _) tR (tendsto_const_nhds (x := w))))
    have hω : Tendsto (fun n => exp (-(I * (ε n : ℂ) ^ 2 / (4 * π)))) atTop (𝓝 1) := by
      have hc : Continuous fun e : ℝ => exp (-(I * (e : ℂ) ^ 2 / (4 * π))) := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp hεt
    have r2 := hω.smul r1
    rw [one_smul] at r2
    refine tendsto_nhds_unique l1 (r2.congr fun n => ?_)
    exact (regularised_operator_pentagon hb hU hV hweyl (hε0 n) ((hεδ n).trans_lt hδh)
      ((hεδ n).trans_lt hδb) (g₁ := G₁ n) (g₂ := G₂ n) (L := L n) (R := R n)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) w).symm
  ext w
  have hu : hV.calculus φ * hV.calculus (star φ) = 1 := by
    rw [map_star]
    exact (Unitary.mem_iff.1 (calculus_phiReal_mem_unitary hV hb)).2
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [key, ← ContinuousLinearMap.comp_apply (hV.calculus φ), ← ContinuousLinearMap.mul_def, hu]
  rfl

end StateIntegral

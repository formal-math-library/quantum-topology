/-
An equation whose parameter depends on the distance from a zero, in units of a small scale.
-/
import Canon.Lemmas.Walker.WallCrossing.Divided
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equations with a frozen parameter near a common zero

Let `Φ t x = 0` be a family of equations with the solution `x = 0`, and let `κ` be a smooth map with
`κ 0 = 0`.  We put `ζ (‖κ x‖ ^ 2 / ε ^ 2)` in the place of `t`.  As `ε` tends to `0`, the solutions
of the size `ε` are those of the equation with the derivatives of `Φ t` and `κ` at `0` in the place
of `Φ t` and `κ`.

## Main results

* `ComparisonTheorems.Walker.exists_scaled_zero`: near a simple solution of the limit equation there is
  exactly one solution for each small `ε`.
* `ComparisonTheorems.Walker.exists_tendsto_scaled`: solutions that tend to `0` tend, after division by
  `ε`, to solutions of the limit equation.
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {Φ : ℝ → X → X} {κ : X → W} {ζ : ℝ → ℝ}

/-- The equation with the parameter `ζ (‖κ x‖ ^ 2 / ε ^ 2)`. -/
def frozenFamily (Φ : ℝ → X → X) (κ : X → W) (ζ : ℝ → ℝ) (ε : ℝ) (x : X) : X :=
  Φ (ζ (‖κ x‖ ^ 2 / ε ^ 2)) x

/-- The equation for the solutions of the size `ε`, extended to `ε = 0`. -/
def scaledEquation (Φ : ℝ → X → X) (κ : X → W) (ζ : ℝ → ℝ) (q : ℝ × X) : X :=
  divided Φ q.1 (ζ (‖Hadamard.meanFDeriv κ (q.1 • q.2) q.2‖ ^ 2)) q.2

variable [CompleteSpace X] [CompleteSpace W]

/-- The limit equation. -/
theorem scaledEquation_zero (x : X) :
    scaledEquation Φ κ ζ (0, x) = fderiv ℝ (Φ (ζ (‖fderiv ℝ κ 0 x‖ ^ 2))) 0 x := by
  rw [scaledEquation, divided_zero, zero_smul, Hadamard.meanFDeriv_zero]

/-- The equation is smooth. -/
theorem contDiff_scaledEquation (hΦ : ContDiff ℝ ∞ fun q : ℝ × X => Φ q.1 q.2)
    (hκ : ContDiff ℝ ∞ κ) (hζ : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (scaledEquation Φ κ ζ) :=
  (contDiff_divided hΦ).comp (contDiff_fst.prodMk ((hζ.comp
    ((Hadamard.contDiff_meanFDeriv_smul_apply hκ).norm_sq ℝ)).prodMk contDiff_snd))

/-- For `ε ≠ 0` the equation is a multiple of the frozen one. -/
theorem scaledEquation_eq_smul (hΦ : ContDiff ℝ ∞ fun q : ℝ × X => Φ q.1 q.2) (h0 : ∀ t, Φ t 0 = 0)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) {ε : ℝ} (hε : ε ≠ 0) (x : X) :
    scaledEquation Φ κ ζ (ε, x) = ε⁻¹ • frozenFamily Φ κ ζ ε (ε • x) := by
  have h1 : ‖Hadamard.meanFDeriv κ (ε • x) x‖ ^ 2 = ‖κ (ε • x)‖ ^ 2 / ε ^ 2 := by
    rw [Hadamard.meanFDeriv_smul_apply hκ hκ0 hε, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
      inv_pow, sq_abs, div_eq_inv_mul]
  rw [scaledEquation, h1]
  exact divided_eq_smul (hΦ.comp (contDiff_const.prodMk contDiff_id)) (h0 _) hε x

omit [CompleteSpace X] [CompleteSpace W] in
/-- The frozen equation is smooth. -/
theorem contDiff_frozenFamily (hΦ : ContDiff ℝ ∞ fun q : ℝ × X => Φ q.1 q.2)
    (hκ : ContDiff ℝ ∞ κ) (hζ : ContDiff ℝ ∞ ζ) (ε : ℝ) : ContDiff ℝ ∞ (frozenFamily Φ κ ζ ε) :=
  hΦ.comp ((hζ.comp ((hκ.norm_sq ℝ).div_const _)).prodMk contDiff_id)

/-- The derivative of the frozen equation at a solution of the size `ε`. -/
theorem fderiv_scaledEquation (hΦ : ContDiff ℝ ∞ fun q : ℝ × X => Φ q.1 q.2) (h0 : ∀ t, Φ t 0 = 0)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) (hζ : ContDiff ℝ ∞ ζ) {ε : ℝ} (hε : ε ≠ 0) (x : X) :
    (fderiv ℝ (scaledEquation Φ κ ζ) (ε, x)).comp (.inr ℝ ℝ X) =
      fderiv ℝ (frozenFamily Φ κ ζ ε) (ε • x) := by
  have h1 := (((contDiff_scaledEquation hΦ hκ hζ).differentiable (by simp)
    (ε, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right ε x)).fderiv
  have h2 : scaledEquation Φ κ ζ ∘ (fun y => (ε, y)) =
      fun y => ε⁻¹ • (frozenFamily Φ κ ζ ε <| ε • y) :=
    funext fun y => scaledEquation_eq_smul hΦ h0 hκ hκ0 hε y
  have h3 : Differentiable ℝ fun y => frozenFamily Φ κ ζ ε (ε • y) :=
    ((contDiff_frozenFamily hΦ hκ hζ ε).comp (contDiff_id.const_smul ε)).differentiable (by simp)
  rw [← h1, h2, fderiv_fun_const_smul (h3 x), fderiv_comp_smul, smul_smul, inv_mul_cancel₀ hε,
    one_smul]

variable [FiniteDimensional ℝ X]

/-- **The solution of the size `ε`.**  Near a simple solution `x₀` of the limit equation there is
exactly one solution for each small `ε`. -/
theorem exists_scaled_zero (hΦ : ContDiff ℝ ∞ fun q : ℝ × X => Φ q.1 q.2) (h0 : ∀ t, Φ t 0 = 0)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) (hζ : ContDiff ℝ ∞ ζ) {x₀ : X} {M : X →L[ℝ] X}
    (h₀ : fderiv ℝ (Φ (ζ (‖fderiv ℝ κ 0 x₀‖ ^ 2))) 0 x₀ = 0)
    (hM : HasFDerivAt (fun x => fderiv ℝ (Φ (ζ (‖fderiv ℝ κ 0 x‖ ^ 2))) 0 x) M x₀)
    (hdet : M.det ≠ 0) :
    ∃ ψ : ℝ → X, Tendsto ψ (𝓝[>] 0) (𝓝 x₀) ∧
      (∀ᶠ ε in 𝓝[>] 0, frozenFamily Φ κ ζ ε (ε • ψ ε) = 0 ∧
        SignType.sign (fderiv ℝ (frozenFamily Φ κ ζ ε) (ε • ψ ε)).det = SignType.sign M.det) ∧
      ∀ (ε : ℕ → ℝ) (x : ℕ → X), Tendsto ε atTop (𝓝[>] 0) →
        Tendsto (fun n => (ε n)⁻¹ • x n) atTop (𝓝 x₀) →
          (∀ n, frozenFamily Φ κ ζ (ε n) (x n) = 0) → ∀ᶠ n in atTop, x n = ε n • ψ (ε n) := by
  have hG := contDiff_scaledEquation hΦ hκ hζ
  have heq : ∀ {ε : ℝ}, ε ≠ 0 → ∀ x, scaledEquation Φ κ ζ (ε, x) =
    ε⁻¹ • frozenFamily Φ κ ζ ε (ε • x) := fun hε x => scaledEquation_eq_smul hΦ h0 hκ hκ0 hε x
  set G := scaledEquation Φ κ ζ
  have hG' : HasStrictFDerivAt G (fderiv ℝ G (0, x₀)) (0, x₀) :=
    hG.contDiffAt.hasStrictFDerivAt (by simp)
  have hG0 : G (0, x₀) = 0 := (scaledEquation_zero x₀).trans h₀
  have hGM : (fderiv ℝ G (0, x₀)).comp (.inr ℝ ℝ X) = M := by
    have h1 := (hG.differentiable (by simp) (0, x₀)).hasFDerivAt.comp x₀
      (hasFDerivAt_prodMk_right 0 x₀)
    refine h1.unique (hM.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
    exact scaledEquation_zero x
  have hinv : ((fderiv ℝ G (0, x₀)).comp (.inr ℝ ℝ X)).IsInvertible := by
    rw [hGM]
    exact ⟨M.toContinuousLinearEquivOfDetNeZero hdet, rfl⟩
  have hψ := hG'.tendsto_implicitFunctionOfProdDomain hinv
  have hz := hG'.eventually_apply_implicitFunctionOfProdDomain hinv
  have hu := hG'.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  set ψ := hG'.implicitFunctionOfProdDomain hinv
  rw [hG0] at hz hu
  refine ⟨ψ, hψ.mono_left nhdsWithin_le_nhds, ?_, fun ε x hε hx hzx => ?_⟩
  · have hdc : Continuous fun q => ((fderiv ℝ G q).comp (.inr ℝ ℝ X)).det :=
      ContinuousLinearMap.continuous_det.comp
        ((hG.continuous_fderiv (by simp)).clm_comp continuous_const)
    have hs : ∀ᶠ q in 𝓝 (0, x₀), SignType.sign ((fderiv ℝ G q).comp (.inr ℝ ℝ X)).det =
        SignType.sign M.det := by
      have h1 := (continuousAt_sign_of_ne_zero (by rwa [hGM])).comp
        (hdc.continuousAt (x := (0, x₀)))
      rw [ContinuousAt, nhds_discrete SignType, tendsto_pure, Function.comp_apply, hGM] at h1
      exact h1
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
      ((tendsto_id.prodMk_nhds hψ).eventually hs).filter_mono nhdsWithin_le_nhds] with ε h1 h2 h3
    have hε : ε ≠ 0 := (mem_Ioi.1 h2).ne'
    refine ⟨?_, ?_⟩
    · rw [heq hε] at h1
      exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero hε)
    · rwa [id, fderiv_scaledEquation hΦ h0 hκ hκ0 hζ hε] at h3
  · filter_upwards [((hε.mono_right nhdsWithin_le_nhds).prodMk_nhds hx).eventually hu,
      hε.eventually eventually_mem_nhdsWithin] with n h1 h2
    have hεn : ε n ≠ 0 := (mem_Ioi.1 h2).ne'
    have h3 : G (ε n, (ε n)⁻¹ • x n) = 0 := by
      rw [heq hεn, smul_inv_smul₀ hεn, hzx, smul_zero]
    rw [h1.1 h3, smul_inv_smul₀ hεn]

/-- **Solutions that tend to `0`**: after division by `ε` they accumulate at a solution of the limit
equation, if the derivatives of `Φ t` and `κ` have no common zero. -/
theorem exists_tendsto_scaled (hΦ : ContDiff ℝ ∞ fun q : ℝ × X => Φ q.1 q.2) (h0 : ∀ t, Φ t 0 = 0)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ 0 = 0) (hζ : Continuous ζ)
    (hK : ∀ t x, fderiv ℝ (Φ t) 0 x = 0 → fderiv ℝ κ 0 x = 0 → x = 0) {ε : ℕ → ℝ} {x : ℕ → X}
    {r₁ r₂ : ℝ} (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 0))
    (hs : ∀ n, ‖κ (x n)‖ ^ 2 / ε n ^ 2 ∈ Icc r₁ r₂) (hz : ∀ n, frozenFamily Φ κ ζ (ε n) (x n) = 0) :
    ∃ (φ : ℕ → ℕ) (y : X), StrictMono φ ∧
      Tendsto (fun n => (ε (φ n))⁻¹ • x (φ n)) atTop (𝓝 y) ∧
        fderiv ℝ (Φ (ζ (‖fderiv ℝ κ 0 y‖ ^ 2))) 0 y = 0 ∧ ‖fderiv ℝ κ 0 y‖ ^ 2 ∈ Icc r₁ r₂ := by
  let ρ : ℕ → ℝ := fun n => ‖x n‖ + ε n
  have hρ0 : ∀ n, 0 < ρ n := fun n => add_pos_of_nonneg_of_pos (norm_nonneg _) (hε0 n)
  have hρ : Tendsto ρ atTop (𝓝 0) := by simpa using hx.norm.add hε
  let r : ℕ → ℝ := fun n => ‖κ (x n)‖ ^ 2 / ε n ^ 2
  let u : ℕ → X := fun n => (ρ n)⁻¹ • x n
  let s : ℕ → ℝ := fun n => (ρ n)⁻¹ * ε n
  have hus : ∀ n, ‖u n‖ + s n = 1 := fun n => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hρ0 n).le, ← mul_add, inv_mul_cancel₀ (hρ0 n).ne']
  have hs0 : ∀ n, 0 < s n := fun n => mul_pos (inv_pos.2 (hρ0 n)) (hε0 n)
  obtain ⟨⟨y, s₀, r₀⟩, ⟨-, -, hr₀⟩, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (0 : X) 1).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := r₁) (b := r₂)))).tendsto_subseq (x := fun n => (u n, s n, r n)) fun n =>
        ⟨by
          rw [mem_closedBall_zero_iff]
          linarith [hus n, hs0 n], ⟨(hs0 n).le, by linarith [hus n, norm_nonneg (u n)]⟩, hs n⟩
  have hu := (continuous_fst.tendsto _).comp hlim
  have hs' := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hr := ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hρφ := hρ.comp hφ.tendsto_atTop
  -- the limit solves the linearised equation
  have h1 : fderiv ℝ (Φ (ζ r₀)) 0 y = 0 := by
    have h2 := ((contDiff_divided hΦ).continuous.tendsto (0, ζ r₀, y)).comp
      (hρφ.prodMk_nhds (((hζ.tendsto r₀).comp hr).prodMk_nhds hu))
    rw [divided_zero] at h2
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
    have h3 := divided_eq_smul (f := Φ) (p := ζ (r (φ n)))
      (hΦ.comp (contDiff_const.prodMk contDiff_id)) (h0 _) (hρ0 (φ n)).ne' (u (φ n))
    rw [smul_inv_smul₀ (hρ0 (φ n)).ne'] at h3
    exact (h3.trans (by rw [show Φ (ζ (r (φ n))) (x (φ n)) = 0 from hz (φ n), smul_zero])).symm
  have h2 : ‖fderiv ℝ κ 0 y‖ ^ 2 = r₀ * s₀ ^ 2 := by
    have h3 := ((Hadamard.contDiff_meanFDeriv_smul_apply hκ).continuous.norm.tendsto (0, y)).comp
      (hρφ.prodMk_nhds hu)
    rw [zero_smul, Hadamard.meanFDeriv_zero] at h3
    refine tendsto_nhds_unique (h3.pow 2) ((hr.mul (hs'.pow 2)).congr fun n => ?_)
    have h4 := Hadamard.meanFDeriv_smul_apply hκ hκ0 (hρ0 (φ n)).ne' (u (φ n))
    rw [smul_inv_smul₀ (hρ0 (φ n)).ne'] at h4
    have h5 := (hε0 (φ n)).ne'
    change ‖κ (x (φ n))‖ ^ 2 / ε (φ n) ^ 2 * ((ρ (φ n))⁻¹ * ε (φ n)) ^ 2 =
      ‖Hadamard.meanFDeriv κ (ρ (φ n) • (ρ (φ n))⁻¹ • x (φ n)) (u (φ n))‖ ^ 2
    rw [smul_inv_smul₀ (hρ0 (φ n)).ne', h4, norm_smul, norm_inv, Real.norm_of_nonneg (hρ0 _).le]
    field_simp
  -- it is not zero
  have hs₀ : s₀ ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at h2
    have h3 := tendsto_nhds_unique (hu.norm.add hs')
      (tendsto_const_nhds.congr fun n => (hus (φ n)).symm)
    simp [hK _ _ h1 h2, h] at h3
  have hlim' : Tendsto (fun n => (ε (φ n))⁻¹ • x (φ n)) atTop (𝓝 (s₀⁻¹ • y)) := by
    refine ((hs'.inv₀ hs₀).smul hu).congr fun n => ?_
    change ((ρ (φ n))⁻¹ * ε (φ n))⁻¹ • (ρ (φ n))⁻¹ • x (φ n) = _
    rw [smul_smul, mul_inv, inv_inv, mul_comm (ρ (φ n)), mul_assoc, mul_inv_cancel₀ (hρ0 _).ne',
      mul_one]
  have h3 : ‖fderiv ℝ κ 0 (s₀⁻¹ • y)‖ ^ 2 = r₀ := by
    rw [map_smul, norm_smul, mul_pow, h2, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  exact ⟨φ, s₀⁻¹ • y, hφ, hlim', by rw [h3, map_smul, h1, smul_zero], by rwa [h3]⟩

end ComparisonTheorems.Walker

end

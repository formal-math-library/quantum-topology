/-
Means of the parts and of the derivatives of solutions off the zeros of the field.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ZerosGradientMean

/-!
# Solutions off the zeros of the field

Let `φ` be the spinor of a solution on a closed three-manifold for the perturbation `r v` with large
`r`, and let `I` be the integral of `r |q - v|`, where `q` is the vector of `φ`.  Off the zeros of
`v` the part of `φ` that is opposite to `v` is bounded by `|q - v|`, and the derivatives of `φ` are
bounded by `I` in the mean, with constants for compact families of frames and fields.

## Main results

* `SeibergWitten.LargeField.exists_mul_norm_sq_betaPart_le`
* `SeibergWitten.LargeField.exists_integral_gradientNorm_sq_le`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The inverse of the square root, changed near zero into a smooth function. -/
theorem exists_contDiff_eq_inv_sqrt {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ s, c ≤ s → ρ s = (√s)⁻¹ := by
  refine ⟨fun s => Real.smoothTransition (2 / c * s - 1) * (√s)⁻¹, contDiff_iff_contDiffAt.2
    fun s => ?_, fun s hs => ?_⟩
  · obtain hs | hs := lt_or_ge s (c / 2)
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs] with t ht
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hc]
      linarith [mem_Iio.1 ht]
    · have hs0 : 0 < s := by linarith
      exact (Real.smoothTransition.contDiff.contDiffAt.comp s (by fun_prop)).mul
        ((contDiffAt_id.sqrt hs0.ne').inv (Real.sqrt_pos.2 hs0).ne')
  · have h1 : 1 ≤ 2 / c * s - 1 := by
      rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    simp only
    rw [Real.smoothTransition.one_of_one_le h1, one_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v : W → Y → Fin 3 → ℝ} {K : Set Y}

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- Off its zeros a family of fields has a length bounded below, and the inverse of its length
agrees with a smooth family. -/
theorem exists_inv_sqrt_eventuallyEq (hv : IsSmoothFunctionFamily v) (hM : IsCompact M)
    (hK : IsCompact K) (hK0 : ∀ w ∈ M, ∀ y ∈ K, v w y ≠ 0) :
    ∃ c > 0, (∀ w ∈ M, ∀ y ∈ K, c ≤ √(v w y ⬝ᵥ v w y)) ∧
      ∃ σ : W → Y → ℝ, IsSmoothFunctionFamily σ ∧ ∀ w ∈ M, ∀ y ∈ K, ∀ᶠ p in 𝓝 (w, y),
        σ p.1 p.2 = (√(v p.1 p.2 ⬝ᵥ v p.1 p.2))⁻¹ := by
  have h1 : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : W × Y => v p.1 p.2 ⬝ᵥ v p.1 p.2 := by
    have hi (k : Fin 3) := contMDiff_pi_space.1 hv k
    exact ContMDiff.sum fun k _ => (hi k).mul (hi k)
  obtain ⟨c, hc, h2⟩ : ∃ c > 0, ∀ w ∈ M, ∀ y ∈ K, c ≤ v w y ⬝ᵥ v w y := by
    obtain h | h := (M ×ˢ K).eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun w hw y hy => absurd (h ▸ mk_mem_prod hw hy) (notMem_empty _)⟩
    · obtain ⟨p, hp, h3⟩ := (hM.prod hK).exists_isMinOn h h1.continuous.continuousOn
      exact ⟨v p.1 p.2 ⬝ᵥ v p.1 p.2, (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne'
        (dotProduct_self_eq_zero.not.2 (hK0 _ hp.1 _ hp.2)), fun w hw y hy =>
          isMinOn_iff.1 h3 (w, y) ⟨hw, hy⟩⟩
  obtain ⟨ρ, hρ, h3⟩ := exists_contDiff_eq_inv_sqrt (half_pos hc)
  refine ⟨√c, Real.sqrt_pos.2 hc, fun w hw y hy => Real.sqrt_le_sqrt (h2 w hw y hy),
    fun w y => ρ (v w y ⬝ᵥ v w y), hρ.contMDiff.comp h1, fun w hw y hy => ?_⟩
  filter_upwards [h1.continuous.continuousAt.eventually_const_lt
    ((half_lt_self hc).trans_le (h2 w hw y hy))] with p hp using h3 _ hp.le

section Means

variable (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v)
include hE hdir hn hM hv

/-- **The part that is opposite to the field** is small off the zeros of the field. -/
theorem exists_mul_norm_sq_betaPart_le {c : ℝ} (hc : 0 < c)
    (hcK : ∀ w ∈ M, ∀ y ∈ K, c ≤ √(v w y ⬝ᵥ v w y)) : ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ x,
    IsPath (he w) (u w) (v w) 0 r (fun _ => x) → ∀ y ∈ K, ∀ V,
      V = (√(v w y ⬝ᵥ v w y))⁻¹ • v w y →
      r ^ 2 * ‖betaPart V (direction (he w) (u w) y) (x.2 y)‖ ^ 2 ≤
        C * (r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ + 1) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_betaPart_le_of_le_family (he := he) hE hdir hn hM hv
    (b := fun _ => 0) contMDiff_const
  refine ⟨1 + (κ / c) ^ 3 + 3 * κ / c ^ 3 + κ ^ 2 / c ^ 5, by positivity,
    fun w hw r hr x hx y hy V hV => ?_⟩
  have hr1 : 1 ≤ r := le_trans (by
    rw [add_assoc, add_assoc]
    exact le_add_of_nonneg_right (by positivity)) hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  set s := √(v w y ⬝ᵥ v w y)
  have hcs : c ≤ s := hcK w hw y hy
  have hs : 0 < s := hc.trans_le hcs
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isPath_const_iff.1 hx).1.2.continuous.continuousOn
  have h1 : κ * r ^ (-(1 / 3) : ℝ) ≤ s := by
    have h2 : κ / c ≤ r ^ (1 / 3 : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero,
        ← Real.rpow_natCast (r ^ (1 / 3 : ℝ)), ← Real.rpow_mul hr0.le]
      norm_num
      refine le_trans ?_ hr
      have : 0 < 3 * κ / c ^ 3 + κ ^ 2 / c ^ 5 := by positivity
      linarith
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hc] at h2
    nlinarith [Real.rpow_pos_of_pos hr0 (1 / 3)]
  have h2 := (h w hw r hr1 _ B hx (fun _ y => hB y (mem_univ y)) 0 y s rfl h1).2
  have hss : s * s = v w y ⬝ᵥ v w y :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hVv : v w y ⬝ᵥ V = s := by
    rw [hV, dotProduct_smul, ← hss, smul_eq_mul, inv_mul_cancel_left₀ hs.ne']
  have hV1 : V ⬝ᵥ V = 1 := by
    nth_rw 1 [hV]
    rw [smul_dotProduct, hVv, smul_eq_mul, inv_mul_cancel₀ hs.ne']
  have h3 : s - ‖alphaPart V (direction (he w) (u w) y) (x.2 y)‖ ^ 2 ≤
      3 * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ := by
    have h4 := sum_spinorVector_mul (direction (he w) (u w) y) V (x.2 y)
    have h5 := abs_dotProduct_le (spinorVector (direction (he w) (u w) y) (x.2 y) - v w y) V
    have h6 : ‖V‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k =>
      abs_le_one_iff_mul_self_le_one.2 (hV1 ▸ Finset.single_le_sum (f := fun i => V i * V i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ k))
    rw [sub_dotProduct, hVv, dotProduct, h4] at h5
    have h7 := mul_le_of_le_one_right (norm_nonneg
      (spinorVector (direction (he w) (u w) y) (x.2 y) - v w y)) h6
    linarith [neg_le_of_abs_le h5, sq_nonneg ‖betaPart V (direction (he w) (u w) y) (x.2 y)‖]
  rw [← hV] at h2
  set b := ‖betaPart V (direction (he w) (u w) y) (x.2 y)‖
  set q := ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
  have h4 : r * s ^ 3 * b ^ 2 ≤ κ * (3 * q + κ / (r * s ^ 2)) := h2.trans (by gcongr)
  have h5 : r ^ 2 * b ^ 2 ≤ 3 * κ / s ^ 3 * (r * q) + κ ^ 2 / s ^ 5 := by
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ r / s ^ 3)
    refine (le_of_eq ?_).trans (h6.trans (le_of_eq ?_)) <;> field_simp
  have hq : 0 ≤ r * q := by positivity
  have h6 : 3 * κ / s ^ 3 * (r * q) + κ ^ 2 / s ^ 5 ≤
      3 * κ / c ^ 3 * (r * q) + κ ^ 2 / c ^ 5 := by gcongr
  have h7 : 0 ≤ 3 * κ / c ^ 3 := by positivity
  have h8 : 0 ≤ κ ^ 2 / c ^ 5 := by positivity
  have h9 : 0 ≤ (κ / c) ^ 3 := by positivity
  refine h5.trans (h6.trans ?_)
  nlinarith [mul_nonneg h8 hq, mul_nonneg h9 hq]

/-- The spinors of solutions are bounded. -/
theorem exists_norm_sq_spinor_le_const : ∃ B, 0 ≤ B ∧ ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ x,
    IsPath (he w) (u w) (v w) 0 r (fun _ => x) → ∀ y, ‖x.2 y‖ ^ 2 ≤ B := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_spinor_le_sqrt_family (he := he) hE hdir hn hM hv
    (b := fun _ => 0) contMDiff_const
  obtain ⟨B, hB, h1⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hv.clm_comp imQCLM
  refine ⟨B + κ, by positivity, fun w hw r hr x hx y => ?_⟩
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isPath_const_iff.1 hx).1.2.continuous.continuousOn
  refine (h w hw r hr _ B' hx (fun _ y => hB' y (mem_univ y)) 0 y).trans (add_le_add ?_ ?_)
  · exact (norm_imQ_eq (v w y)).symm.trans_le (h1 () w hw y)
  · exact mul_le_of_le_one_right hκ.le (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num))

/-- **The derivatives of a solution** in the mean. -/
theorem exists_integral_gradientNorm_sq_le [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hvol : ∃ C, ∀ w ∈ M, ∀ ε > 0,
      (frameVolume (e w)).real {y | √(v w y ⬝ᵥ v w y) ≤ ε} ≤ C * ε ^ 2) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ x, IsPath (he w) (u w) (v w) 0 r (fun _ => x) →
      ∫ y, gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume (e w) ≤
        C * (∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
          ∂frameVolume (e w) + 1) := by
  obtain ⟨κ, hκ, h⟩ := exists_integral_gradientNorm_sq_div_le_family (he := he) hE hdir hn hM hv
    (b := fun _ => 0) contMDiff_const hvol
  obtain ⟨B, hB, h1⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hv
  set m := ((3 * (B * B) + 1) ^ (3 / 8 : ℝ) : ℝ)
  refine ⟨m * κ, by positivity, fun w hw r hr x hx => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hx' := (isPath_const_iff.1 hx).1
  have hg := ((isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w)
    (isSmoothFunctionFamily_const hx'.1)
      (isSmoothFunctionFamily_const hx'.2)).contMDiff 0).continuous
  set g : Y → ℝ := fun y => gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0 y ^ 2
  set D : Y → ℝ := fun y => (v w y ⬝ᵥ v w y + r ^ (-(2 / 3) : ℝ)) ^ (3 / 8 : ℝ)
  have h2 (y : Y) : 0 < v w y ⬝ᵥ v w y + r ^ (-(2 / 3) : ℝ) :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Real.rpow_pos_of_pos hr0 _)
  have hD (y : Y) : 0 < D y := Real.rpow_pos_of_pos (h2 y) _
  have hDm (y : Y) : D y ≤ m := by
    refine Real.rpow_le_rpow (h2 y).le (add_le_add ?_ ?_) (by norm_num)
    · have h3 := h1 () w hw y
      refine (le_abs_self _).trans ((abs_dotProduct_le _ _).trans ?_)
      gcongr
    · exact Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hDc : Continuous D := by
    have h3 : Continuous fun y => v w y ⬝ᵥ v w y := by
      have h4 := (hv.contMDiff w).continuous
      exact h4.dotProduct h4
    exact (h3.add continuous_const).rpow_const fun y => Or.inl (h2 y).ne'
  calc ∫ y, g y ∂frameVolume (e w) ≤ ∫ y, m * (g y / D y) ∂frameVolume (e w) := by
        refine integral_mono (integrable_frameVolume (he w) hg) (integrable_frameVolume (he w)
          (continuous_const.mul (hg.div hDc fun y => (hD y).ne'))) fun y => ?_
        simp only
        rw [← mul_div_assoc, le_div_iff₀ (hD y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hDm y) (sq_nonneg _)
    _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h w hw r hr x hx) (by positivity)

end Means

end SeibergWitten.LargeField

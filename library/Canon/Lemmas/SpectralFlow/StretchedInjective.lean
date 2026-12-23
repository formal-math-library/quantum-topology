/-
Stretched families with an injective large part.
-/
import Canon.Lemmas.SpectralFlow.StretchedFamily

/-!
# Stretched families with an injective large part

Let `ε⁻¹ • A t + H t + ε • R` have affine `A` and `H` which are orthogonal on every vector, and let
`A t` be injective for `t ∈ [0, 1]`. The differences in `t` at `ε = 1` and `ε = 2` bound the parts,
and for small `ε` the family has no spectral flow.

## Main results

* `SpectralFlow.exists_bound_parts`: the bounds.
* `SpectralFlow.eventually_isSpectralFlow_of_injective`: no flow.
-/

open Set Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Bounds of the combinations at the stretchings `1` and `2` bound the three parts. -/
theorem exists_bound_parts
    {B L R : Module.End ℝ S} {C₁ C₂ C₃ : ℝ} (h₁ : ∀ v, ‖B v + L v‖ ≤ C₁ * ‖v‖)
    (h₂ : ∀ v, ‖(1 / 2 : ℝ) • B v + L v‖ ≤ C₂ * ‖v‖) (h₃ : ∀ v, ⟪R v, R v⟫ ≤ C₃ ^ 2 * ⟪v, v⟫) :
    ∃ C, ∀ v, ‖B v‖ ≤ C * ‖v‖ ∧ ‖L v‖ ≤ C * ‖v‖ ∧ ‖R v‖ ≤ C * ‖v‖ := by
  refine ⟨2 * (|C₁| + |C₂|) + |C₃|, fun v => ?_⟩
  have hv := norm_nonneg v
  have b₁ := (h₁ v).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) hv)
  have b₂ := (h₂ v).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) hv)
  have n₁ := mul_nonneg (abs_nonneg C₁) hv
  have n₂ := mul_nonneg (abs_nonneg C₂) hv
  have n₃ := mul_nonneg (abs_nonneg C₃) hv
  refine ⟨?_, ?_, ?_⟩
  · rw [show B v = (2 : ℝ) • ((B v + L v) - ((1 / 2 : ℝ) • B v + L v)) by module, norm_smul,
      Real.norm_two]
    nlinarith [norm_sub_le (B v + L v) ((1 / 2 : ℝ) • B v + L v)]
  · rw [show L v = (2 : ℝ) • ((1 / 2 : ℝ) • B v + L v) - (B v + L v) by module]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    nlinarith
  · have h : ‖R v‖ ≤ |C₃| * ‖v‖ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
      rw [mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact h₃ v)
    nlinarith

/-- Families of stretched operators whose parts are affine and whose first part is injective on
`[0, 1]` have no flow for small stretchings. -/
theorem eventually_isSpectralFlow_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A H : ℝ → Module.End ℝ S} {R : Module.End ℝ S} {T : ℝ → ℝ → Module.End ℝ S}
    {D : ℝ → ℝ → (V →ₗ.[ℝ] V)}
    (hA : ∀ t, A t = A 0 + t • (A 1 - A 0)) (hH : ∀ t, H t = H 0 + t • (H 1 - H 0))
    (hT : ∀ ε, ε ≠ 0 → ∀ t, T ε t = ε⁻¹ • A t + H t + ε • R)
    (hAH : ∀ t v, ⟪A t v, H t v⟫ = 0) (hbound : ∀ ε, 0 < ε → ∃ C, ∀ v,
      ‖T ε 1 v - T ε 0 v‖ ≤ C * ‖v‖)
    (hR : ∃ C : ℝ, ∀ v, ⟪R v, R v⟫ ≤ C ^ 2 * ⟪v, v⟫)
    (hreg : ∀ ε, 0 < ε → ∀ t (r : ℝ), RegularOperator (T ε t + r • R))
    (hker : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, A t v = 0 → v = 0)
    (hD : ∀ ε, 0 < ε → ∃ c : S →ₗ[ℝ] V, Function.Injective c ∧
      ∀ t μ, eigenspace (D ε t) μ = (eigenspace ((T ε t).toPMap ⊤) μ).map c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSpectralFlow (D ε) 0 1 0 := by
  obtain ⟨C₁, hC₁⟩ := hbound 1 one_pos
  obtain ⟨C₂, hC₂⟩ := hbound 2 two_pos
  obtain ⟨C₃, hC₃⟩ := hR
  simp only [hT 1 one_ne_zero, hT 2 two_ne_zero, LinearMap.add_apply, LinearMap.smul_apply]
    at hC₁ hC₂
  obtain ⟨C, hC⟩ := exists_bound_parts (B := A 1 - A 0) (L := H 1 - H 0) (R := R) (C₁ := C₁)
    (C₂ := C₂) (fun v => le_trans (le_of_eq (congrArg norm (by
      simp only [LinearMap.sub_apply]; module))) (hC₁ v))
    (fun v => le_trans (le_of_eq (congrArg norm (by
      simp only [LinearMap.sub_apply]; module))) (hC₂ v)) hC₃
  have hreg' : ∀ ε > 0, ∀ t s, RegularOperator
      (stretched (A 0) (A 1 - A 0) (H 0) (H 1 - H 0) R ε t s) := fun ε hε t s => by
    have h := hreg ε hε t ((s - 1) * ε)
    rw [hT ε hε.ne', hA t, hH t] at h
    convert h using 1
    rw [stretched]
    module
  obtain ⟨ε₀, hε₀, hflow⟩ := exists_pos_isSpectralFlow_stretched_zero (V := V)
    (fun v => (hC v).1) (fun v => (hC v).2.1) (fun v => (hC v).2.2) hreg'
    (fun t _ v => by rw [← hA t, ← hH t]; exact hAH t v)
    (fun t ht v hv _ => hker t ht v (by rwa [hA t]))
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  obtain ⟨c, hc, hcD⟩ := hD ε hε.1
  refine hflow ε hε _ c hc fun t μ => ?_
  rw [hcD t μ, hT ε hε.1.ne', hA t, hH t, stretched, one_mul]

end SpectralFlow

end

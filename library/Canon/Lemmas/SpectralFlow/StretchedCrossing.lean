/-
Stretched families with one crossing in the middle of the segment.
-/
import Canon.Lemmas.SpectralFlow.StretchedInjective

/-!
# Stretched families with one crossing

Let `A t` be affine and orthogonal to a constant `H` on every vector, and let `A t` and `H` have a
common kernel at `t = 1 / 2` only. If that kernel is spanned by two subspaces on which `A 1 - A 0`
is `k` and `-k`, then for small `ε` the operators `ε⁻¹ • A t + H + ε • R` have as flow the
difference of the two dimensions.

## Main results

* `SpectralFlow.eventually_isSpectralFlow_of_crossing`: the flow of one crossing.
-/

open Module Set Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- **One crossing.** -/
theorem eventually_isSpectralFlow_of_crossing {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A H : ℝ → Module.End ℝ S} {R : Module.End ℝ S} {T : ℝ → ℝ → Module.End ℝ S}
    {D : ℝ → ℝ → (V →ₗ.[ℝ] V)}
    (hA : ∀ t, A t = A 0 + t • (A 1 - A 0)) (hH : ∀ t, H t = H 0)
    (hT : ∀ ε, ε ≠ 0 → ∀ t, T ε t = ε⁻¹ • A t + H t + ε • R)
    (hAH : ∀ t v, ⟪A t v, H t v⟫ = 0) (hbound : ∀ ε, 0 < ε → ∃ C, ∀ v,
      ‖T ε 1 v - T ε 0 v‖ ≤ C * ‖v‖)
    (hR : ∃ C : ℝ, ∀ v, ⟪R v, R v⟫ ≤ C ^ 2 * ⟪v, v⟫)
    (hreg : ∀ ε, 0 < ε → ∀ t (r : ℝ), RegularOperator (T ε t + r • R))
    {U W : Submodule ℝ S} [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] {k : ℝ} (hk : 0 < k)
    (hU : ∀ v ∈ U, A (1 / 2) v = 0 ∧ H (1 / 2) v = 0 ∧ A 1 v - A 0 v = k • v)
    (hW : ∀ v ∈ W, A (1 / 2) v = 0 ∧ H (1 / 2) v = 0 ∧ A 1 v - A 0 v = -k • v)
    (hker : ∀ v, A (1 / 2) v = 0 → H (1 / 2) v = 0 → v ∈ U ⊔ W)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 → ∀ v, A t v = 0 → H t v = 0 → v = 0)
    (hD : ∀ ε, 0 < ε → ∃ c : S →ₗ[ℝ] V, Function.Injective c ∧
      ∀ t μ, eigenspace (D ε t) μ = (eigenspace ((T ε t).toPMap ⊤) μ).map c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSpectralFlow (D ε) 0 1 ((finrank ℝ U : ℤ) - finrank ℝ W) := by
  obtain ⟨C₁, hC₁⟩ := hbound 1 one_pos
  obtain ⟨C₂, hC₂⟩ := hbound 2 two_pos
  obtain ⟨C₃, hC₃⟩ := hR
  simp only [hT 1 one_ne_zero, hT 2 two_ne_zero, LinearMap.add_apply, LinearMap.smul_apply, hH 1]
    at hC₁ hC₂
  obtain ⟨C, hC⟩ := exists_bound_parts (B := A 1 - A 0) (L := 0) (R := R) (C₁ := C₁) (C₂ := C₂)
    (fun v => le_trans (le_of_eq (congrArg norm (by
      simp only [LinearMap.sub_apply, LinearMap.zero_apply]; module))) (hC₁ v))
    (fun v => le_trans (le_of_eq (congrArg norm (by
      simp only [LinearMap.sub_apply, LinearMap.zero_apply]; module))) (hC₂ v)) hC₃
  set P := A (1 / 2) with hP
  set B := (1 / 2 : ℝ) • (A 1 - A 0) with hB
  have hs : ∀ s : ℝ, P + s • B = A ((s + 1) / 2) := fun s => by
    rw [hP, hB, hA ((s + 1) / 2), hA (1 / 2)]
    module
  have hc : ∀ t, H t = H (1 / 2) := fun t => (hH t).trans (hH _).symm
  have hreg' : ∀ ε > 0, ∀ t s, RegularOperator (stretched P B (H (1 / 2)) 0 R ε t s) :=
    fun ε hε t s => by
      have h := hreg ε hε ((t + 1) / 2) ((s - 1) * ε)
      rw [hT ε hε.ne', ← hs, hc ((t + 1) / 2)] at h
      convert h using 1
      rw [stretched]
      module
  obtain ⟨ε₀, hε₀, hflow⟩ := exists_pos_isSpectralFlow_stretched_crossing (V := V) (C := C)
    (k := k / 2) (U := U) (W := W) (B := B)
    (fun v => by
      rw [hB, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [(hC v).1, norm_nonneg ((A 1 - A 0) v)])
    (fun v => (hC v).2.2) hreg'
    (fun s _ v => by rw [hs, ← hc ((s + 1) / 2)]; exact hAH _ v) (half_pos hk)
    (fun v hv => ⟨(hU v hv).1, (hU v hv).2.1, by
      rw [hB, LinearMap.smul_apply, LinearMap.sub_apply, (hU v hv).2.2]; module⟩)
    (fun v hv => ⟨(hW v hv).1, (hW v hv).2.1, by
      rw [hB, LinearMap.smul_apply, LinearMap.sub_apply, (hW v hv).2.2]; module⟩)
    hker
    (fun s hs' hs0 v h1 h2 => hne ((s + 1) / 2) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      (fun he => hs0 (by linarith)) v (by rwa [← hs]) (by rwa [hc]))
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  obtain ⟨c, hc', hcD⟩ := hD ε hε.1
  refine hflow ε hε _ c hc' fun t μ => ?_
  rw [hcD t μ, hT ε hε.1.ne', stretched, one_mul, smul_zero, add_zero, hs, hc t,
    show (2 * t - 1 + 1) / 2 = t by ring]

end SpectralFlow

end

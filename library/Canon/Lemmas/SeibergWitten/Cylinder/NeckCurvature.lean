/-
The curvature of a monopole on a neck, bounded by the level, for every field.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckEnergy

/-!
# The curvature of a monopole on a neck

Let the Weitzenböck remainder vanish on a set `U`, let the closed one-form `θ` have length one
there and let the perturbation be `r ⋆θ` on it.  Adding `2 r` times the curvature equation paired
with `θ` to the Weitzenböck integrand leaves on `U` minus `∑ |∇ψ|² + 2 ∑ F_k²`, whatever the
direction of the field is.  So the square of the curvature over `U` is bounded by the level and a
constant which only sees the complement of `U`, however large `U` is.

## Main results

* `SeibergWitten.weitzenbockDensity_add_sum_curvature_mul`: the integrand on the neck.
* `SeibergWitten.IsMonopole.setIntegral_curvature_sq_le`: the bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold Manifold.FrameHodge Manifold.SobolevEmbedding MeasureTheory Filter
  Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {θ : M → Fin 3 → ℝ}
  {r K Θ : ℝ} {c : Configuration he}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M] in
/-- **The combined integrand on the neck** is minus the squares of the derivative of the spinor
and of the curvature. -/
theorem weitzenbockDensity_add_sum_curvature_mul {x : M}
    (hrem : ∀ f W, ∑ k, ⟪f, spinorRemainder he u k x (f, W)⟫ = 0)
    (hη : ∀ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] = r * θ x k)
    {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (hJ : seibergWittenAt he u η x J = 0) :
    weitzenbockDensity he u x J + 2 * r * ∑ k : Fin 3,
        curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) * θ x k =
      -(∑ i, ‖spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i‖ ^ 2)
        - 2 * ∑ k : Fin 3, curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) ^ 2 := by
  rw [weitzenbockDensity_of_seibergWittenAt hJ, hrem]
  simp only [curvature_eq_of_seibergWittenAt hJ, hη, Fin.sum_univ_three]
  ring

/-- **The curvature on the neck is bounded by the level**, whatever the direction of the
field. -/
theorem IsMonopole.setIntegral_curvature_sq_le (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hU : MeasurableSet U)
    (hrem : ∀ x ∈ U, ∀ f W, ∑ k, ⟪f, spinorRemainder he u k x (f, W)⟫ = 0)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hηU : ∀ x ∈ U, ∀ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] = r * θ x k)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hK0 : 0 ≤ K) (hK : ∀ x ∉ U, ∀ k, ‖spinorRemainder he u k x‖ ≤ K)
    (hΘ : ∀ x ∉ U, ∀ k, |θ x k| ≤ Θ) (hc : IsMonopole he u η c) :
    2 * ∫ x in U, ∑ k : Fin 3, curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2)
        (k + 1) (k + 2) ^ 2 ∂frameVolume e ≤
      2 * r * (∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e)
        + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2) * (frameVolume e).real Uᶜ
        + 3 * ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  have : IsFiniteMeasure (frameVolume e) := isFiniteMeasure_frameVolume he
  obtain ⟨-, -, hF, -⟩ := memLp_configuration_fields hE hdir c
  obtain ⟨hwi, hw0⟩ := integral_weitzenbockDensity hE hdir hn c
  obtain ⟨hFi, hF0⟩ := integral_sum_curvature_mul hE hdir c hθ hθc
  set ν := frameVolume e
  set F : Fin 3 → M → ℝ := fun k x =>
    curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2)
  set C₀ := 8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2
  set Φ : M → ℝ := fun x => weitzenbockDensity he u x (c.1 x) + 2 * r * ∑ k, F k x * θ x k with hΦ
  have iΦ : Integrable Φ ν := hwi.add (hFi.const_mul _)
  have iF : Integrable (fun x => ∑ k, F k x ^ 2) ν :=
    integrable_finsetSum _ fun k _ => (hF _ _).integrable_sq
  have iη : Integrable (fun x => ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) ν :=
    integrable_finsetSum _ fun k _ => (hη k).integrable_sq
  have hΦ0 : ∫ x, Φ x ∂ν = -(2 * r * ∫ x, ∑ k : Fin 3,
      areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k ∂ν) := by
    rw [hΦ, integral_add hwi (hFi.const_mul _), hw0, integral_const_mul, hF0, zero_add]
    ring
  have hin : 2 * ∫ x in U, ∑ k, F k x ^ 2 ∂ν ≤ ∫ x in U, -Φ x ∂ν := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict (iF.const_mul 2).integrableOn iΦ.neg.integrableOn ?_
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hc] with x hx hJ
    have h := weitzenbockDensity_add_sum_curvature_mul (hrem x hx) (hηU x hx) hJ
    have h0 : 0 ≤ ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [hΦ, F]
    linarith
  have hout : ∫ x in Uᶜ, Φ x ∂ν ≤
      C₀ * ν.real Uᶜ + 3 * ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂ν := by
    refine (setIntegral_mono_ae_restrict iΦ.integrableOn
      ((integrable_const C₀).add (iη.const_mul 3)).integrableOn ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem hU.compl, ae_restrict_of_ae hc] with x hx hJ
      have h := outside_integrand_le (r := r) hn hK0 (hK x hx) (hΘ x hx) hJ
      have h0 : (0 : ℝ) ≤ (1 / 2) * ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
          (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + ‖(c.1 x).1.1‖ ^ 4 / 16 := by positivity
      simp only [hΦ, Pi.add_apply, F, C₀]
      linarith
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const C₀) (iη.const_mul 3).integrableOn, setIntegral_const,
        integral_const_mul, smul_eq_mul, mul_comm]
  have hsplit := integral_add_compl hU iΦ
  rw [integral_neg] at hin
  linarith

end SeibergWitten

end

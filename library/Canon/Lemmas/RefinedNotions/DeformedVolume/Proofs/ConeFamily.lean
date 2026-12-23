/-
Deformed hyperbolic structures whose meridian is a rotation through a small angle.
-/
import Canon.Bridge.Proofs.Hyperbolic.AnalyticSurgery
import Canon.Bridge.Proofs.Hyperbolic.Truncation

/-!
# Deformed structures with a small cone angle

A complete structure with one cusp has, for every small angle, a deformation whose meridian is the
rotation through this angle.

## Main result

* `RefinedNotions.exists_developingPair_of_isCuspCoordinates`
-/

open Set Topology
open Hyperbolic Canon.DeformedEnd
open scoped MatrixGroups

noncomputable section

namespace RefinedNotions

/-- **Deformed structures with a small cone angle**: in the frame `g'` of the cusp, in which the
meridian is the translation by one, they are developed far out by the model of parameter `α * I`. -/
theorem exists_developingPair_of_isCuspCoordinates {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {m l : S.Γ} {g : SL(2, ℂ)} {a b : ℂ}
    (hc : S.IsCuspCoordinates (fun _ : Fin 1 => m) (fun _ => l) (fun _ => g) (fun _ => a)
      fun _ => b) :
    ∃ g' : SL(2, ℂ), (∀ p : Canon.UpperHalfSpace3, (g⁻¹ • g' • p).base = a * p.base ∧
        (g⁻¹ • g' • p).height = ‖a‖ * p.height) ∧
      ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ (F : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) (T : ℂ)
        (k : SL(2, ℂ)) (t₀ : ℝ), 0 < t₀ ∧ T.im ≠ 0 ∧ ∀ p, t₀ < p.height →
          F.developingMap (g' • p) = k • endModel (b / a) T (α * Complex.I) p := by
  obtain ⟨M₀, e, H, -⟩ := hc.exists_isHoroballTruncationBy (fun _ => 2) fun _ => one_lt_two
  have ha : 0 < ‖a‖ := norm_pos_iff.2 (H.meridian_ne_zero 0)
  have hD := H.isCuspData (h' := fun _ => 2 / ‖a‖) fun _ => (mul_div_cancel₀ _ ha.ne').ge
  obtain ⟨K, ρ, U, ε, F, k, T, -, -, hε, -, -, -, -, hF, -⟩ :=
    hD.exists_deformedStructures H.isUniformizingGroup (𝕜 := ℝ) Canon.CoreCover.actsLinearly_real
  refine ⟨H.meridianFrame 0, H.base_and_height_meridianFrame 0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with α hα
  have hu : (fun _ : Fin 1 => (α * Complex.I : ℂ)) ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff, pi_norm_const]
    simpa [abs_of_pos hα.1] using hα.2
  exact ⟨F _, T _ 0, k _ 0, 2 * (2 / ‖a‖), by positivity, hF.modulus_im_ne_zero _ hu 0,
    hF.developingMap_eq _ hu 0⟩

end RefinedNotions

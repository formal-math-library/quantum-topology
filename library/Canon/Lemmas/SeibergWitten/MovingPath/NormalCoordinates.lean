/-
Solutions of the linearised equation of a holomorphic surface in all coordinates along it.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexPosition.NormalFunction

/-!
# Solutions of the linearised equation in coordinates

A vector field along a holomorphic surface solves the linearised equation if near each point it is
given by a function that solves it, in some coordinates along the surface. We show that then this is
so in all such coordinates.

## Main result

* `SeibergWitten.MovingPath.IsNormalSolutionOver.exists_isNormalFunction`
-/

open Complex EmbeddedContact Manifold Metric Set SeibergWitten.LargeField
open SeibergWitten.VortexPosition
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **Solutions of the linearised equation** are functions in all coordinates along the surface. -/
theorem IsNormalSolutionOver.exists_isNormalFunction {v : ℝ → Y → Fin 3 → ℝ} {S Z : Set (ℝ × Y)}
    {O : Set Y} {V : ℝ × Y → ℍ[ℝ]} (hV : IsNormalSolutionOver he v S O V) {K : ℝ}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he v K Z Ψ J)
    (hΨ : ∀ ζ ∈ ball (0 : ℂ) 1, Ψ (ζ, 0) ∈ S ∧ (Ψ (ζ, 0)).2 ∈ O) :
    ∃ g, IsNormalFunction he Ψ J V g := by
  have hb {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : ((ζ, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff] at hζ ⊢
    simpa [Prod.norm_def] using hζ.trans one_lt_two
  have hv (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : v (Ψ p).1 (Ψ p).2 ⬝ᵥ v (Ψ p).1 (Ψ p).2 = 1 := by
    have h1 := congrArg (boxQuaternion he Ψ p) (h.isNearlyStandard.apply_apply p hp (1, 0))
    have h2 := (boxQuaternion_injective (he := he) (h.isBox.injective_boxDeriv p hp)).ne
      (show ((1, 0) : ℂ × ℂ) ≠ 0 by simp)
    rw [map_zero] at h2
    rw [h.boxQuaternion_apply p hp, h.boxQuaternion_apply p hp, ← mul_assoc, imQ_mul_imQ_eq,
      cross_self, map_neg] at h1
    simpa [imQ_re] using congrArg (·.re) (mul_right_cancel₀ h2 (h1.trans (neg_one_mul _).symm))
  have h1 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) :
      ∃ x, boxQuaternion he Ψ (ζ, 0) x = V (Ψ (ζ, 0)) :=
    (isInvertible_boxQuaternion he (h.isBox.injective_boxDeriv _ (hb hζ))).surjective _
  choose! x hx using h1
  have key (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ (fun ζ => (x ζ).2) ζ ∧
      wirtingerBar (fun ζ => (x ζ).2) ζ = I / 2 * (fderiv ℝ J (ζ, 0) (0, (x ζ).2) (1, 0)).2 := by
    obtain ⟨K₁, Ψ₁, J₁, g₁, hp, hΨ₁, hg₁⟩ := hV _ (hΨ ζ hζ).1 (hΨ ζ hζ).2
    have hn := isOpen_ball.eventually_mem hζ
    obtain ⟨h2, h3⟩ := hg₁.fderiv_add_eq hΨ₁ h.isBox isOpen_ball hv h.contDiffOn
      h.boxQuaternion_apply (f := fun _ => 0) (η := fun ζ => (x ζ).2) (hb hζ) hp
      (.of_forall fun _ => contDiffAt_const) (hn.mono fun y hy => (hΨ y hy).1)
      (hn.mono fun y hy => ⟨(x y).1, by simpa using hx y hy⟩)
    refine ⟨h2.self_of_nhds, ?_⟩
    have h4 : HasFDerivAt (fun z => J (ζ, z)) ((fderiv ℝ J (ζ, 0)).comp (.inr ℝ ℂ ℂ)) 0 :=
      ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hb hζ))).differentiableAt
        (by simp)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right ζ 0)
    rw [fderiv_planeTerm (q := (0, _, _)) h4] at h3
    have h5 := h.apply_eq ζ ((mem_ball_zero_iff.1 hζ).trans one_lt_two)
    rw [wirtingerBar, h3]
    simp [h5]
    linear_combination fderiv ℝ (fun ζ => (x ζ).2) ζ 1 / 2 * I_sq
  exact ⟨fun ζ => (x ζ).2, fun ζ hζ => (key ζ hζ).1.contDiffWithinAt, fun ζ hζ => (key ζ hζ).2,
    fun ζ hζ => ⟨(x ζ).1, hx ζ hζ⟩⟩

end SeibergWitten.MovingPath

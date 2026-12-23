/-
The Kähler potential of a closed complex submanifold of a Hermitian vector space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.DeligneWeight.Forms.Chart
import Canon.Lemmas.Links3.Complex.LogNorm
import Canon.Lemmas.Links3.Complex.NormSq
import Canon.Lemmas.Links3.Complex.Pluriharmonic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Closed complex submanifolds are Stein

On a closed complex submanifold of a Hermitian vector space of finite dimension a quarter of the
squared norm is an exhausting plurisubharmonic function, and it is a potential of the Kähler form
restricted from the vector space.
-/

open Set Filter Topology Manifold Published3
open scoped ContDiff InnerProductSpace

noncomputable section

namespace EmbeddedKahler

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E}

/-- A Kähler embedding is complex differentiable. -/
theorem IsKahlerEmbedding.mdifferentiable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    (hι : IsKahlerEmbedding (d := d) ι) : MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ι := fun x => by
  have h : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x :=
    hι.1.contMDiff.mdifferentiableAt (by simp)
  have hf : differentialAt ι x = fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) x ι)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) := by
    refine h.mfderiv.trans ?_
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hd := h.differentiableWithinAt_writtenInExtChartAt
  rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd
  have hc := hι.2.2 x
  rw [hf] at hc
  rw [mdifferentiableAt_iff]
  exact ⟨h.continuousAt, (FurtherNotions.DeligneWeight.differentiableAt_of_fderiv_smul hd
    hc).differentiableWithinAt⟩

/-- **A closed Kähler submanifold is a Stein manifold with an exact Kähler form.**  The function
`ψ = ‖ι‖² / 4` is exhausting, and the form restricted from the Hermitian space is `ddᶜψ`, so that
`ψ` is strictly plurisubharmonic. -/
theorem IsKahlerEmbedding.tendsto_potential_and_ddc_eq [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    (hι : @IsKahlerEmbedding E _ _ d M _ _ ι) :
    Tendsto (fun x => ‖ι x‖ ^ 2 / 4) (cocompact M) atTop ∧ ∀ (x : M) (v w : Fin d → ℂ),
      ddc (Fin d → ℂ) (fun x => ‖ι x‖ ^ 2 / 4) x ![v, w] = inducedForm ι x v w := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  constructor
  · have h : IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
    exact ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_norm_cocompact_atTop.comp h.tendsto_cocompact)).atTop_div_const (by norm_num)
  intro x v w
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (𝕜 := ℂ) (E := E) (F := Fin (Module.finrank ℂ E) → ℂ) (by simp)
  have h₁ : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (Module.finrank ℂ E) → ℂ) ω (L ∘ ι) :=
    contMDiffOn_univ.1 (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
      fun y _ => ((L.mdifferentiable _).comp y (hι.mdifferentiable y)).mdifferentiableWithinAt)
  have h₂ : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ω ι x := by
    have := L.symm.contDiff.contMDiff.contMDiffAt.comp x (h₁ x)
    simpa [Function.comp_def] using this
  have h₃ : (fun x => ‖ι x‖ ^ 2 / 4) = ((4 : ℝ)⁻¹ • fun z : E => ‖z‖ ^ 2) ∘ ι :=
    funext fun y => div_eq_inv_mul _ _
  have h₄ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ((4 : ℝ)⁻¹ • fun z : E => ‖z‖ ^ 2) (ι x) :=
    (ContDiff.const_smul (4 : ℝ)⁻¹ (contDiff_norm_sq ℝ (E := E))).contDiffAt.contMDiffAt
  rw [h₃]
  refine (congrArg (· ![v, w]) (ComplexForm.ddc_comp h₂ h₄)).trans ?_
  rw [ComplexForm.ddc_smul]
  refine Eq.trans (congrArg ((4 : ℝ)⁻¹ * ·) (Eq.trans (congrArg (ddc E _ (ι x)) ?_)
    (ComplexForm.ddc_norm_sq (ι x) (differentialAt ι x v) (differentialAt ι x w))))
    (inv_mul_cancel_left₀ four_ne_zero _)
  exact funext fun i => by fin_cases i <;> rfl

end EmbeddedKahler

end

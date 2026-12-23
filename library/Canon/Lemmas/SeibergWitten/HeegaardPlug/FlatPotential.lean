/-
The one-form of an exact field in a flat ball about a zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The one-form in a flat ball

Two one-forms with the same differential differ on a convex chart by the differential of a function.
In a flat ball about a zero of an exact field we know the differential of the one-form.

## Main results

* `SeibergWitten.HeegaardPlug.IsSmoothChart.exists_potential`: one-forms on a convex chart.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.exists_potential`: the one-form in a flat ball.
-/

open Complex Manifold Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Two one-forms with the same differential** differ on a convex chart by the differential of a
function. -/
theorem IsSmoothChart.exists_potential {E E' H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {f : OpenPartialHomeomorph E M}
    (hf : IsSmoothChart 𝓘(ℝ, E) I' f) (hc : Convex ℝ f.source)
    {η : (x : M) → TangentSpace I' x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm I' η)
    {β : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hβ : ContDiff ℝ ∞ β)
    (h : ∀ p ∈ f.source, ∀ a b : E,
      extDeriv I' η (f p) ![mfderiv 𝓘(ℝ, E) I' f p a, mfderiv 𝓘(ℝ, E) I' f p b] =
        extDeriv 𝓘(ℝ, E) β p ![a, b]) :
    ∃ ψ : E → ℝ, ContDiffOn ℝ ∞ ψ f.source ∧ ∀ p ∈ f.source, ∀ v : E,
      η (f p) (fun _ => mfderiv 𝓘(ℝ, E) I' f p v) = fderiv ℝ ψ p v + β p fun _ => v := by
  let α (p : E) : E [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, E) I' f η p
  have hα (p) (hp : p ∈ f.source) : ContDiffAt ℝ ∞ α p := by
    have h1 := contDiffWithinAt_formInChart_pullback (hf.eventually_contMDiffAt hp)
      (hη.contDiffWithinAt (f p))
    rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id] at h1
    exact h1
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
  have hL (a : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) : L a v = a ![v] :=
    congrArg a (funext fun i => by fin_cases i; rfl)
  let l (p : E) : E →L[ℝ] ℝ := L (α p - β p)
  have hl (p) (hp : p ∈ f.source) : ContDiffAt ℝ ∞ l p :=
    L.contDiff.contDiffAt.comp p ((hα p hp).sub hβ.contDiffAt)
  have hd (p) (hp : p ∈ f.source) (a b : E) : fderiv ℝ l p a b =
      fderiv ℝ (fun y => α y ![b]) p a - fderiv ℝ (fun y => β y ![b]) p a := by
    have h1 := ((hl p hp).differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const b p)
    have h2 {γ : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hγ : ContDiffAt ℝ ∞ γ p) :
        DifferentiableAt ℝ (fun y => γ y ![b]) p :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ ![b]).differentiableAt.comp p
        (hγ.differentiableAt (by simp))
    have h3 := (h2 (hα p hp)).hasFDerivAt.sub (h2 hβ.contDiffAt).hasFDerivAt
    have h4 := h1.unique (h3.congr_of_eventuallyEq (.of_forall fun y => hL (α y - β y) b))
    simpa using congrArg (fun A => A a) h4
  have hl' : DifferentiableOn ℝ l f.source := fun p hp =>
    ((hl p hp).differentiableAt (by simp)).differentiableWithinAt
  obtain ⟨ψ, hψ⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric f.open_source hl'
    fun p hp a b => by
      have h1 := h p hp a b
      rw [extDeriv_oneForm_apply (hβ.differentiable (by simp) p)] at h1
      have h2 := extDeriv_oneForm_apply ((hα p hp).differentiableAt (by simp)) a b
      have h3 := extDeriv_pullback_apply (I := 𝓘(ℝ, E)) (hf.eventually_contMDiffAt hp)
        ((hη.contDiffWithinAt (f p)).differentiableWithinAt (by simp))
      have h4 : extDeriv 𝓘(ℝ, E) α p ![a, b] =
          extDeriv I' η (f p) ![mfderiv 𝓘(ℝ, E) I' f p a, mfderiv 𝓘(ℝ, E) I' f p b] := by
        refine (congrArg (fun A => A ![a, b]) h3).trans ?_
        refine congrArg (extDeriv I' η (f p)) (funext fun i => ?_)
        fin_cases i <;> rfl
      rw [hd p hp, hd p hp]
      linarith
  refine ⟨ψ, (contDiffOn_infty_iff_fderiv_of_isOpen f.open_source).2
    ⟨fun p hp => (hψ p hp).differentiableAt.differentiableWithinAt, fun p hp =>
      (hl p hp).contDiffWithinAt.congr (fun q hq => (hψ q hq).fderiv) (hψ p hp).fderiv⟩,
    fun p hp v => ?_⟩
  rw [(hψ p hp).fderiv]
  exact (sub_add_cancel _ _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A flat ball is convex. -/
theorem ExactField.IsFlatZero.convex_source {F : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) : Convex ℝ f.source := by
  have h1 := (convexOn_norm (E := ℂ) convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have h2 := (h1.comp_linearMap (.fst ℝ ℂ ℝ)).add
    ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (.snd ℝ ℂ ℝ))
  rw [hf.source_eq]
  simpa using h2.convex_lt 1

/-- In a flat ball the one-form is the sum of a differential and the one-form of a linear zero. -/
theorem ExactField.IsFlatZero.exists_potential {F : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) :
    ∃ ψ : ℂ × ℝ → ℝ, ContDiffOn ℝ ∞ ψ f.source ∧ ∀ p ∈ f.source, ∀ v : ℂ × ℝ,
      F.form (f p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v) =
        fderiv ℝ ψ p v - σ * ρ ^ 2 / 2 * (p.2 * (conj p.1 * v.1).im) := by
  let x : ℂ × ℝ →L[ℝ] ℝ := reCLM ∘L .fst ℝ ℂ ℝ
  let y : ℂ × ℝ →L[ℝ] ℝ := imCLM ∘L .fst ℝ ℂ ℝ
  let z : ℂ × ℝ →L[ℝ] ℝ := .snd ℝ ℂ ℝ
  let β (p : ℂ × ℝ) : (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ
    (0 : Fin 1) ((-(σ * ρ ^ 2 / 2) * z p) • (x p • y - y p • x))
  have h1 : ContDiff ℝ ∞ β := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℝ)
    (F := ℝ) (0 : Fin 1)).contDiff.comp ((contDiff_const.mul z.contDiff).smul
      ((x.contDiff.smul contDiff_const).sub (y.contDiff.smul contDiff_const)))
  have h2 (p v : ℂ × ℝ) : β p ![v] = -(σ * ρ ^ 2 / 2) * (z p * (x p * y v - y p * x v)) :=
    mul_assoc _ _ _
  obtain ⟨ψ, hψ, h3⟩ := hf.isSmoothChart.exists_potential hf.convex_source F.isSmoothForm h1
    fun p hp a b => by
    have h4 (v a : ℂ × ℝ) : fderiv ℝ (fun p => β p ![v]) p a = -(σ * ρ ^ 2 / 2) *
        (z a * (x p * y v - y p * x v) + z p * (x a * y v - y a * x v)) := by
      have h5 := ((z.hasFDerivAt (x := p)).mul ((x.hasFDerivAt.mul_const (y v)).sub
        (y.hasFDerivAt.mul_const (x v)))).const_mul (-(σ * ρ ^ 2 / 2))
      refine (congrArg (· a) (h5.congr_of_eventuallyEq (.of_forall (h2 · v))).fderiv).trans ?_
      simp
      ring
    rw [extDeriv_oneForm_apply (h1.differentiable (by simp) p), h4, h4, hf.mfderiv_apply p hp,
      hf.mfderiv_apply p hp]
    refine (F.extDeriv_apply _ _ _).trans ?_
    rw [hf.field_apply p hp, cross_apply]
    simp [Fin.sum_univ_three, dotProduct, x, y, z]
    ring
  refine ⟨ψ, hψ, fun p hp v => (h3 p hp v).trans ?_⟩
  have h4 : β p (fun _ => v) = β p ![v] := congrArg (β p) (funext fun i => by fin_cases i; rfl)
  rw [h4, h2]
  simp [x, y, z]
  ring

end SeibergWitten.HeegaardPlug

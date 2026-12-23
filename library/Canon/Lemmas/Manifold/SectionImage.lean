/-
The image of a section with transverse zeros under a bundle map.
-/
import Canon.Lemmas.Manifold.SectionSheets
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Images of sections with transverse zeros

A map of vector bundles that is surjective on a fibre takes a section with a transverse zero there
to a section with a transverse zero.

## Main results

* `Manifold.surjective_sumDeriv_clm_section`: the image has a transverse zero.
-/

open Bundle ContinuousLinearMap Filter Function Topology
open scoped ContDiff Manifold

namespace Manifold

variable {F₁ F₂ EB : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V₁ V₂ : B → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ b, AddCommGroup (V₁ b)] [∀ b, Module ℝ (V₁ b)] [∀ b, TopologicalSpace (V₁ b)]
  [∀ b, AddCommGroup (V₂ b)] [∀ b, Module ℝ (V₂ b)] [∀ b, TopologicalSpace (V₂ b)]
  [∀ b, IsTopologicalAddGroup (V₂ b)] [∀ b, ContinuousSMul ℝ (V₂ b)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]

/-- A map of vector bundles that is surjective on a fibre takes a transverse zero of a section there
to a transverse zero. -/
theorem surjective_sumDeriv_clm_section {φ : ∀ b, V₁ b →L[ℝ] V₂ b} {s : ∀ b, V₁ b} {b : B}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) (fun x =>
      TotalSpace.mk' (F₁ →L[ℝ] F₂) (E := fun x => V₁ x →L[ℝ] V₂ x) x (φ x)) b)
    (hφ' : Surjective (φ b)) (h0 : s b = 0)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₁)) (fun x => (⟨x, s x⟩ : TotalSpace F₁ V₁)) b)
    (ht : Surjective (sumDeriv IB IB (IB.prod 𝓘(ℝ, F₁))
      (fun x => (⟨x, s x⟩ : TotalSpace F₁ V₁)) (fun x => ⟨x, 0⟩) b b)) :
    Surjective (sumDeriv IB IB (IB.prod 𝓘(ℝ, F₂))
      (fun x => (⟨x, φ x (s x)⟩ : TotalSpace F₂ V₂)) (fun x => ⟨x, 0⟩) b b) := by
  set e₁ := trivializationAt F₁ V₁ b with he₁
  set e₂ := trivializationAt F₂ V₂ b with he₂
  have hb₁ : b ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have hb₂ : b ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  let L : B → F₁ →L[ℝ] F₂ := fun x => inCoordinates F₁ V₁ F₂ V₂ b x b x (φ x)
  have hL : HasMFDerivAt IB 𝓘(ℝ, F₁ →L[ℝ] F₂) L b (mfderiv IB 𝓘(ℝ, F₁ →L[ℝ] F₂) L b) :=
    ((mdifferentiableAt_hom_bundle _).1 hφ).2.hasMFDerivAt
  obtain ⟨a, ha⟩ : ∃ a : EB →L[ℝ] F₁, HasMFDerivAt IB 𝓘(ℝ, F₁) (fun x => (e₁ ⟨x, s x⟩).2) b a :=
    ⟨_, ((mdifferentiableAt_section IB s).1 hs).hasMFDerivAt⟩
  have hsa : Surjective a := (surjective_sumDeriv_section_iff ha).1 ht
  have hsb : (e₁ ⟨b, s b⟩).2 = 0 := by
    rw [h0]
    exact (e₁.linear ℝ hb₁).map_zero
  have h1 : HasMFDerivAt IB 𝓘(ℝ, F₂) (fun x => (e₂ ⟨x, φ x (s x)⟩).2) b ((L b).comp a) := by
    have h2 : HasMFDerivAt IB 𝓘(ℝ, (F₁ →L[ℝ] F₂) × F₁) (fun x => (L x, (e₁ ⟨x, s x⟩).2)) b
        ((mfderiv IB 𝓘(ℝ, F₁ →L[ℝ] F₂) L b).prod a) := ⟨hL.1.prodMk ha.1, hL.2.prodMk ha.2⟩
    obtain ⟨D, hD, hD'⟩ : ∃ D : (F₁ →L[ℝ] F₂) × F₁ →L[ℝ] F₂,
        HasFDerivAt (fun p : (F₁ →L[ℝ] F₂) × F₁ => p.1 p.2) D (L b, (e₁ ⟨b, s b⟩).2) ∧
          ∀ q, D q = L b q.2 :=
      ⟨_, isBoundedBilinearMap_apply.hasFDerivAt _, fun q => by simp [hsb]⟩
    refine ((hD.hasMFDerivAt.comp b h2).congr_of_eventuallyEq ?_).congr_mfderiv
      (ContinuousLinearMap.ext fun v => hD' _)
    filter_upwards [e₁.open_baseSet.mem_nhds hb₁, e₂.open_baseSet.mem_nhds hb₂] with x hx₁ hx₂
    simp only [L, comp_apply]
    rw [inCoordinates_eq hx₁ hx₂]
    refine (congrArg (fun v => (e₂ ⟨x, φ x v⟩).2) (e₁.symm_apply_apply_mk hx₁ (s x)).symm).trans ?_
    simp [← he₁, ← he₂]
  refine (surjective_sumDeriv_section_iff h1).2 (Surjective.comp (g := L b) (f := a) ?_ hsa)
  simp only [L]
  rw [inCoordinates_eq hb₁ hb₂]
  exact (e₂.continuousLinearEquivAt ℝ b hb₂).surjective.comp
    (hφ'.comp (e₁.continuousLinearEquivAt ℝ b hb₁).symm.surjective)

end Manifold

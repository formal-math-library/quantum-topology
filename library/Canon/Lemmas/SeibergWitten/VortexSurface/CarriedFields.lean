/-
Explicit approximate solutions in common coordinates.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.HarmonicForm

/-!
# Explicit approximate solutions in common coordinates

The explicit approximate solutions of the Seiberg-Witten equations at a point depend only on the
fields near this point. If open sets of two manifolds are identified such that the frames and the
fields there agree and do not depend on the time, then these solutions agree at all times.

## Main results

* `SeibergWitten.VortexSurface.harmonicForm_eq_of_isFrameIdentification`: the form of a vacuum.
* `SeibergWitten.VortexSurface.vortexForm_eq_of_isFrameIdentification`: the form of a vortex.
* `SeibergWitten.VortexSurface.strengthForm_eq_of_isFrameIdentification`: the form for the length of
  the perturbation.
-/

open Filter Manifold SeibergWitten.Cylinder
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}
  {j : OpenPartialHomeomorph Y' Y} {t t' : ℝ} {y : Y'} {v : ℝ → Y → Fin 3 → ℝ}
  {v' : ℝ → Y' → Fin 3 → ℝ}

/-- Derivatives along frames that are identified, also of functions without derivative. -/
private theorem frameDeriv_comp_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hj : IsFrameIdentification e' e j) (hy : y ∈ j.source) (k : Fin 3) (f : Y → W) :
    frameDeriv e' k (fun z => f (j z)) y = frameDeriv e k f (j y) := by
  by_cases hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) f (j y)
  · exact hj.frameDeriv_comp hy k hf
  · have h1 : ¬ MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (fun z => f (j z)) y := fun h => hf <| by
      have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (fun z => f (j z)) (j.symm (j y)) := by
        rwa [j.left_inv hy]
      refine (h2.comp (j y) (hj.mdifferentiableAt_symm hy)).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds (j.map_source hy)] with z hz
      rw [Function.comp_apply, j.right_inv hz]
    rw [frameDeriv, frameDeriv, mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt h1]
    rfl

/-- Functions that do not depend on the time. -/
private theorem deriv_eq_of_forall {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f f' : ℝ → W} (h : ∀ s s', f' s' = f s) : deriv f' t' = deriv f t := by
  have h1 : f' = fun _ => f 0 := funext (h 0)
  have h2 : f = fun _ => f' 0 := funext fun s => (h s 0).symm
  rw [congrArg (deriv · t') h1, congrArg (deriv · t) h2, deriv_const, deriv_const]

/-- Gradients of functions in common coordinates. -/
private theorem pathGradient_comp_eq (hj : IsFrameIdentification e' e j) (hy : y ∈ j.source)
    {f : ℝ → Y → ℝ} {f' : ℝ → Y' → ℝ}
    (h : ∀ᶠ z in 𝓝 y, ∀ s s', f' s' z = f s (j z)) :
    pathGradient e' f' t' y = pathGradient e f t (j y) := by
  have h1 : deriv (fun s => f' s y) t' = deriv (fun s => f s (j y)) t :=
    deriv_eq_of_forall h.self_of_nhds
  have h2 (k : Fin 3) : frameDeriv e' k (f' t') y = frameDeriv e k (f t) (j y) := by
    have h3 : f' t' =ᶠ[𝓝 y] fun z => f t (j z) := h.mono fun z hz => hz t t'
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e' k y)) h3.mfderiv_eq).trans
      (frameDeriv_comp_eq hj hy k (f t))
  simp only [pathGradient, pathDeriv, h1, h2]

/-- **The form for the length of the perturbation** in common coordinates. -/
theorem strengthForm_eq_of_isFrameIdentification (hj : IsFrameIdentification e' e j)
    (hy : y ∈ j.source) {μ : ℝ → Y → ℝ} {μ' : ℝ → Y' → ℝ} (hv : v' t' y = v t (j y))
    (h : ∀ᶠ z in 𝓝 y, ∀ s s', μ' s' z = μ s (j z)) :
    strengthForm e' v' μ' t' y = strengthForm e v μ t (j y) := by
  rw [strengthForm, strengthForm, hv, pathGradient_comp_eq (f := fun s z => Real.log (μ s z)) hj hy
    (h.mono fun z hz s s' => congrArg Real.log (hz s s'))]

variable [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y']
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}
  (hj : IsFrameIdentification e' e j) (hy : y ∈ j.source)
  (hdir : ∀ y ∈ j.source, direction he' u' y = direction he u (j y))
  {σ : ℝ → Y → ℍ[ℝ]} {σ' : ℝ → Y' → ℍ[ℝ]}
  (h : ∀ᶠ z in 𝓝 y, ∀ s s', σ' s' z = σ s (j z))
include hj hy hdir h

/-- The Dirac operator in common coordinates. -/
private theorem pathDirac_comp_eq {P : ℝ → Y → ℍ[ℝ]} {P' : ℝ → Y' → ℍ[ℝ]}
    (hP : P' t' y = P t (j y)) : pathDirac he' u' P' σ' t' y = pathDirac he u P σ t (j y) := by
  have hS (i k l : Fin 3) : structureFunction he' i k l y = structureFunction he i k l (j y) :=
    hj.structureFunction_eq (he := he) (he' := he') hy i k l
  have hspin (i : Fin 3) : spinCoeff he' i y = spinCoeff he i (j y) := by
    simp only [spinCoeff, frameLeviCivitaCoeff, hS]
    rfl
  have hd (i : Fin 3) : frameDeriv e' i (fun y => imQ (direction he' u' y)) y =
      frameDeriv e i (fun y => imQ (direction he u y)) (j y) := by
    have h1 : (fun y => imQ (direction he' u' y)) =ᶠ[𝓝 y] fun z => imQ (direction he u (j z)) := by
      filter_upwards [j.open_source.mem_nhds hy] with z hz
      rw [hdir z hz]
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e' i y)) h1.mfderiv_eq).trans
      (frameDeriv_comp_eq hj hy i fun y => imQ (direction he u y))
  have h1 : deriv (fun s => σ' s y) t' = deriv (fun s => σ s (j y)) t :=
    deriv_eq_of_forall h.self_of_nhds
  have h2 (i : Fin 3) : frameDeriv e' i (σ' t') y = frameDeriv e i (σ t) (j y) := by
    have h3 : σ' t' =ᶠ[𝓝 y] fun z => σ t (j z) := h.mono fun z hz => hz t t'
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e' i y)) h3.mfderiv_eq).trans
      (frameDeriv_comp_eq hj hy i (σ t))
  have h3 : σ' t' y = σ t (j y) := h.self_of_nhds t t'
  simp only [pathDirac, dirac, SeibergWitten.spinorDeriv, hspin, hd, hdir y hy, h1, h2, h3, hP]

/-- **The form of a vacuum** in common coordinates. -/
theorem harmonicForm_eq_of_isFrameIdentification :
    harmonicForm he' u' σ' t' y = harmonicForm he u σ t (j y) := by
  have h1 : σ' t' y = σ t (j y) := h.self_of_nhds t t'
  rw [harmonicForm, harmonicForm, pathDirac_comp_eq (P := 0) (P' := 0) hj hy hdir h rfl, hdir y hy,
    h1]

/-- **The form of a vortex** in common coordinates. -/
theorem vortexForm_eq_of_isFrameIdentification {P : ℝ → Y → ℍ[ℝ]} {P' : ℝ → Y' → ℍ[ℝ]}
    (hv : v' t' y = v t (j y)) (hP : P' t' y = P t (j y)) (g : ℂ → ℝ) (ρ : ℝ) :
    vortexForm he' u' v' g ρ P' σ' t' y = vortexForm he u v g ρ P σ t (j y) := by
  have h1 : σ' t' y = σ t (j y) := h.self_of_nhds t t'
  rw [vortexForm, vortexForm, pathDirac_comp_eq hj hy hdir h hP, hdir y hy, hP, hv, h1,
    pathGradient_comp_eq (f := fun s z => g (ρ * ‖σ s z‖ : ℝ)) hj hy
      (h.mono fun z hz s s' => by rw [hz s s'])]

end SeibergWitten.VortexSurface

/-
The linearised equations on a manifold covered by three-space.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Cover
import Canon.SeibergWitten.LinearizationSymbol

/-!
# The linearised equations along the cover

At a point of a manifold covered like the solid torus the linearised equations in a descended
frame are those at any lift in the frame upstairs, as the equations themselves are.

## Main results

* `SeibergWitten.SolidTorus.IsSolidTorusCover.linearizationSymbol_cover`: the expression.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.SolidTorus.IsSolidTorusCover

variable {ℓ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Φ : (Fin 3 → ℝ) → M}
  {X : Fin 3 → (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
  {u : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y}
  {hXf : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ X univ}
  {he : IsLocalFrameOn I E ∞ (fun i => coverField I Φ (X i)) univ}

/-- **The linearised operator at a point** of the manifold is that at any lift. -/
theorem linearizationSymbol_cover (hΦ : IsSolidTorusCover I ℓ Φ)
    (hX : ∀ i, Periodic (fun y => (X i y : Fin 3 → ℝ)) (Pi.single 0 ℓ))
    {w : (x : M) → TangentSpace I x}
    (hw : ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧ ∀ x, w x ≠ 0)
    (hdir : ∀ z, direction he w (Φ z) = direction hXf u z) (y : Fin 3 → ℝ) (ψ : ℍ[ℝ])
    (a : Fin 3 → ℝ) (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he w (Φ y) ψ a J = linearizationSymbol hXf u y ψ a J := by
  have hS := hΦ.structureFunction_cover hX (hXf := hXf) (he := he) y
  have hspin : ∀ i, spinCoeff he i (Φ y) = spinCoeff hXf i y := fun i => by
    simp only [spinCoeff, frameLeviCivitaCoeff, hS]
    rfl
  have hw' := contMDiff_direction he w hw.1 hw.2
  have hdI : ∀ i, frameDeriv (fun i => coverField I Φ (X i)) i
      (fun x => imQ (direction he w x)) (Φ y) =
      frameDeriv X i (fun z => imQ (direction hXf u z)) y := fun i => by
    have hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun x => imQ (direction he w x)) (Φ y) :=
      (imQCLM.contMDiff.comp hw').mdifferentiableAt (by simp)
    rw [← hΦ.frameDeriv_comp hX hg i]
    exact congrArg (frameDeriv X i · y) (funext fun z => congrArg imQ (hdir z))
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_) <;>
    simp only [linearizationSymbol, linearizationSpinor, linearizationForm, linearizationFunction,
      dirac, spinorDeriv, hS, hspin, hdI, hdir,
    hΦ.frameDivergence_cover hX (hXf := hXf) (he := he) y]

end SeibergWitten.SolidTorus.IsSolidTorusCover

end

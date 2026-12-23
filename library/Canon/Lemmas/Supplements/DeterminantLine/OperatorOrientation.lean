/-
The orientations of an operator are those of its determinant line.
-/
import Canon.Lemmas.Supplements.DeterminantLine.FramingRay
import Canon.MonopoleFloer.Orientation.DeterminantLine

/-!
# Orientations of an operator and of its determinant line

`Supplements.OperatorOrientation` consists of the framings of an operator up to relative sign one.
They are the two orientations of the line `det (ker D) ⊗ (det (coker D))^*`.

* `Supplements.OperatorOrientation.exists_equiv_ray_isInducedBy`
-/

open Module
open scoped TensorProduct
open Supplements.DeterminantLine (kernel image IsInducedBy)
open SingularInstanton (Border)

noncomputable section

namespace Supplements.OperatorOrientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- **The orientations of an operator are the two rays of its determinant line**
`det (ker D) ⊗ (det (coker D))^*`: the orientation that a framing gives is the one that it induces
on the line, through the exact sequence `0 → ker D → W → ℝᵐ → coker D → 0` of the solutions `W` of
the equation extended by the framing. -/
theorem exists_equiv_ray_isInducedBy (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h0 : (fun _ => 0) ∈ Q0) {f₀ : Border U T}
    (hf₀ : f₀.IsFraming D U0 T0 Q0) :
    ∃ e : OperatorOrientation D U0 T0 Q0 ≃
        Ray ℝ (⋀[ℝ]^(finrank ℝ (kernel hD)) (kernel hD) ⊗[ℝ]
          Dual ℝ (⋀[ℝ]^(finrank ℝ (T0 ⧸ image hD T0)) (T0 ⧸ image hD T0))),
      ∀ {f : Border U T} (hf : f.IsFraming D U0 T0 Q0), IsInducedBy f (e (ofFraming hf)) := by
  obtain ⟨e, he⟩ := DeterminantLine.exists_equiv_isInducedBy hD T0 hQ h0 hf₀
  exact ⟨e, fun hf => (he ⟨_, hf⟩ _).2 rfl⟩

end Supplements.OperatorOrientation

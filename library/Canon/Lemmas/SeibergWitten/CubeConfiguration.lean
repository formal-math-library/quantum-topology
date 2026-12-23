/-
Constant Seiberg-Witten configurations on the flat cube.
-/
import Canon.Lemmas.Manifold.CubeFrame
import Canon.SeibergWitten.Monopole

/-!
# Constant configurations on the flat cube

The flat cube `Manifold.cubeFrame` has finite volume, so constant functions are square integrable
and a constant pair of a spinor and a one-form is a Seiberg-Witten configuration of class `L²_1`,
with vanishing weak derivatives: `SeibergWitten.cubeConfiguration ψ₀ a₀`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

/-- The constant configuration on the flat cube with spinor `ψ₀` and one-form with components
`a₀` in the frame: the class of the constant jet with value `(ψ₀, a₀)` and derivatives `0`. -/
def cubeConfiguration (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ) : Configuration isLocalFrameOn_cubeFrame :=
  ⟨(memLp_const (μ := frameVolume cubeFrame) (p := 2)
      (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)))).toLp _, by
    intro i
    refine (isWeakFrameDeriv_cubeFrame_const ((ψ₀, a₀) : ℍ[ℝ] × (Fin 3 → ℝ)) i).congr ?_ ?_
    · filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := frameVolume cubeFrame) (p := 2)
        (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))))] with x hx
      rw [hx]
    · filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := frameVolume cubeFrame) (p := 2)
        (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))))] with x hx
      rw [hx]
      rfl⟩

/-- The constant configuration takes its constant value almost everywhere. -/
theorem cubeConfiguration_ae (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ) :
    ∀ᵐ x ∂frameVolume cubeFrame, (cubeConfiguration ψ₀ a₀).1 x = ((ψ₀, a₀), 0) :=
  MemLp.coeFn_toLp (memLp_const (μ := frameVolume cubeFrame) (p := 2)
    (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))))

/-- The zero configuration vanishes almost everywhere. -/
theorem zero_configuration_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [MeasurableSpace M]
    [BorelSpace M] {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) :
    ∀ᵐ x ∂frameVolume e, (0 : Configuration he).1 x = 0 :=
  Lp.coeFn_zero _ _ _

end SeibergWitten

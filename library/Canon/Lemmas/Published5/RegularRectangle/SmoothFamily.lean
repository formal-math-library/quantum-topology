/-
Smooth families of almost complex structures over the rectangles.
-/
import Canon.Published5.HolomorphicRectangle

/-!
# Smooth families over the rectangles

## Main definitions

* `Published5.IsSmoothOverRectangles`: the smooth families of endomorphisms over the rectangles.

## Main results

* `Published5.isSmoothOverRectangles_of_contDiffOn`: smooth families of linear maps.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

namespace Published5

variable {d : ℕ}

/-- The family `J` is smooth over the rectangles with heights in `H`: on the closed disks without
the four vertices. -/
abbrev IsSmoothOverRectangles {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (H : Set ℝ)
    (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    (fun a : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
      (⟨a.2.1, J a.1.1 a.1.2 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
    ({a | a.1 ∈ H ∧ ‖a.2‖ ≤ 1 ∧
      a.2 ∉ ({-Complex.I, -1, fourthVertex a.1, Complex.I} : Set ℂ)} ×ˢ univ)

/-- Linear maps that depend smoothly on the height and the point of the disk. -/
theorem isSmoothOverRectangles_of_contDiffOn {H : Set ℝ}
    {K : ℝ → ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => K a.1 a.2) {a | a.1 ∈ H ∧ ‖a.2‖ ≤ 1 ∧
      a.2 ∉ ({-Complex.I, -1, fourthVertex a.1, Complex.I} : Set ℂ)}) :
    IsSmoothOverRectangles (X := Fin d → ℂ) H fun k z _ => K k z := by
  intro b hb
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨((Bundle.contMDiff_proj _).comp contMDiff_snd).contMDiffAt.contMDiffWithinAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact ((hK.contMDiffOn b.1 hb.1).comp b contMDiffWithinAt_fst fun a ha => ha.1).clm_apply
    ((contMDiff_snd_tangentBundle_modelSpace (Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)).comp
      contMDiff_snd).contMDiffAt.contMDiffWithinAt

end Published5

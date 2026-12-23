import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.WedgePairing
import Canon.Lemmas.Links3.LieGroup.MaurerCartan
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan

/-!
# The Maurer–Cartan form of a change of frame

`Manifold3.KKT.maurerCartan` and `Manifold3.KKT.cubeTraceForm` are the forms `g⁻¹ dg` and
`tr (g⁻¹ dg)³` of a map `g` of a three-manifold to the endomorphisms of three-space.  For a map to
the invertible ones they are the official forms of the map to this Lie group.

## Main results

* `Published3.Links.MaurerCartanFrame.maurerCartan_eq_pullbackMaurerCartan`
* `Published3.Links.MaurerCartanFrame.cubeTraceForm_eq_traceCubeForm`
-/

open scoped Manifold ContDiff
open Manifold3.KKT

namespace Published3.Links.MaurerCartanFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A map to the invertible endomorphisms is differentiable if it is so as a map to the
endomorphisms. -/
theorem mdifferentiableAt_of_val {g : M → EndThreeˣ} {x : M}
    (h : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) (fun y => (g y : EndThree)) x) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g x := by
  rw [mdifferentiableAt_iff] at h ⊢
  exact ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.2 h.1, h.2⟩

/-- **The one-form `g⁻¹ dg`.** -/
theorem maurerCartan_eq_pullbackMaurerCartan (g : M → EndThreeˣ) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    maurerCartan (fun y => (g y : EndThree)) x v =
      pullbackMaurerCartan (𝓡 3) 𝓘(ℝ, EndThree) g x ![v] := by
  by_cases hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EndThree) g x
  · rw [maurerCartan_apply, pullbackMaurerCartan_units_apply hg, Ring.inverse_unit]
  · have h1 : pullbackMaurerCartan (𝓡 3) 𝓘(ℝ, EndThree) g x ![v] = 0 := by
      show (mfderiv 𝓘(ℝ, EndThree) 𝓘(ℝ, EndThree) (fun h : EndThreeˣ => (g x)⁻¹ * h) (g x)
        (mfderiv (𝓡 3) 𝓘(ℝ, EndThree) g x v) : EndThree) = 0
      rw [mfderiv_zero_of_not_mdifferentiableAt hg]
      exact map_zero _
    have h2 : mvfderiv (𝓡 3) (fun y => (g y : EndThree)) x = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt fun h => hg (mdifferentiableAt_of_val h)
    rw [h1, maurerCartan_apply, h2]
    exact mul_zero _

/-- **The three-form `tr (g⁻¹ dg)³`.** -/
theorem cubeTraceForm_eq_traceCubeForm (g : M → EndThreeˣ) (x : M) :
    cubeTraceForm (fun y => (g y : EndThree)) x = traceCubeForm (𝓡 3) traceThree g x := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have h := traceCubeForm_apply traceThree g x (v 0) (v 1) (v 2)
  rw [← hv] at h
  rw [h, cubeTraceForm_apply, Gauge.AxelrodSinger.sum_perm_three]
  simp only [maurerCartan_eq_pullbackMaurerCartan]
  simp [Equiv.swap_apply_def, mul_sub, mul_assoc]
  ring

end Published3.Links.MaurerCartanFrame

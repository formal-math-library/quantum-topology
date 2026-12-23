/-
The classes of closed Reeb orbits with linear tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.SameOrbits
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.SeibergWitten.VortexSurface.CoreClass
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFlow
import Canon.Lemmas.SingularHomology.LoopHomotopy

/-!
# The classes of closed Reeb orbits with linear tubes

The class of a closed Reeb orbit does not depend on the point at which the orbit starts. So it is
the class of the core of a linear tube about the orbit.

## Main results

* `SeibergWitten.VortexSurface.hasOrbitClass_iff_hasCoreClass`
-/

open EmbeddedContact EmbeddedContact.Flat Manifold Manifold3 SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The class of a closed Reeb orbit with a linear tube** is the class of the core of the tube. -/
theorem hasOrbitClass_iff_hasCoreClass [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α)
    {T : LinearTube e} (hT : ∀ t, IsReebVector α (T (t, 0)) (e 0 (T (t, 0)))) {h} :
    HasOrbitClass α (range fun t => T (t, 0)) h ↔ HasCoreClass T h := by
  have h0 := LinearTube.isReebOrbit_of_forall hT
  refine ⟨fun ⟨γ, τ, σ, hγ, hr, hσ, hh⟩ => ?_, fun ⟨σ, hσ, hh⟩ => ⟨_, _, σ, h0, rfl, hσ, hh⟩⟩
  obtain ⟨a, ha⟩ : γ 0 ∈ range fun t => T (t, 0) := hr ▸ mem_range_self 0
  have h1 : γ = fun t => T (t + a, 0) := reebTrajectory_eq hα hγ.2.1
    (isReebTrajectory_comp_add h0.2.1 a) (t := 0) (by simpa using ha.symm)
  have hper : Function.Periodic (fun t => T (t, 0)) T.period := h0.2.2.1
  -- the two orbits have the same period
  obtain rfl : T.period = τ := by
    refine le_antisymm (not_lt.1 fun h2 => hγ.1.ne' ?_) (not_lt.1 fun h2 => h0.1.ne' ?_)
    · have h3 : T (τ + a, 0) = T (0 + a, 0) := by simpa [h1] using hγ.2.2.1 0
      simpa using eq_of_isReebOrbit h0 h3 (by simpa [abs_of_pos hγ.1] using h2)
    · have h3 : γ T.period = γ 0 := by
        rw [h1]
        simpa [add_comm] using hper a
      exact eq_of_isReebOrbit hγ h3 (by simpa [abs_of_pos h0.1] using h2)
  have hc : Continuous fun t => T (t, 0) := (contMDiff_trajectory hα h0.2.1).continuous
  refine ⟨⟨fun s => T (T.period * (s : Fin 2 → ℝ) 1, 0),
      hc.comp (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩,
    fun _ => rfl, (FurtherTheory.ChargeChern.cycleClass_eq_of_homotopy
      (g := fun p => T (T.period / (2 * Real.pi) * p.2 + p.1 * a, 0)) (hc.comp (by fun_prop))
      (fun r t => ?_) (fun s => ?_) fun s => ?_).trans hh⟩
  · have h2 := hper (T.period / (2 * Real.pi) * t + r * a)
    simp only at h2 ⊢
    rw [← h2]
    congr 2
    field_simp
    ring
  · change T (_, 0) = T (_ + (0 : ℝ) * a, 0)
    congr 2
    field_simp
    ring
  · rw [hσ, h1]
    change T (_, 0) = T (_ + (1 : ℝ) * a, 0)
    congr 2
    field_simp

end SeibergWitten.VortexSurface

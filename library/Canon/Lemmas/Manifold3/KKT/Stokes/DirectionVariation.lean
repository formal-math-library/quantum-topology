/-
Propagators of one framing whose difference has a primitive have one series.
-/
import Canon.Lemmas.Manifold3.KKT.Reduction
import Canon.Lemmas.Manifold3.KKT.Stokes.DirectionFace
import Canon.Lemmas.Manifold3.KKT.Stokes.LogVariation

/-!
# No variation with one framing

Along a family whose data on the diagonal are the solid angle of the direction all full faces
vanish, so the logarithm of the series is constant.  Two propagators of one framing whose
difference has a primitive are joined by such a family.

## Main results

* `Manifold3.KKT.hasLogVariation_directionForm`
* `Manifold3.KKT.hasPropagatorIndependence_of_primitives`

This file contains lemmas and auxiliary definitions only.
-/

open Set Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Interval

noncomputable section

namespace Manifold3.KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : E3 → M} {r : ℝ} {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {η η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- **A family with one framing varies with the rate zero.** -/
theorem hasLogVariation_directionForm (hΩ : IsFamily o e r τ directionForm Ω)
    (h0 : ∀ x y : M, x ≠ y → slice Ω 0 (x, y) = η (x, y))
    (h1 : ∀ x y : M, x ≠ y → slice Ω 1 (x, y) = η' (x, y)) :
    HasLogVariation o η η' fun _ _ _ => 0 := by
  classical
  have h := hasLogVariation_of_fullFace hΩ h0 h1 (c := fun _ _ _ => 0) ?_
  · simpa using h
  intro n N z ε ρ hε _ _ hρK t ht D hD X hX
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hk
  · obtain ⟨f, hf⟩ := BlockMap.exists_isFullFace hk
    rw [← hX k f hf, f.graphFace_directionForm_eq_zero hΩ (hε k).1
      (f.hasFaceShape_faceForms hΩ (hε k).1 (fun a b => Iff.rfl)
        (fun x hx => mem_closedBall_of_mem_pieceBox hx) [[(0 : ℝ), 1]]) ht
      (tsupport_pieceWeight he hr (hε k).1 (hρK k)).2 (mem_connectedGraphs.1 hD).1 hf, mul_zero]
  · exact mul_zero _

/-- **For one framing the series does not depend on the propagator**, given primitives of the
differences of propagators. -/
theorem hasPropagatorIndependence_of_primitives (M : BordismB.ClosedOrientedManifold 3)
    (hprim : ∀ e r τ η η', IsPropagator M.orientation e r τ η →
      IsPropagator M.orientation e r τ η' → ∃ μ, IsPrimitive e r η η' μ) :
    HasPropagatorIndependence M := by
  intro e r τ η η' Z Z' hη hη' hZ hZ' d
  obtain ⟨μ, hμ⟩ := hprim e r τ η η' hη hη'
  rw [log_eq_of_isPrimitive hη hη' hμ (fun Ω hΩ h0 h1 => hasLogVariation_directionForm hΩ h0 h1)
    (fun _ _ _ _ => rfl) hZ hZ']

end Manifold3.KKT

end

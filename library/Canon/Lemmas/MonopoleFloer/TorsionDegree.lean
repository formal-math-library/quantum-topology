/-
Flat connections and maps to the circle.
-/
import Canon.Lemmas.MonopoleFloer.ChernClass
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernDegree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlatConnection
import Canon.HeegaardFloer.TorsionStructure

/-!
# Spin-c structures whose first Chern class vanishes on all surfaces

## Main results

* `MonopoleFloer.hasFlatConnection_iff_degree_eq_zero`: the determinant line of the spin-c structure
  of `u` has a flat connection if and only if the degree of the pair of `θ` and `u` is zero for
  every map `θ` to the circle.
* `MonopoleFloer.hasTorsionChernClass_mk_iff`: so has the spin-c structure a torsion first Chern
  class.
-/

open Manifold Set SeibergWitten
open scoped Manifold ContDiff

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))

include ho hu in
/-- **There is a flat connection** if and only if all degrees are zero. -/
theorem hasFlatConnection_iff_degree_eq_zero (hu0 : ∀ x, u x ≠ 0) : HasFlatConnection he u ↔
    ∀ θ : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
      IsTuraevClass.degree o he θ u = 0 := by
  refine ⟨fun h θ hθ h1 => by_contra fun h0 =>
    FurtherProofs.MonopoleKnot.not_hasFlatConnection he ho hu hu0 hθ h1 h0 h, fun h => ?_⟩
  have hr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u :=
    ⟨hu.continuous, hu0, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩
  refine (hasFlatConnection_or_exists_hasChernValue he ho hr rfl hu).resolve_right ?_
  rintro ⟨θ, k, hk, hv⟩
  have h1 := FurtherProofs.MonopoleKnot.hasChernValue_eq_degree hv he ho hr rfl hu
  obtain ⟨-, -, -, -, -, -, -, hθ, hθ1, -⟩ := hv
  rw [h θ hθ hθ1, mul_zero, Int.cast_eq_zero] at h1
  exact hk h1

include he ho hu in
/-- **The first Chern class is torsion** if and only if all degrees are zero. -/
theorem hasTorsionChernClass_mk_iff (hr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    FloerAnalysis.HasTorsionChernClass o (Manifold.VectorFieldClass.mk u hr) ↔
      ∀ θ : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
        IsTuraevClass.degree o he θ u = 0 := by
  refine ⟨fun h θ => h e he u hr θ ho rfl hu, fun h e' he' u' hr' θ ho' hs hu' hθ h1 => ?_⟩
  have hv : HasChernValue o (Manifold.VectorFieldClass.mk u hr) θ 0 :=
    ⟨e, he, u, hr, ho, rfl, hu, hθ, h1, by rw [h θ hθ h1, mul_zero, Int.cast_zero]⟩
  have h2 := FurtherProofs.MonopoleKnot.hasChernValue_eq_degree hv he' ho' hr' hs hu'
  simpa using h2

end MonopoleFloer

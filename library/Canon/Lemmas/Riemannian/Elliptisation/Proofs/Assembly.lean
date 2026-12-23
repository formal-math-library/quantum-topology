/-
The assembly step of elliptisation.
-/
import Canon.Lemmas.Riemannian.Elliptisation.OrbitQuotient

/-!
# The two assertions of elliptisation

* `Riemannian.poincare_and_elliptisation_of_isSphericalSpaceForm`: the statement on simply
  connected manifolds follows from the one on space forms.
-/

open scoped Manifold ContDiff

namespace Riemannian

/-- The two assertions of elliptisation follow from the first: a simply connected space form of
dimension three is the sphere. -/
theorem poincare_and_elliptisation_of_isSphericalSpaceForm {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : IsSphericalSpaceForm 3 M) :
    IsSphericalSpaceForm 3 M ∧ (SimplyConnectedSpace M →
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨h, fun _ => h.nonempty_diffeomorph_sphere (by norm_num)⟩

end Riemannian

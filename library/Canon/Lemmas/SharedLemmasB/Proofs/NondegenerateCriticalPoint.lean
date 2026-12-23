import Canon.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Geometry.Manifold.Jet.Transversality

/-!
# Non-degenerate critical points by Hessians and by jets

The library has a second notion of a non-degenerate critical point inside its proofs, by the second
derivative in a chart. On a smooth manifold without boundary it is the notion of the jet spaces,
by which the 2-jet of the function is critical and its Hessian has corank `0`.
-/

open Module
open scoped Manifold ContDiff

namespace SharedLemmasB

/-- A bilinear form on a finite-dimensional space has corank `0` exactly when no
non-zero vector pairs to zero with all vectors. -/
theorem mem_corankLocus_zero_iff_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (B : E →ₗ[ℝ] E →L[ℝ] ℝ) ∈ LinearMap.corankLocus ℝ E (E →L[ℝ] ℝ) 0 ↔
      ∀ u, (∀ v, B u v = 0) → u = 0 := by
  have hdual : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq,
      Subspace.dual_finrank_eq]
  have h := (B : E →ₗ[ℝ] E →L[ℝ] ℝ).finrank_range_add_finrank_ker
  have hker : LinearMap.ker (B : E →ₗ[ℝ] E →L[ℝ] ℝ) = ⊥ ↔ ∀ u, (∀ v, B u v = 0) → u = 0 :=
    LinearMap.ker_eq_bot'.trans (forall_congr' fun u =>
      imp_congr_left (ContinuousLinearMap.ext_iff (g := (0 : E →L[ℝ] ℝ))))
  rw [← hker, ← Submodule.finrank_eq_zero (R := ℝ)]
  change finrank ℝ _ + 0 = min (finrank ℝ E) (finrank ℝ (E →L[ℝ] ℝ)) ↔ _
  rw [hdual, min_self]
  omega

/-- A smooth function on a manifold without boundary has the same non-degenerate critical points
by the second derivative in a chart and by its 2-jet. -/
theorem isNondegenerateCriticalPoint_iff_jet {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : C^∞⟮𝓡 n, M; 𝓘(ℝ), ℝ⟯) (x : M) :
    Canon.IsNondegenerateCriticalPoint (𝓡 n) f x ↔
      Manifold.IsNondegenerateCriticalPoint (𝓡 n) f x := by
  have hH : Manifold.hessian (𝓡 n) f x = Canon.chartHessian (𝓡 n) f x :=
    Export.Manifold3.chartHessianB_eq_chartHessian f x
  have hr : ∀ ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      finrank ℝ (LinearMap.range ℓ.toLinearMap) + 1 = 1 ↔ ℓ = 0 := fun ℓ => by
    rw [Nat.add_eq_right, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact ⟨fun h => ContinuousLinearMap.coe_injective h, fun h => by rw [h]; rfl⟩
  have hu := mem_corankLocus_zero_iff_forall (Canon.chartHessian (𝓡 n) f x)
  rw [← hH] at hu
  exact ⟨fun h => ⟨(hr (mfderiv (𝓡 n) 𝓘(ℝ) f x)).2 h.2.2.1.2, hu.2 (hH ▸ h.2.2.2)⟩,
    fun ⟨h, h'⟩ => ⟨BoundarylessManifold.isInteriorPoint, (f.contMDiff x).of_le (by norm_cast),
      ⟨f.contMDiff.mdifferentiableAt (by simp), (hr (mfderiv (𝓡 n) 𝓘(ℝ) f x)).1 h⟩, hH ▸ hu.1 h'⟩⟩

end SharedLemmasB

/-
A seminorm on first cohomology and its dual unit ball.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.SeminormAssembly
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# The dual unit ball determines the seminorm

## Main result

* `Manifold3.isGreatest_pairing_dualUnitBall`: the value of a seminorm is the largest pairing with
  its dual unit ball.
-/

namespace Manifold3

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-- **The dual unit ball determines the seminorm**: if `H₁(N; ℝ)` has finite dimension, the value
`p v` is the largest pairing of `v` with a class of the dual unit ball. -/
theorem isGreatest_pairing_dualUnitBall [FiniteDimensional ℝ (RealFirstHomology N x₀)]
    (p : Seminorm ℝ (RealFirstCohomology N x₀)) (v : RealFirstCohomology N x₀) :
    IsGreatest (kroneckerPairing v '' dualUnitBall p) (p v) := by
  have hinj : Function.Injective (kroneckerPairing (X := N) (x₀ := x₀)) := fun v w h => by
    refine AddMonoidHom.ext fun γ => ?_
    simpa [kroneckerPairing, abelianEval] using LinearMap.congr_fun h
      (TensorProduct.tmul ℤ (1 : ℝ) (Additive.ofMul (Abelianization.of γ.toMul)))
  let e := LinearEquiv.ofBijective _ ⟨hinj, surjective_kroneckerPairing (N := N) (x₀ := x₀)⟩
  rw [dualUnitBall_eq]
  refine ⟨?_, fun _ ⟨β, hβ, h⟩ => h ▸ hβ v⟩
  have hp (c : ℝ) : c * p v ≤ p (c • v) := by
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg p v)
  obtain ⟨g, hg, hgp⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' v (p v) fun c hc => by
      have h := map_smul_eq_mul p c v
      rwa [hc, map_zero, eq_comm, mul_eq_zero, norm_eq_zero, ← mul_eq_zero] at h) p
    (fun c hc x => by rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le]) (map_add_le_add p)
    (fun ⟨x, hx⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearPMap.mkSpanSingleton'_apply]
      exact hp c)
  have hβ (w : RealFirstCohomology N x₀) :
      kroneckerPairing w ((Module.evalEquiv ℝ _).symm (g ∘ₗ e.symm.toLinearMap)) = g w := by
    refine (Module.apply_evalEquiv_symm_apply ℝ _ (kroneckerPairing w) _).trans ?_
    exact congrArg g (e.symm_apply_apply w)
  exact ⟨_, fun w => (hβ w).trans_le (hgp w), (hβ v).trans ((hg ⟨v, _⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ (Submodule.mem_span_singleton_self v)))⟩

end Manifold3

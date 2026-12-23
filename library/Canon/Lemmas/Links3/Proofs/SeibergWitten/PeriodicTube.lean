import Canon.Knot.Tube
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.TubeFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Periodic tubes

A periodic tube in a 3-manifold is the parametrization of a tubular neighbourhood of a knot.

## Main result

* `Published3.Links.isPeriodicTube_iff_exists_tube`
-/

open scoped Manifold ContDiff

namespace Published3.Links

open SeibergWitten.Cylinder

/-- **Periodic tubes** in a manifold with charts in `ℝ³` are the parametrizations of the tubular
neighbourhoods of knots. -/
theorem isPeriodicTube_iff_exists_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {τ : ℝ × ℂ → M} :
    IsPeriodicTube (𝓡 3) τ ↔ ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K), T 0 = τ := by
  constructor
  · intro h
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact h.contMDiff
    have hd (p : ℝ × ℂ) :
        Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ p) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (h.bijective_mfderiv p).1
    refine ⟨⟨fun _ t => τ (t, 0), fun _ => ?_, fun _ t => h.periodic t 0, fun _ t => ?_,
      fun _ _ s t e => ⟨Subsingleton.elim _ _, (h.eq_of_apply_eq _ _ e).2⟩⟩,
      ⟨fun _ => τ, fun _ => hs, fun _ => h.periodic, fun _ => hd,
        fun _ _ s t w w' e => ⟨Subsingleton.elim _ _, h.eq_of_apply_eq _ _ e⟩, fun _ _ => rfl⟩, rfl⟩
    · exact Knot.Tube.contMDiff_comp_curve hs contDiff_id contDiff_const
    · exact Knot.Tube.mfderiv_comp_ne_zero hs (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ))
        (Or.inl one_ne_zero) (hd _)
  · rintro ⟨K, T, rfl⟩
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact T.contMDiff 0
    have hd (p : ℝ × ℂ) : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact T.mfderiv_injective 0 p
    have hr : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
    exact ⟨hs, T.periodic 0, fun p => ⟨hd p,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 (hd p)⟩,
      fun p q e => (T.injective e).2⟩

end Published3.Links

import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport

/-!
# Transversality depends on the points only

Two simple closed curves with the same points differ by a change of parameter, so their
velocities at a point are proportional.

## Main results

* `SimpleClosedCurve.IsTransverse.of_range_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

namespace SimpleClosedCurve

/-- The velocity of a curve with the same points is a multiple of the velocity. -/
lemma exists_velocity_eq_smul {γ γ' : SimpleClosedCurve (𝓡 2) F} (h : γ'.range = γ.range) (t : ℝ) :
    ∃ u k : ℝ, k ≠ 0 ∧ γ u = γ' t ∧ γ'.velocity t = k • γ.velocity u := by
  obtain ⟨f, hf, hfe, hd⟩ := exists_lift_of_range_subset (I := 𝓡 2) γ'.contMDiff_toFun
    γ.contMDiff_toFun γ.periodic γ'.immersion γ.immersion γ.injective_mod h.le
  refine ⟨f t, deriv f t, hd t, hfe t, ?_⟩
  have hc := curveVelocity_comp (I := 𝓡 2) (γ := γ.toFun) (h := f) (t := t)
    (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (hf.differentiable (by simp) t)
  rw [show γ.toFun ∘ f = γ'.toFun from funext hfe] at hc
  exact hc

/-- Transversality depends only on the points of the two curves. -/
theorem IsTransverse.of_range_eq {γ γ' δ δ' : SimpleClosedCurve (𝓡 2) F} (h : γ.IsTransverse δ)
    (hγ : γ'.range = γ.range) (hδ : δ'.range = δ.range) : γ'.IsTransverse δ' := by
  intro s t hst
  obtain ⟨u, k, hk, hu, hvu⟩ := exists_velocity_eq_smul hγ s
  obtain ⟨v, l, hl, hv, hvv⟩ := exists_velocity_eq_smul hδ t
  rw [hvu, hvv]
  refine (SimpleClosedCurve.span_smul_pair hk _ _).trans ?_
  rw [Set.pair_comm]
  refine (SimpleClosedCurve.span_smul_pair hl _ _).trans ?_
  rw [Set.pair_comm]
  exact h u v (hu.trans (hst.trans hv.symm))

end SimpleClosedCurve

end Canon

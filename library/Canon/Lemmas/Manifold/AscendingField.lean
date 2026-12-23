/-
A vector field along which a smooth function increases.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Ascending vector fields

A smooth function on a manifold, possibly with boundary, increases along some smooth vector field
at all the points where its differential is not zero.  In a frame of the tangent spaces near a
point the derivatives along the fields of the frame are the coefficients of such a field, and a
partition of unity joins the local fields.

## Main results

* `Manifold.exists_ascendingField`.
-/

open scoped Manifold ContDiff Topology
open Bundle

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Ascending vector fields**: a smooth function increases along a smooth vector field wherever
its differential is not zero. -/
theorem exists_ascendingField {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∃ ξ : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I M)) ∧
        ∀ x, mvfderiv I f x ≠ 0 → 0 < mvfderiv I f x (ξ x) := by
  have hconv : ∀ x, Convex ℝ {v : TangentSpace I x | mvfderiv I f x ≠ 0 → 0 < mvfderiv I f x v} := by
    intro x v hv w hw a b ha hb hab hne
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hw hne
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hv hne)) (mul_nonneg hb (hw hne).le)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤) (F_fiber := E)
    (TangentSpace I (M := M)) _ hconv fun x₀ => by
      let e := trivializationAt E (TangentSpace I) x₀
      let b := Module.finBasis ℝ E
      refine ⟨e.baseSet, e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀),
        fun x => ∑ i, mvfderiv I f x (e.localFrame b i x) • e.localFrame b i x, ?_,
        fun x hx hne => ?_⟩
      · refine ContMDiffOn.sum_section fun i _ => ContMDiffOn.smul_section ?_
          (e.contMDiffOn_localFrame_baseSet (n := ∞) b i)
        have hs : ContMDiffOn I 𝓘(ℝ, ℝ).tangent ∞
            (fun x => tangentMap I 𝓘(ℝ, ℝ) f ⟨x, e.localFrame b i x⟩) e.baseSet :=
          (hf.contMDiff_tangentMap le_rfl).comp_contMDiffOn
            (e.contMDiffOn_localFrame_baseSet (n := ∞) b i)
        exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn hs
      · obtain ⟨i, hi⟩ : ∃ i, mvfderiv I f x (e.localFrame b i x) ≠ 0 := by
          by_contra! h
          refine hne (ContinuousLinearMap.coe_injective ((e.basisAt b hx).ext fun i => ?_))
          rw [← e.localFrame_apply_of_mem_baseSet b hx]
          exact h i
        rw [map_sum]
        refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · rw [map_smul, smul_eq_mul]
          exact mul_self_nonneg _
        · rw [map_smul, smul_eq_mul]
          exact mul_self_pos.2 hi
  exact ⟨s, s.contMDiff, hs⟩

end Manifold

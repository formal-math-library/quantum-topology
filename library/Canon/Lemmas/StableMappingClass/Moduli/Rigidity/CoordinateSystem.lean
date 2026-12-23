/-
Coordinate systems at finitely many points of a Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates

/-!
# Existence of coordinate systems

Finitely many different points of a Hausdorff surface with a holomorphic atlas have coordinates
vanishing at them whose closed unit discs are pairwise disjoint.

## Main results

* `StableMappingClass.Moduli.exists_isCoordinateSystem`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- **Coordinate systems exist** at finitely many different points. -/
theorem exists_isCoordinateSystem {X σ : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [Finite σ] {p : σ → X} (hp : Injective p) :
    ∃ z : σ → OpenPartialHomeomorph X ℂ, IsCoordinateSystem p z := by
  obtain ⟨U, hU, hUd⟩ := (finite_range p).t2_separation
  have hball : ∀ s, ∃ R > 0, closedBall (chartAt ℂ (p s) (p s)) R ⊆
      (chartAt ℂ (p s)).target ∩ (chartAt ℂ (p s)).symm ⁻¹' U (p s) := fun s =>
    Metric.nhds_basis_closedBall.mem_iff.1 <| Filter.inter_mem
      ((chartAt ℂ (p s)).open_target.mem_nhds (mem_chart_target ℂ (p s)))
      ((chartAt ℂ (p s)).tendsto_symm (mem_chart_source ℂ (p s))
        ((hU (p s)).2.mem_nhds (hU (p s)).1))
  choose R hR hsub using hball
  have hR' : ∀ s, ((R s : ℂ))⁻¹ ≠ 0 := fun s =>
    inv_ne_zero (Complex.ofReal_ne_zero.2 (hR s).ne')
  set c := fun s => chartAt ℂ (p s) (p s)
  set A := fun s => affineHomeomorph (-((R s : ℂ))⁻¹ * c s) (hR' s)
  have hA : ∀ s u, (A s).symm u = c s + R s * u := fun s u => by
    show ((R s : ℂ))⁻¹⁻¹ * (-(-((R s : ℂ))⁻¹ * c s) + u) = c s + R s * u
    rw [inv_inv, neg_mul, neg_neg, mul_add, mul_inv_cancel_left₀
      (Complex.ofReal_ne_zero.2 (hR s).ne')]
  have hmem : ∀ s, ∀ u ∈ closedBall (0 : ℂ) 1, (A s).symm u ∈
      (chartAt ℂ (p s)).target ∩ (chartAt ℂ (p s)).symm ⁻¹' U (p s) := fun s u hu => by
    refine hsub s ?_
    rw [hA, mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hR s).le]
    exact mul_le_of_le_one_right (hR s).le (mem_closedBall_zero_iff.1 hu)
  refine ⟨fun s => (chartAt ℂ (p s)).transHomeomorph (A s), fun s =>
    ⟨transHomeomorph_affine_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) _ (hR' s),
      mem_chart_source ℂ (p s), ?_, fun u hu => (hmem s u hu).1⟩, fun s t hst => ?_⟩
  · show -((R s : ℂ))⁻¹ * c s + ((R s : ℂ))⁻¹ * c s = 0
    rw [neg_mul, neg_add_cancel]
  · refine Disjoint.mono ?_ ?_ (hUd (mem_range_self s) (mem_range_self t) (hp.ne hst))
    all_goals
      rintro _ ⟨u, hu, rfl⟩
      exact (hmem _ u hu).2

end StableMappingClass.Moduli

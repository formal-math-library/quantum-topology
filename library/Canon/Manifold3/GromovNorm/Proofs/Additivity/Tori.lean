/-
The tori of a decomposition as the surface along which a manifold is cut.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic

/-!
# The union of the tori of a decomposition

The union of a torus decomposition is a finite number of copies of the torus, and each of its
components is a torus that is injective on fundamental groups.  These are the hypotheses under
which the simplicial volume with small boundary is additive.

## Main results

* `Manifold3.Additivity.exists_tori_data`: the two properties.
-/

open Set Topology NormalSurfaces.TorusFamily
open scoped Manifold ContDiff

namespace Manifold3.Additivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- **The union of the tori of a decomposition** is a finite number of copies of the torus, each
injective on fundamental groups. -/
theorem exists_tori_data {𝒯 : Set (Set M)} (h : IsTorusDecomposition I 𝒯) :
    ∃ k, Nonempty (↥(⋃₀ 𝒯) ≃ₜ Fin k × (Circle × Circle)) ∧
      ∀ y ∈ ⋃₀ 𝒯, IsPi1Injective (connectedComponentIn (⋃₀ 𝒯) y) ∧
        Nonempty (↥(connectedComponentIn (⋃₀ 𝒯) y) ≃ₜ Circle × Circle) := by
  classical
  have : Fintype 𝒯 := (NormalSurfaces.TorusFamily.finite h).fintype
  let e := Fintype.equivFin 𝒯
  have hφ : ∀ T : 𝒯, Nonempty (Circle × Circle ≃ₜ (T : Set M)) := fun T =>
    NormalSurfaces.TorusFamily.nonempty_homeomorph (isIncompressibleTorus_of_mem h T.2)
  let φ := fun T => (hφ T).some
  let ψ : Fin (Fintype.card 𝒯) × (Circle × Circle) → ↥(⋃₀ 𝒯) := fun p =>
    ⟨φ (e.symm p.1) p.2, _, (e.symm p.1).2, (φ (e.symm p.1) p.2).2⟩
  have hψc : Continuous ψ := Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i =>
    continuous_subtype_val.comp (φ (e.symm i)).continuous) _
  have hψ : Function.Bijective ψ := by
    refine ⟨fun p q hpq => ?_, ?_⟩
    · have hval : (φ (e.symm p.1) p.2 : M) = φ (e.symm q.1) q.2 := congrArg Subtype.val hpq
      have hij : p.1 = q.1 := by
        by_contra hij
        refine disjoint_left.1 (pairwiseDisjoint h (e.symm p.1).2 (e.symm q.1).2
          fun he => hij (e.symm.injective (Subtype.ext he))) (φ (e.symm p.1) p.2).2 ?_
        rw [hval]
        exact (φ (e.symm q.1) q.2).2
      obtain ⟨i, x⟩ := p
      obtain ⟨j, y⟩ := q
      obtain rfl : i = j := hij
      exact Prod.ext rfl ((φ (e.symm i)).injective (Subtype.ext hval))
    · rintro ⟨y, T, hT, hy⟩
      refine ⟨(e ⟨T, hT⟩, (φ ⟨T, hT⟩).symm ⟨y, hy⟩), Subtype.ext ?_⟩
      simp only [ψ]
      rw [e.symm_apply_apply, Homeomorph.apply_symm_apply]
  refine ⟨_, ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ) hψc).symm⟩,
    fun y ⟨T, hT, hy⟩ => ?_⟩
  have hcomp := connectedComponentIn_sUnion_tori h hT hy
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact NormalSurfaces.TorusFamily.isPi1Injective (isIncompressibleTorus_of_mem h hT)
  · rw [hcomp]
    exact ⟨(φ ⟨T, hT⟩).symm⟩

end Manifold3.Additivity

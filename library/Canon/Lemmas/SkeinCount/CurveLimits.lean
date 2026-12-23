/-
Holomorphic curves that tend to an embedded curve.
-/
import Canon.Lemmas.BareCurves.Domains.ExactChange
import Canon.Lemmas.BareCurves.NearCurveMaps

/-!
# Holomorphic curves that tend to an embedded curve

Convergence of bare maps does not mention derivatives.  For holomorphic curves they converge, too.

## Main results

* `SkeinCount.BareMap.eventually_exists_diffeomorph`: the case of an embedded limit.
-/

open BareCurves Filter Manifold Set
open scoped ContDiff

noncomputable section

namespace SkeinCount.BareMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {u : BareMap (range i)}

/-- **The derivatives converge, too**: the holomorphic curves that tend to a clean holomorphic curve
`u` are parametrised by its domain, near `u` with their first derivatives. -/
theorem eventually_exists_diffeomorph (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hu : u.IsHolomorphic fun _ => J) (hu' : IsClean E u) (P : Finset u.carrier)
    {𝒰 : Set (u.carrier → X)} (h𝒰 : 𝒰 ∈ nearTangent E u.toFun) :
    ∀ᶠ q in u.approach P, q.1.IsHolomorphic (fun _ => J) →
      ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.1.carrier, q.1.toFun ∘ e ∈ 𝒰 := by
  obtain ⟨Q, -, hQ⟩ := u.exists_map_approach_le P
  have h := exists_diffeomorph_of_around hi hc (isSmoothFamily_const hJ (0 : ℝ)) hσ hu hu' h𝒰
  have h' : ∀ᶠ v in (u.exactApproach Q).map Sigma.fst, v.IsHolomorphic (fun _ => J) →
      ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ e ∈ 𝒰 :=
    eventually_map.2 (eventually_map.1 (eventually_iSup.1 h Q)).curry.self_of_nhds
  exact eventually_map.1 (hQ h')

end SkeinCount.BareMap

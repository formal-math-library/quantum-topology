/-
Holomorphic forms with unit periods along a smooth path of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.FamilyBasis
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyPeriods

/-!
# Forms with unit periods along a path

Along a smooth family of complex structures there are holomorphic forms, smooth in parameter and
point, which span those of one member.  So along a smooth path of pointed curves every basis of a
Lagrangian subgroup has smooth families of holomorphic forms with unit periods.

## Main results

* `FarTopology.ConformalBlocks.exists_isSmoothFormFamilyAt_unit_periods`: the families.
-/

open Set Filter AlgebraicTopology BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **Unit periods along a smooth path**: every basis of a Lagrangian subgroup and its dual loops
have, near every time, smooth families of holomorphic forms of the curves with unit periods. -/
theorem exists_isSmoothFormFamilyAt_unit_periods {T : MarkedSurface} {m : ℕ}
    {c : ℝ → PointedCurve T m} (hc : PointedCurve.IsSmoothPath c) (t : ℝ)
    {L : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)}
    (hL : T.surface.IsCupLagrangian L) (n : ℕ)
    (a : Fin n → singularCohomologyB ℤ T.surface.carrier ℤ 1)
    (γ : Fin n → ℝ → T.surface.carrier) (ha : LinearIndependent ℤ a)
    (hsa : Submodule.span ℤ (range a) = L) (hγ : ∀ i, IsDualLoop T.surface (a i) (γ i)) :
    ∃ Ω : Fin n → ℝ → CovectorField T.surface.carrier, (∀ j, IsSmoothFormFamilyAt (Ω j) t) ∧
      (∀ j, ∀ᶠ τ in 𝓝 t,
        letI := (c τ).complexStructure.chartedSpace
        Ω j τ ∈ holomorphicForms T.surface.carrier) ∧
      ∀ i j, ∀ᶠ τ in 𝓝 t, pathIntegral (Ω j τ) (γ i) = if i = j then 1 else 0 := by
  have hCs := (PointedCurve.isSmoothFamily_iff_isSmoothPath.2 hc).hasCoordinateFamilies
  obtain ⟨k, θ, hθ, hθs, hspan, hper⟩ := ComplexStructure.exists_spanningFamily hCs hL t
  exact exists_unit_periods_of_spanning (fun τ => (c τ).complexStructure) hL ha hsa hγ (θ := θ)
    (fun j x => ⟨_, prod_mem_nhds univ_mem (extChartAt_target_mem_nhds x),
      (hθs j x).mono fun q hq => ⟨hq.2, mem_univ _⟩⟩)
    (fun j => Eventually.of_forall fun τ => hθ j τ) hspan
    fun j i => Eventually.of_forall fun τ => (hper (γ i) (hγ i).1 (hγ i).2.1 j).contDiffAt

end FarTopology.ConformalBlocks

end

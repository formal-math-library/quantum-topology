/-
Hypercohomology of the shifted constant sheaf of an orbit.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.OrbitCharts
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Shift
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HypercohomologyTransport

/-!
# The hypercohomology of the shifted constant sheaf of an orbit

When the reducible representations are diagonalisable, the constant sheaf of an orbit, placed in
minus the dimension `k` of the coboundaries, has degree zero hypercohomology of rank one: it is the
singular cohomology in degree `k`.

## Main results

* `FarTopology.SkeinFloer.nonempty_hypercohomology_orbit_equiv`
-/

open Matrix CharacterVariety TopologicalSpace Topology AlgebraicTopology
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {G : Type} [Group G] [Countable G] (K : Type) [CommRing K]
  (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
    ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)

include hd in
/-- **The shifted constant sheaf of an orbit has one-dimensional degree zero hypercohomology.** -/
theorem nonempty_hypercohomology_orbit_equiv (h2 : IsUnit (2 : K)) (ρ : G →* SL(2, ℂ))
    (Z : TopCat.{0})
    (e : @Homeomorph Z (conjOrbit ρ) _ (TopologicalSpace.induced Subtype.val (repTopology G))) :
    Nonempty ((ClassicalLanglands.hypercohomology K Z 0).obj
      (singlePlus (-(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ))
        (CochainSheaf.unitSheaf K Z)) ≃ₗ[K] K) := by
  let _ := repTopology G
  have := metrizableSpace_repTopology (G := G)
  have : MetrizableSpace Z := e.isEmbedding.metrizableSpace
  obtain ⟨f⟩ := CochainSheaf.nonempty_hypercohomology_single_equiv (k := K)
    (CochainSheaf.paracompactSpace_opens (X := Z))
    (exists_contractible_opens_le_conjOrbit hd ρ e)
    (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ) _ (m := 0) (add_zero _)
  obtain ⟨g⟩ := (singularCohomology_conjOrbit_of_diagonalisable hd K h2 ρ).1
  exact ⟨f.trans
    ((singularCohomologyB.equivOfHomotopyEquiv K K _ e.toHomotopyEquiv).symm.trans g)⟩

end FarTopology.SkeinFloer

end

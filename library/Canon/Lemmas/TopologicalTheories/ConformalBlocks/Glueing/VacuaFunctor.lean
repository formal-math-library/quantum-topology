/-
The sections form the vacua modular functor at every level.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Sewn
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommMain
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Equiv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Functor

/-!
# The vacua modular functor

Sewing elements exist, the series sewn with them along paths of adapted curves are germs of
horizontal vacua, so each glueing has its sewing isomorphisms, and glueings at disjoint pairs of
points commute.  Hence the sections form the vacua modular functor, at each level including zero.

## Main results

* `FarTopology.ConformalBlocks.exists_isVacuaIdentification_level`: the functor.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB BordismB.MarkedSurface CFT ModularFunctor

namespace FarTopology.ConformalBlocks

/-- **The vacua modular functor exists** for every `N ≥ 2` and every level. -/
theorem exists_isVacuaIdentification_level {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∃ (V : BordismB.ModularFunctor (LevelLabel hN K)) (e : SectionIdentification V),
      IsVacuaIdentification V e := by
  obtain ⟨γ, hγ⟩ := exists_sewingFamily hN K
  choose E hE using fun (S S' : MarkedSurface) (p q : S.points)
    (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))) (G : S.Glueing p q g S') =>
    exists_isSewnNear_equiv_of_germ (G := G) hγ fun c hc ha hpt hp s₀ =>
      exists_sewnForm_germ G hγ hc ha hpt hp s₀
  exact exists_isVacuaIdentification_of_sewing γ hγ (fun {S S' p q g} G => E S S' p q g G)
    (fun {S S' p q g} G => hE S S' p q g G)
    fun G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG Φ μ ν =>
      isSectionImage_sewing_comm γ hγ (fun {S S' p q g} G => E S S' p q g G)
        (fun {S S' p q g} G => hE S S' p q g G) G₁ G₁₂ G₂ G₂₁ l ι hι ha hb hp hq hG Φ μ ν

end FarTopology.ConformalBlocks

end

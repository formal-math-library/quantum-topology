/-
Glueing data beside another marked surface, on the right.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ComponentExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SourceTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnionSwap
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing

/-!
# Glueing data as the second summand

Glueing data of a marked surface, with the identity of a second one before them, are glueing data
of the disjoint union: the exchanges of the summands carry the glueing data of the union in the
other order.

## Main results

* `FarTopology.ConformalBlocks.exists_glueing_union_right`: the glueing of the disjoint union.
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **Glueing data after another surface** are glueing data of the disjoint union. -/
theorem exists_glueing_union_right {S S' T : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') :
    ∃ (c' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier)))
      (G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) c' (T.union S')),
      ∀ y, G'.collapse y = Sum.map id G.collapse y := by
  obtain ⟨c₀, G₀, hG₀⟩ := exists_glueing_union G T
  obtain ⟨σ, hσl, hσr⟩ := Comparison.exists_markedDiffeo_exchange S T
  obtain ⟨τ, hτl, hτr⟩ := Comparison.exists_markedDiffeo_exchange S' T
  obtain ⟨p', q', c', G', hp', hq', hG'⟩ :=
    exists_glueing_of_source_markedDiffeo_of_push G₀ σ
      (push_lagrangian_of_exchange hσl hσr)
  obtain rfl : p' = T.sumInr S p := Subtype.ext (hp'.symm.trans (hσl _))
  obtain rfl : q' = T.sumInr S q := Subtype.ext (hq'.symm.trans (hσl _))
  obtain ⟨G'', hG''⟩ := StandardSpheres.exists_glueing_of_markedDiffeo_of_push G' τ
    (push_lagrangian_of_exchange hτl hτr)
  refine ⟨c', G'', fun y => ?_⟩
  obtain ⟨z, rfl⟩ := τ.1.surjective y
  refine (hG'' z).trans ((hG' z).trans ((congrArg σ.1 (hG₀ z)).trans ?_))
  rcases z with a | b
  · exact (hσl _).trans (congrArg (Sum.map id G.collapse) (hτl a)).symm
  · exact (hσr _).trans (congrArg (Sum.map id G.collapse) (hτr b)).symm

end FarTopology.ConformalBlocks

end

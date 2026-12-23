import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscClass
import Canon.Lemmas.Links3.Proofs.NormalSurface.SideCocycle

/-!
# Cocycles with values in a group on the boundary of a complex of tetrahedra

The proof of the Smith conjecture labels the arcs of a pattern in the boundary by values in a group
on the pairs of vertices of the boundary triangles, multiplicative on each triangle. These are the
1-cocycles on the boundary, which is a simplicial complex.

## Main results

* `Published3.Links.GroupCocycle.isBoundaryCocycle_iff`
-/

open Canon SmithConjecture.Exchange Published2

namespace Published3.Links.GroupCocycle

/-- **Cocycles on the boundary.** Values in a group on the pairs of vertices are multiplicative on
the boundary triangles exactly when they are a 1-cocycle on the boundary. -/
theorem isBoundaryCocycle_iff {V G : Type*} [LinearOrder V] [Group G] {K : TetraComplex V}
    {g : V → V → G} : IsBoundaryCocycle K g ↔
      ∃! c : SimplicialCocycle (SideCocycle.boundaryComplex K) G,
        ∀ a b, {a, b} ∈ SideCocycle.boundaryComplex K → c a b = g a b := by
  rw [SimplicialCocycle.existsUnique_iff]
  constructor
  · rintro h s ⟨-, F, hF, hs⟩ a ha b hb c hc
    exact h F hF a (hs a ha) b (hs b hb) c (hs c hc)
  · intro h F hF a ha b hb c hc
    exact h {⟨a, F, hF, ha⟩, ⟨b, F, hF, hb⟩, ⟨c, F, hF, hc⟩}
      ⟨by simp, F, hF, by simp [ha, hb, hc]⟩ ⟨a, F, hF, ha⟩ (by simp) ⟨b, F, hF, hb⟩ (by simp)
      ⟨c, F, hF, hc⟩ (by simp)

end Published3.Links.GroupCocycle

import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides

/-!
# The sides of a middle surface as sides with collars

The collar of a middle surface is a collar of the frontier of the side below it, and the side below
the reversed middle surface is the side above.

## Main results

* `HeegaardFlow.MiddleSurface.isSideCollar`, `HeegaardFlow.MiddleSurface.lowSide_reverse`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The collar of a middle surface is a collar of the frontier of the side below it. -/
theorem isSideCollar : IsSideCollar m.collar m.lowSide where
  isLocalDiffeomorph := m.isLocalDiffeomorph
  injective := m.injective
  mem_iff p t := by
    refine ⟨?_, fun ht => .inr ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
    rintro (h | ⟨⟨p', t'⟩, ⟨-, ht'⟩, e⟩)
    · exact absurd (Or.inl h) (m.range_eq ▸ mem_range_self (p, t) :
        m.collar (p, t) ∈ (H.lowGraph ∪ H.highGraph)ᶜ)
    · have e' : t' = t := congrArg Prod.snd (m.injective e)
      exact e' ▸ ht'
  isOpen := m.isOpen_lowSide
  frontier_eq := m.closure_lowSide.1

/-- The side below the reversed middle surface is the side above. -/
theorem lowSide_reverse : m.reverse.lowSide = (closure m.lowSide)ᶜ := by
  rw [m.closure_lowSide.2, lowSide, highSide, show H.reverse.lowGraph = H.highGraph from
    H.toLinearZeroFlow.lowGraph_reverse]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht : t < 0⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, neg_pos.2 ht⟩, (m.reverse_collar p t).symm⟩
  · rintro ⟨⟨p, t⟩, ⟨-, ht : 0 < t⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, neg_lt_zero.2 ht⟩, (m.reverse_collar p _).trans (by rw [neg_neg])⟩

end Canon.HeegaardFlow.MiddleSurface

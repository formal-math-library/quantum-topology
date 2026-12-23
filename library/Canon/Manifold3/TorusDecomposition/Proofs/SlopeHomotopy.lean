/-
Slopes and loops that are fibres up to powers, up to homotopy.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeFibre
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryLoop

/-!
# Homotopic loops

Being a fibre up to powers and having the slope of a fibration depend only on the homotopy class
of the loop, in the space resp. in the boundary torus, and the latter not on its direction.

This file contains auxiliary lemmas only.
-/

open Set Function Topology

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- A loop homotopic to one that is a fibre up to powers is one as well. -/
theorem IsFibreLike.of_homotopic (S : Manifold3.SeifertFibration X) {γ δ : C(Circle, X)}
    (h : IsFibreLike S γ) (hγδ : γ.Homotopic δ) : IsFibreLike S δ := by
  obtain ⟨g, m, n, hm, hn, hg, hfib, hb, hH⟩ := h
  exact ⟨g, m, n, hm, hn, hg, hfib, hb, (hγδ.symm.comp (.refl _)).trans hH⟩

/-- A loop homotopic in a boundary torus, up to direction, to one of the slope has the slope. -/
theorem HasSlope.of_homotopic {S : Manifold3.SeifertFibration X} {D : Set X}
    (hD : D ⊆ Canon.manifoldBoundary 3 X) (k k' : C(Circle, D))
    (h : k.Homotopic k' ∨ k.Homotopic (k'.comp (circlePower (-1))))
    (hs : HasSlope S fun z => (k' z : X)) : HasSlope S fun z => (k z : X) := by
  obtain ⟨f, g, hf, hfg, hg, hcl⟩ := hs
  let i : C(D, Canon.manifoldBoundary 3 X) := ⟨inclusion hD, continuous_inclusion hD⟩
  have hfk : f = i.comp k' := ContinuousMap.ext fun z => Subtype.ext (hf z)
  rcases h with h | h
  · exact ⟨i.comp k, g, fun z => rfl,
      ((ContinuousMap.Homotopic.refl i).comp h).trans (hfk ▸ hfg), hg, hcl⟩
  · refine ⟨i.comp k, g.comp (circlePower (-1)), fun z => rfl, ?_,
      hg.comp injective_circlePower_neg_one, ?_⟩
    · refine ((ContinuousMap.Homotopic.refl i).comp h).trans ?_
      rw [← ContinuousMap.comp_assoc, ← hfk]
      exact hfg.comp (.refl _)
    · rwa [show range (fun z => ((g.comp (circlePower (-1))) z : X)) = range fun z => (g z : X) from
        (Canon.surjective_of_injective_circle (circlePower (-1)).continuous
          injective_circlePower_neg_one).range_comp fun z => (g z : X)]

end NormalSurfaces.TorusUniqueness

end

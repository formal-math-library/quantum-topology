/-
Surfaces with simply connected components.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.IsDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.FiniteStabilizer

/-!
# Surfaces with simply connected components

Surfaces with simply connected components are unions of discs.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_isDiscs_next`
-/

open ChainFactorization Manifold

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {D : SurfaceFamily α β 0}

/-- Surfaces with simply connected components are unions of discs. -/
theorem exists_isDiscs_next (h : ∀ x : D.carrier, SimplyConnectedSpace (connectedComponent x)) :
    ∃ s, D.IsDiscs D.next s := by
  have := D.finite_connectedComponents
  have h1 (c : ConnectedComponents D.carrier) :
      ∃ x : (𝓡∂ 2).boundary D.carrier, ConnectedComponents.mk x.1 = c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, hx, hx'⟩ := D.nonempty_freeBoundary y
    exact ⟨⟨x, hx'⟩, ConnectedComponents.coe_eq_coe'.2 hx⟩
  choose x hx using h1
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin {c // D.endsAt (x c).1 = ∅}
  refine ⟨_, h, rfl, n, fun k => x (f.symm k), fun k l hkl => ?_, fun y => ?_, rfl⟩
  · rw [← ConnectedComponents.coe_eq_coe', hx, hx] at hkl
    exact f.symm.injective (Subtype.ext hkl.symm)
  · have h2 : D.endsAt y = D.endsAt (x (ConnectedComponents.mk y)).1 := by
      rw [endsAt, endsAt, ConnectedComponents.coe_eq_coe.1 (hx (ConnectedComponents.mk y))]
    simp_rw [h2, ← ConnectedComponents.coe_eq_coe', hx]
    exact ⟨fun h => ⟨f ⟨_, h⟩, by simp⟩, fun ⟨k, hk⟩ => hk ▸ (f.symm k).2⟩

end StatementNotions.OpenModuli.SurfaceFamily

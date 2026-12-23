/-
Every closed spin 3-manifold has exactly one Rokhlin invariant.
-/
import Canon.Lemmas.Links2.Proofs.Rokhlin.Spin

/-!
# The Rokhlin invariant of a closed spin 3-manifold is well defined

The Rokhlin invariant of a spin structure on a connected closed oriented 3-manifold is the signature
modulo sixteen of a compact spin 4-manifold that it bounds.  Such a 4-manifold exists, and by
Rokhlin's theorem all of them have the same signature modulo sixteen.

## Main results

* `Manifold3.existsUnique_isRokhlinInvariant`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **The Rokhlin invariant is well defined**: a spin structure on a connected closed oriented
3-manifold has exactly one Rokhlin invariant modulo sixteen. -/
theorem existsUnique_isRokhlinInvariant {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.SpinStructureB o p₀) : ∃! m : ZMod 16, IsRokhlinInvariant σ m := by
  let N : Canon.ClosedOrientedManifold 3 :=
    BordismB.ClosedOrientedManifold.toOther ⟨M, o⟩
  have : ConnectedSpace N.carrier := inferInstanceAs (ConnectedSpace M)
  obtain ⟨-, ν, -, hν, -⟩ := Canon.kirbyMelvin_four_eq_sum_spin_proved N
  have h := Published2.Links.Rokhlin.isRokhlinInvariant_iff (M := N) (p₀ := p₀) σ
  exact ⟨_, (h _).2 ((hν _ _).2 rfl), fun m hm => (hν _ _).1 ((h m).1 hm)⟩

end Manifold3

/-
Every integral homology sphere has exactly one Rokhlin invariant.
-/
import Canon.Bridge.Proofs.Casson.AdditiveRokhlin

/-!
# The Rokhlin invariant of an integral homology sphere is well defined

The Rokhlin invariant modulo two of an integral homology 3-sphere is a relation between the
oriented manifold and a residue class, read on any compact spin 4-manifold that it bounds. Such a
4-manifold exists, its signature is divisible by eight, and the eighth has the same parity for all
of them, that of the Casson invariant.

## Main results

* `Manifold3.existsUnique_isRokhlinInvariantMod2`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **The Rokhlin invariant is well defined**: an oriented integral homology 3-sphere has exactly
one Rokhlin invariant modulo two. -/
theorem existsUnique_isRokhlinInvariantMod2 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : IsIntegralHomologySphere (𝓡 3) M) :
    ∃! c : ZMod 2, IsRokhlinInvariantMod2 o c := by
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_isCassonInvariant
  have h := Casson.isRokhlinInvariantMod2_iff_of_agree
    (lam := fun N _ _ _ _ oN hN =>
      have := hN.2.2.1
      f (Canon.OrientedHomologySphere.ofBundled ⟨N, oN⟩ hN)) hf (fun _ _ => rfl) o hM
  exact ⟨_, (h _).2 rfl, fun c hc => (h c).1 hc⟩

end Manifold3

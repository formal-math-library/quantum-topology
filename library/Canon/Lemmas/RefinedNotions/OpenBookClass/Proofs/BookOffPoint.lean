/-
Supporting open books whose binding misses a given point.
-/
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.ConnectedBinding
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedBook

/-!
# Open books off a point

Surgery on the binding of an open book of a based manifold needs a binding off the basepoint.  An
isotopy of the manifold moves the binding there, and the moved book supports the same structure.

## Main result

* `RefinedNotions.OpenBookClass.exists_supportingOpenBook_notMem`: the books.
-/

open Set Manifold3 FurtherProofs.ContactClass
open scoped Manifold ContDiff

namespace RefinedNotions.OpenBookClass

/-- **Supporting open books off a point** with connected binding and pages of large genus. -/
theorem exists_supportingOpenBook_notMem {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α) (w : M)
    (N : ℕ) : ∃ (K : Knot.Link (𝓡 3) M 1) (π : M → ℂ) (g : ℕ), IsSupportingOpenBook o α K π ∧
      N ≤ g ∧ Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 ∧ w ∉ range (K 0) := by
  obtain ⟨K, π, g, hK, hg, hP⟩ := HalfTwist.exists_supportingOpenBook_genus_ge hα N
  obtain ⟨p, hp⟩ : ∃ p, p ∉ range (K 0) := by
    obtain ⟨T, -⟩ := hK.2.1.2.2
    refine ⟨T 0 (0, 1), fun ⟨t, ht⟩ => zero_ne_one (α := ℂ) ?_⟩
    exact (T.injective' 0 0 t 0 0 1 ((T.core' 0 t).trans ht)).2.1
  obtain ⟨Φ, ⟨ψ, hs, -, -, h0, h1, C, hC, -, hid⟩, rfl⟩ := Manifold.exists_isPush_apply_eq o
    isOpen_univ isPreconnected_univ (mem_univ p) (mem_univ w)
  have hmem (y : M) : y ∈ range (K.mapDiffeo (ψ 1) 0) ↔ (ψ 1).symm y ∈ range (K 0) := by
    simpa using mem_iUnion_range_mapDiffeo (L := K) (ψ 1) y
  refine ⟨K.mapDiffeo (ψ 1), π ∘ (ψ 1).symm, g,
    isSupportingOpenBook_mapDiffeo ⟨hs, Diffeomorph.ext h0, C, hC, hid⟩ hK, hg,
    hP.of_homeomorph ((ψ 1).symm.toHomeomorph.subtype fun y => ?_).symm, ?_⟩
  · exact and_congr_right' (not_congr (hmem y))
  · rw [hmem, ← h1, Diffeomorph.symm_apply_apply]
    exact hp

end RefinedNotions.OpenBookClass

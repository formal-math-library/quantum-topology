import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# An open set that is connected off finitely many curves is connected

Curves have empty interior in dimension at least two, so an open set lies in the closure of what
is left of it when curves are left out.

## Main results

* `Canon.isPreconnected_of_subset_union_curves`
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon

/-- An open set which, apart from countably many curves, is a preconnected set is preconnected. -/
theorem isPreconnected_of_subset_union_curves {n : ℕ} (hn : 1 < n) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    {U A : Set M} (hU : IsOpen U) (hA : IsPreconnected A) (hAU : A ⊆ U) {ι : Type*} [Countable ι]
    {c : ι → ℝ → M} (hc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 n) 1 (c i))
    (hsub : U ⊆ A ∪ ⋃ i, range (c i)) : IsPreconnected U := by
  refine hA.subset_closure hAU fun x hx => by_contra fun hxA => ?_
  have h0 : interior (U \ closure A) = ∅ :=
    interior_eq_empty_of_subset_curves (I := 𝓡 n) (γ := c) (s := fun _ => univ)
      (by rw [finrank_euclideanSpace_fin]; exact hn) (fun i t _ => hc i t) fun y hy => by
        simpa only [image_univ] using (hsub hy.1).resolve_left fun h => hy.2 (subset_closure h)
  rw [(hU.sdiff isClosed_closure).interior_eq] at h0
  exact (h0.subset ⟨hx, hxA⟩).elim

end Canon

end

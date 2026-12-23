import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldTop

/-!
# Top homology of manifolds with non-empty boundary

A manifold with an open collar attached has no boundary, retracts onto the manifold and is not
compact when the boundary is not empty. So a connected manifold with non-empty boundary has no
homology from the dimension on.

## Main results

* `Canon.subsingleton_singularHomology_of_manifoldBoundary_nonempty`
-/

noncomputable section

open Set Topology

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]

/-- A connected manifold with non-empty boundary has no homology from the dimension on. -/
theorem subsingleton_singularHomology_of_manifoldBoundary_nonempty {m : ℕ} [PreconnectedSpace M]
    (h : IsTopologicalManifoldWithBoundary (m + 1) M)
    (hb : (manifoldBoundary (m + 1) M).Nonempty) {i : ℕ} (hi : m ≤ i) :
    Subsingleton (singularHomology (i + 1) M) := by
  have := h.t2Space
  let := OpenCollarExtension.chartedSpace h
  have := OpenCollarExtension.preconnectedSpace (n := m + 1) (M := M)
  have := OpenCollarExtension.noncompactSpace hb
  have := subsingleton_singularHomology_of_noncompact
    (M := OpenCollarExtension (m + 1) M) (m := m) hi
  let r : C(OpenCollarExtension (m + 1) M, M) :=
    ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩
  refine ⟨fun a b ↦ ?_⟩
  have key : ∀ x, singularHomologyMap (i + 1) r
      (singularHomologyMap (i + 1) (OpenCollarExtension.incl (m + 1) M) x) = x := fun x ↦ by
    rw [← singularHomologyMap_comp, show r.comp (OpenCollarExtension.incl (m + 1) M) =
      ContinuousMap.id M from rfl, singularHomologyMap_id]
  rw [← key a, ← key b, Subsingleton.elim (singularHomologyMap (i + 1)
    (OpenCollarExtension.incl (m + 1) M) a)]

end Canon

end

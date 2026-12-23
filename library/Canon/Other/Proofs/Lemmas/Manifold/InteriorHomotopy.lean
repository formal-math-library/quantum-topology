import Canon.Other.Proofs.Lemmas.Manifold.PushInterior
import Mathlib.Topology.Homotopy.Equiv

/-!
# A compact manifold with boundary and its interior

The inclusion of the interior of a compact manifold with boundary is a homotopy equivalence, as
the manifold is pushed into its interior by a deformation of the identity which keeps the
interior invariant.
-/

noncomputable section

open Set

namespace Canon

/-- A compact manifold with boundary is homotopy equivalent to its interior. -/
theorem IsTopologicalManifoldWithBoundary.nonempty_homotopyEquiv_manifoldInterior {n : ℕ}
    [NeZero n] {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (h : IsTopologicalManifoldWithBoundary n M) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(manifoldInterior n M) M) := by
  obtain ⟨F, hF0, -, hFW, hF1⟩ := h.exists_push_into_interior isOpen_univ isCompact_univ subset_rfl
  let pushed : C(M, manifoldInterior n M) :=
    ⟨fun x ↦ ⟨F (1, x), hF1 x trivial⟩, (F.continuous.comp (by fun_prop)).subtype_mk _⟩
  exact ⟨{
    toFun := ⟨Subtype.val, continuous_subtype_val⟩
    invFun := pushed
    left_inv := ⟨(ContinuousMap.Homotopy.symm
      { toFun := fun q ↦ ⟨F (q.1, q.2.1), hFW q.1 q.2.1 q.2.2⟩
        continuous_toFun := (F.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun q ↦ Subtype.ext (hF0 q.1)
        map_one_left := fun q ↦ rfl })⟩
    right_inv := ⟨(ContinuousMap.Homotopy.symm
      { toContinuousMap := F
        map_zero_left := hF0
        map_one_left := fun q ↦ rfl })⟩ }⟩

end Canon

end

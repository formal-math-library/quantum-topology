import Canon.Other.Proofs.FiniteType.ThreeManifold.YEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TreeSurgery

/-!
# Surgeries of higher degree are surgeries of lower degree

A surgery of degree `m` is one surgery of every positive degree up to `m`, and may be made on a
tree. So `Y_m`-equivalence is finer than `Y_n`-equivalence for `1 ≤ n ≤ m`.

## Main results

* `Canon.IsYSurgery.exists_tree`
* `Canon.IsYSurgery.of_le`
* `Canon.IsYEquivalent.mono`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {m n : ℕ} {M N : ClosedOrientedManifold 3}

/-- A surgery of degree `m` is surgery on an allowable tree clasper with `m` nodes. -/
theorem IsYSurgery.exists_tree (h : IsYSurgery m M N) :
    ∃ G : GraphClasper M.orientation,
      G.IsTree ∧ G.IsAllowable ∧ G.numNodes = m ∧ G.IsSurgery N.orientation := by
  obtain ⟨G, hc, ha, rfl, hs⟩ := h
  exact GraphClasper.exists_isTree_isSurgery hc ha hs

/-- A surgery of degree `m` is a surgery of every positive degree up to `m`. -/
theorem IsYSurgery.of_le (hn : 1 ≤ n) (hnm : n ≤ m) (h : IsYSurgery m M N) : IsYSurgery n M N := by
  induction hnm with
  | refl => exact h
  | @step k hk ih =>
    refine ih ?_
    obtain ⟨T, hT, hTa, hTn, hTs⟩ := h.exists_tree
    have hk1 : n ≤ k := hk
    obtain ⟨G, hc, ha, hG, hs⟩ :=
      GraphClasper.exists_isSurgery_pred_numNodes hT hTa (by omega) hTs
    exact ⟨G, hc, ha, by omega, hs⟩

/-- `Y_m`-equivalent manifolds are `Y_n`-equivalent for `1 ≤ n ≤ m`. -/
theorem IsYEquivalent.mono (hn : 1 ≤ n) (hnm : n ≤ m) (h : IsYEquivalent m M N) :
    IsYEquivalent n M N := by
  induction h with
  | rel M N hr => exact .rel _ _ (hr.imp_left fun hs => hs.of_le hn hnm)
  | refl M => exact .refl M
  | symm M N _ ih => exact ih.symm
  | trans M N P _ _ ih ih' => exact ih.trans _ _ _ ih'

end Canon

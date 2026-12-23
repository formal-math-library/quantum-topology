import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.ChainClass

/-!
# The graph of cut systems is simply connected

On an oriented surface any two paths of maximal cut systems with the same ends are homotopic:
backwards on the number of curves kept, exact classes keeping curves are determined by their ends,
and every class is exact.

## Main results

* `CutVertex.isThin`
* `CutVertex.isHomotopic`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- Classes exact in any curves are determined by their ends. -/
theorem isThin (o : ManifoldOrientation (𝓡 2) F) (K : Set (Set F)) : IsThin n K := by
  induction hk : n - K.ncard using Nat.strong_induction_on generalizing K with
  | h k ih =>
    intro x y f g hf hg
    refine isThin_of_forall_insert o (fun c hc u v s t hs ht => ?_) f g hf hg
    have hsub := hs.subset_ranges.1
    have hfin : K.Finite := (finite_range _).subset hf.subset_ranges.1
    have hle : (insert c K).ncard ≤ n :=
      (ncard_le_ncard hsub (finite_range _)).trans u.ncard_ranges.le
    rw [ncard_insert_of_notMem hc hfin] at hle
    exact ih (n - (insert c K).ncard) (by rw [ncard_insert_of_notMem hc hfin]; omega) _ rfl s t
      hs ht

/-- Paths of cut systems with the same ends are homotopic. -/
theorem isHomotopic (o : ManifoldOrientation (𝓡 2) F) {p q : List (CutVertex n F)}
    (hp : IsPath p) (hq : IsPath q) (hhead : p.head? = q.head?)
    (hlast : p.getLast? = q.getLast?) : IsHomotopic p q :=
  isHomotopic_of_classes_eq
    (fun f g => isThin o ∅ f g (isExactIn_empty o f) (isExactIn_empty o g)) hp hq hhead hlast

end Canon.CutVertex

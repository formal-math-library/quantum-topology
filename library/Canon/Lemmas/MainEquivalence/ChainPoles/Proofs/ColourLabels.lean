import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepLabelSums
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReachedLabels

/-!
# The points at which a colour acts

A colour acts on a chain on a curve by a modification at the points with its labels.  Several labels
may have the same point.

## Main results

* `MainEquivalence.exists_eq_stepLabel`: the modification is at the labels of the colour.
* `MainEquivalence.finsum_stepLabel_eq`: sums over the labels with the same point.
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands LanglandsTheory.Hecke LanglandsStatement
  SatakeTheory.ModuleFibre

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The labels of the points of a chain at a node are those of the node. -/
theorem stepLabel_mem {σ : ModuleOperation.{u + 1}} (N : GlobalNode σ) (v : (curveFibre X G σ).obj)
    (t : StepLabel N v) : stepLabel N v t ∈ N.punctured := by
  obtain ⟨v, rfl⟩ := v
  exact congrArg GlobalNode.punctured (GlobalNode.lift_id N) ▸ t.down.2

variable {n s : ℕ} {e : Fin (n + 1) → Fin s}
  (v : (curveFibre X G (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj)

/-- **A colour acts at its labels.** -/
theorem exists_eq_stepLabel
    (t : StepLabel (reachedNode (mapOperation (colourAction.{u + 1} n e))) v) :
    ∃ i, e i = stepLabel _ v t := by
  obtain ⟨a, -, l, hl, i, hi⟩ := stepLabel_mem _ v t
  obtain rfl : e = l := Option.some.inj hl
  exact ⟨i, hi⟩

/-- **Sums over the points of a colour that lie together** are sums over its labels. -/
theorem finsum_stepLabel_eq {ν : Fin (n + 1) → ℤ} {p : Fin s → ℤ}
    (hp : ∀ j, p j = ∑ i with e i = j, ν i) {T : Type*} (q : Fin s → T) (c : T) :
    ∑ᶠ t ∈ {t | q (stepLabel (reachedNode _) v t) = c}, p (stepLabel (reachedNode _) v t) =
      ∑ᶠ i ∈ {i | q (e i) = c}, ν i := by
  classical
  rw [← Finset.coe_filter_univ, ← Finset.coe_filter_univ, finsum_mem_coe_finset,
    finsum_mem_coe_finset, Finset.sum_filter, Finset.sum_filter]
  refine (sum_stepLabel (reachedNode _) v fun t ↦ if q t = c then p t else 0).trans
    (finsum_reachedNode_colourAction fun j ↦ ?_)
  split_ifs with h
  · exact (hp j).trans (Finset.sum_congr rfl fun i hi ↦
      (if_pos ((congrArg q (Finset.mem_filter.1 hi).2).trans h)).symm)
  · exact (Finset.sum_eq_zero fun i hi ↦
      if_neg fun h' ↦ h ((congrArg q (Finset.mem_filter.1 hi).2).symm.trans h')).symm

end MainEquivalence

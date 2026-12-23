/-
The disjoint union of an oriented 4k-manifold with its reverse has signature zero.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.Manifold.TorusCubeCup

/-!
# A manifold and its reverse

For a manifold and the same manifold with the opposite orientation the exchange of the two
summands carries the fundamental cycle of the disjoint union to its negative, so the intersection
form is isometric to its negative.

## Main results

* `Manifold.isSignature_sum_neg_zero`.
-/

open Module AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {o : Orientation I M} {o' : Orientation I M'}

/-- **A manifold together with its reverse has signature zero.** -/
theorem isSignature_sum_neg_zero {k : ℕ} {z : singularChain M (2 * k + 2 * k)}
    (hz : IsFundamentalCycle o z) : IsSignature k (o.sum (-o)) 0 := by
  have hz' := hz.sum hz.neg_orientation
  obtain ⟨Q, hQ⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2 * k) hz'.2.1
  refine isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨_, Q, hz', hQ, ?_⟩
  have hσ : sigPos Q = sigNeg Q := by
    refine sigPos_eq_sigNeg_of_involution ⟨Sum.swap, continuous_sum_swap⟩ Sum.swap_swap
      (fun x hx => ?_) _ ?_ Q hQ
    · rw [ModelWithCorners.boundary_disjointUnion] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
    · show singularChainPush _ ⟨Sum.swap, continuous_sum_swap⟩ _ = _
      have h₁ := (singularChainPush_comp (2 * k + 2 * k)
        (⟨Sum.swap, continuous_sum_swap⟩ : C(M ⊕ M, M ⊕ M))
        (ContinuousMap.sumInl : C(M, M ⊕ M)) z).symm
      have h₂ := (singularChainPush_comp (2 * k + 2 * k)
        (⟨Sum.swap, continuous_sum_swap⟩ : C(M ⊕ M, M ⊕ M))
        (ContinuousMap.sumInr : C(M, M ⊕ M)) (-z)).symm
      rw [map_add, h₁, h₂, map_neg, map_neg, neg_add, neg_neg]
      exact add_comm _ _
  rw [hσ, sub_self]

end Manifold

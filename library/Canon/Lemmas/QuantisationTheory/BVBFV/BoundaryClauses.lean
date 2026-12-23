/-
The boundary spaces of states.
-/
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.Expansion
import Canon.Lemmas.FieldTheoryResults.BVBFV.StatePairing

/-!
# The spaces of states of closed polarised manifolds

The states on two complementary unions of components have all states as completed tensor product,
and the states are paired with those of the reversed orientation and exchanged parts.

## Main results

* `QuantisationTheory.BVBFV.supportedStates_univ`: the states on the whole manifold are all states.
* `QuantisationTheory.BVBFV.boundaryClauses`: both properties of the spaces of states.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

/-- The states on the whole manifold are all states. -/
theorem supportedStates_univ {ρ : Type} {deg : ρ → ℕ} (oN : Manifold.Orientation (𝓡 n) N) :
    supportedStates ι ρ aPart deg oN Set.univ = stateSpace ι aPart ρ deg oN := by
  refine inf_eq_left.2 fun F hF pre post inA I q α hα => ?_
  have hz : (0 : ℝ) • α = α := Subtype.ext (funext fun y => by simp [hα y (Set.mem_univ y)])
  have h := hF.1.2.1 pre post (Sum.inr (inA, I, q)) 0 α
  rw [Algebra.smul_def, map_zero, zero_mul] at h
  erw [hz] at h
  exact h

/-- **The spaces of states of a closed polarised manifold.**  The states on two complementary unions
of components are dense in all states, every state is a series of their products, and the states are
paired with those of the reversed manifold: any two have exactly one pairing, and a state whose
pairings all vanish has no principal part. -/
theorem boundaryClauses [Fintype ι] (hn : 1 ≤ n) (hA : IsClopen aPart)
    (oN : Manifold.Orientation (𝓡 n) N) :
    let H := supportedStates ι Empty aPart Empty.elim oN
    let H' := stateSpace ι aPartᶜ Empty Empty.elim (-oN)
    (∀ s, IsClopen s → IsDenseTensorProduct (H s) (H sᶜ) (H Set.univ) mul ∧
      ∀ F ∈ H Set.univ, ∃ (f : ℕ → H s) (g : ℕ → H sᶜ), ∀ l e,
        HasSum (fun i => (mul (f i).1 (g i).1 l).coeff e) ((F l).coeff e)) ∧
    ∀ F ∈ H Set.univ, (∀ G ∈ H', ∃! z, IsGaussianPairing oN F G z) ∧
      ((∀ G ∈ H', ∀ z, IsGaussianPairing oN F G z → z = 0) → IsPrincipalState oN F 0) := by
  intro H H'
  unfold H
  rw [supportedStates_univ]
  exact ⟨fun s hs => ⟨Union.isDenseTensorProduct_supportedStates hn oN hA hs, fun F hF =>
    StatementNotions.BVBFV.exists_hasSum_mul hn hA oN hF hs⟩, fun F hF =>
      ⟨fun G hG => existsUnique_isGaussianPairing hA hF hG, fun h =>
        isPrincipalState_zero_of_forall_isGaussianPairing hn hA hF h⟩⟩

end QuantisationTheory.BVBFV

end

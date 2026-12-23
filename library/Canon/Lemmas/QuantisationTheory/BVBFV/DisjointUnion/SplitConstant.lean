/-
The constant of two graphs side by side.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitGraph
import Mathlib.Data.Fintype.Sort

/-!
# The constant of two graphs side by side

The constants of two graphs side by side multiply and their powers of `ħ` add.

## Main definitions

* `QuantisationTheory.BVBFV.Union.patternEquiv`: the numbering of the vertices by an assignment.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- The numbering of the bulk vertices by an assignment: those in `s` first. -/
abbrev patternEquiv {K : ℕ} (s : Finset (Fin K)) : Fin s.card ⊕ Fin sᶜ.card ≃ Fin K :=
  finSumEquivOfFinset rfl rfl

variable {n : ℕ} {ι : Type}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {V : Interaction n M ι} {G : GaugeData n M N}
  {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The constants of two graphs side by side multiply and their powers of `ħ` add. -/
theorem graphConstant_splitGraph (h₁ : IsGraph V G _ R Q₁) :
    graphConstant (splitGraph L e Q₁ Q₂) = graphConstant Q₁ * graphConstant Q₂ ∧
      graphExponent (splitGraph L e Q₁ Q₂) = graphExponent Q₁ + graphExponent Q₂ := by
  have hK : a + o = K := by simpa using Fintype.card_congr e
  have hblock : ∀ u, blockAt G l (L.vertexEquiv u) =
      Sum.elim (blockAt G S) (blockAt G R) u := by
    rintro (u | u)
    · exact L.inner.blockAt_vertex u
    · exact L.outer.blockAt_vertex u
  constructor
  · simp only [graphConstant, edgeCount_splitGraph L e h₁, pow_add]
    rw [← L.vertexEquiv.prod_comp, Fintype.prod_sum_type, show Complex.I ^ K =
      Complex.I ^ o * Complex.I ^ a by rw [← pow_add, Nat.add_comm o a, hK]]
    simp only [hblock, Sum.elim_inl, Sum.elim_inr]
    ring
  · simp only [graphExponent, edgeCount_splitGraph L e h₁]
    rw [← L.vertexEquiv.sum_comp, Fintype.sum_sum_type,
      show (K : ℤ) = a + o by exact_mod_cast hK.symm]
    simp only [hblock, Sum.elim_inl, Sum.elim_inr]
    push_cast
    ring

end QuantisationTheory.BVBFV.Union

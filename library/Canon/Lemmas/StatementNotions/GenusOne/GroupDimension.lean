/-
The dimension of a classical group from a longest word of its Weyl group.
-/
import Canon.AffineGroup.LieAlgebra
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FrameDecomposition
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Normalizer
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame

/-!
# The dimension of a classical group

A longest word of the Weyl group has one letter for each positive root. So the dimension of the
group is twice its length more than the rank of the lattice of the weights.

## Main results

* `QuantumGroup.CartanDatum.IsLongestWord.ncard_roots`: the number of the roots.
* `StatementNotions.GenusOne.finrank_lieAlgebra_classicalFunctions`
-/

open Module

/-- There are twice as many roots as letters in a longest word. -/
theorem QuantumGroup.CartanDatum.IsLongestWord.ncard_roots {I : Type*} [Fintype I]
    {C : CartanDatum I} {w : List I} (hw : C.IsLongestWord w) (hC : C.IsFiniteType) :
    C.roots.ncard = 2 * w.length := by
  have h1 : C.roots = C.positiveRoots ∪ Neg.neg '' C.positiveRoots := by
    ext β
    refine ⟨fun hβ => ?_, ?_⟩
    · obtain h | h := hC.nonneg_or_nonpos_of_mem_roots hβ
      · exact .inl ⟨hβ, h⟩
      · exact .inr ⟨-β, ⟨neg_mem_roots hβ, neg_nonneg.2 h⟩, neg_neg β⟩
    · rintro (h | ⟨γ, h, rfl⟩)
      exacts [h.1, neg_mem_roots h.1]
  have h2 : Disjoint C.positiveRoots (Neg.neg '' C.positiveRoots) := by
    refine Set.disjoint_left.2 ?_
    rintro _ h ⟨γ, h', rfl⟩
    exact ne_zero_of_mem_roots h'.1 (le_antisymm (neg_nonneg.1 h.2) h'.2)
  have h3 : C.positiveRoots.ncard = w.length := by
    rw [Set.ncard, ← hw.length_eq_encard_positiveRoots, ENat.toNat_natCast]
  rw [h1, Set.ncard_union_eq h2 hC.finite_positiveRoots (hC.finite_positiveRoots.image _),
    Set.ncard_image_of_injective _ neg_injective, h3, two_mul]

/-- **The dimension of a classical group** from a longest word of its Weyl group. -/
theorem StatementNotions.GenusOne.finrank_lieAlgebra_classicalFunctions {I : Type} [Fintype I]
    [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (G : QuantumGroup.ReductiveDatum I Λ) {w : List I} (hw : G.cartan.IsLongestWord w) :
    finrank ℂ (AffineGroup.lieAlgebra ℂ (ChainFactorization.ClassicalFunctions G)) =
      2 * w.length + finrank ℤ Λ := by
  have := G.isFiniteType.finite_roots.to_subtype
  have := ShortProofs.GoodLocus.finiteType_classicalFunctions G
  obtain ⟨φ, -, ⟨T⟩⟩ := CommutingPairs.exists_triangularFrame G
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  rw [← hw.ncard_roots G.isFiniteType, add_comm, ← Nat.card_coe_set_eq]
  exact F.finrank_pointDerivation

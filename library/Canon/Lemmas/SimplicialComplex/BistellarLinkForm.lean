/-
Bistellar pairs in link form.
-/
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Bistellar moves and links

A pair `(A, B)` supports a bistellar move exactly when the link of `A` is the complex of nonempty
proper subsets of `B`, so a move of dimension `n` is a flip along such a pair with `n + 2`
vertices.

* `PreAbstractSimplicialComplex.isBistellarPair_iff`: pairs by links.
* `PreAbstractSimplicialComplex.isBistellarMoveOfDim_iff`: moves by pairs.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- A bistellar pair is a simplex `A` and a non-simplex `B` disjoint from it such that the link of
`A` consists of the nonempty proper subsets of `B`. -/
theorem isBistellarPair_iff {K : PreAbstractSimplicialComplex V} {A B : Finset V} :
    K.IsBistellarPair A B ↔ A ∈ K.faces ∧ B.Nonempty ∧ Disjoint A B ∧ B ∉ K.faces ∧
      (K.link A).faces = {t : Finset V | t.Nonempty ∧ t ⊂ B} := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hd =>
    and_congr_right fun _ => ⟨fun h => Set.ext fun t => ?_, fun h t ht htA => ?_⟩
  · refine ⟨fun ⟨ht, hdt, hu⟩ => ⟨ht, (h t ht hdt.symm).1 (by rwa [Finset.union_comm])⟩,
      fun ⟨ht, hs⟩ => ?_⟩
    have hdt : Disjoint A t := hd.mono_right hs.subset
    exact ⟨ht, hdt.symm, Finset.union_comm A t ▸ (h t ht hdt).2 hs⟩
  · rw [Set.ext_iff] at h
    rw [Finset.union_comm]
    exact ⟨fun hu => ((h t).1 ⟨ht, htA.symm, hu⟩).2, fun hs => ((h t).2 ⟨ht, hs⟩).2.2⟩

/-- A bistellar move of dimension `n` is the flip along a bistellar pair with `n + 2` vertices. -/
theorem isBistellarMoveOfDim_iff {n : ℕ} {K L : PreAbstractSimplicialComplex V} :
    K.IsBistellarMoveOfDim n L ↔ ∃ A B : Finset V, K.IsBistellarPair A B ∧
      A.card + B.card = n + 2 ∧ L = K.bistellarFlip A B := by
  simp only [IsBistellarMoveOfDim, isBistellarPair_iff, and_assoc]

end PreAbstractSimplicialComplex

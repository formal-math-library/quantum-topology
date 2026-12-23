import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Fold

/-!
# Replacing a commutator of pure braids is a C_k-equivalence

The braids that a `C_k`-equivalence does not see form normal subgroups closed under folding, which
contain the braids of trees of degree `k`, so they contain the `k`-th term of the lower central
series of every pure braid group.
-/

open scoped Manifold ContDiff

namespace Canon.ProperLink

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {o : ManifoldOrientation J M} {k : ℕ} {L L' : ProperLink J M c a}

/-- `P'_k`-equivalent links are `C_k`-equivalent. -/
theorem IsPkPrimeEquivalent.isCkEquivalent (h : IsPkPrimeEquivalent o k L L') :
    IsCkEquivalent o k L L' := by
  obtain ⟨g, g', hg, hg', n, w, hw, hmem, hr⟩ := h
  have hneg := BraidGroup.mem_of_mem_lowerCentralSeries
    (BraidWord.isFoldClosed_negligibleSubgroup o (IsTreeCkMove (c := c) (a := a) o k))
        (fun m h x hx =>
      BraidWord.isNegligible_inclusion h hx.isPure fun g g' hr =>
        .rel _ _ (Or.inl ⟨g, g', .refl _, .refl _, x, hx, Or.inl hr⟩)) hmem
  exact .trans _ _ _ (.rel _ _ (Or.inr hg))
    (.trans _ _ _ (.symm _ _ (hneg.2 w rfl g' g hr)) (.rel _ _ (Or.inr hg')))

end Canon.ProperLink

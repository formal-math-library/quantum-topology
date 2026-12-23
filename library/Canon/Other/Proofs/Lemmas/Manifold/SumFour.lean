import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation

/-!
# Exchanging the middle parts of a disjoint union of four

The diffeomorphism `(A ⊕ B) ⊕ (C ⊕ D) → (A ⊕ C) ⊕ (B ⊕ D)` and its orientation.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (A B C D : Type*) [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I 1 D]

omit [FiniteDimensional ℝ E] [IsManifold I 1 A] [IsManifold I 1 B] [IsManifold I 1 C]
  [IsManifold I 1 D] in
/-- The diffeomorphism that exchanges the middle two of four parts. -/
def diffeomorphSumFour (n : ℕ∞ω) : Diffeomorph I I ((A ⊕ B) ⊕ (C ⊕ D)) ((A ⊕ C) ⊕ (B ⊕ D)) n where
  toFun := Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr)
  invFun := Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr)
  left_inv := by rintro ((a | b) | (c | d)) <;> rfl
  right_inv := by rintro ((a | c) | (b | d)) <;> rfl
  contMDiff_toFun :=
    (ContMDiff.inl.sumMap ContMDiff.inl).sumElim (ContMDiff.inr.sumMap ContMDiff.inr)
  contMDiff_invFun :=
    (ContMDiff.inl.sumMap ContMDiff.inl).sumElim (ContMDiff.inr.sumMap ContMDiff.inr)

/-- The exchange of the middle two of four parts preserves orientations. -/
theorem isOrientationPreserving_diffeomorphSumFour {oA : ManifoldOrientation I A}
    {oB : ManifoldOrientation I B} {oC : ManifoldOrientation I C} {oD : ManifoldOrientation I D}
    {n : ℕ∞ω} :
    IsOrientationPreserving ((oA.sum oB).sum (oC.sum oD)) ((oA.sum oC).sum (oB.sum oD))
      (diffeomorphSumFour I A B C D n) :=
  .sumElim
    (.sumMap (oA.isOrientationPreserving_inl oC) (oB.isOrientationPreserving_inl oD)
      mdifferentiableAt_inl mdifferentiableAt_inl)
    (.sumMap (oA.isOrientationPreserving_inr oC) (oB.isOrientationPreserving_inr oD)
      mdifferentiableAt_inr mdifferentiableAt_inr)
    ((ContMDiff.inl.sumMap ContMDiff.inl).mdifferentiable one_ne_zero)
    ((ContMDiff.inr.sumMap ContMDiff.inr).mdifferentiable one_ne_zero)

end Canon

end

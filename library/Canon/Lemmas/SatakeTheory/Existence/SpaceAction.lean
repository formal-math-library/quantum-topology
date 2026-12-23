import Canon.Lemmas.SatakeTheory.Existence.KernelTensor

/-!
# Sheaves on the spaces over the tuples act on those on the middle spaces

A sheaf on a space over the tuples, pulled back to the middle spaces, is tensored with one there.
External products with half-twisted crystals and tensor products with a kernel are cases of this.

## Main definitions

* `SatakeTheory.spaceAction`: the action, as a map over the operators.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (V : Over (operationTuples X).left) (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The pullback of a sheaf on the space over the tuples, beside one on the middle spaces. -/
def actionPair : Limits.pullback (spaceSheaves.proj V) (middleSheaves.proj k H V) ⟶
    Limits.pullback (middleSheaves.proj k H V) (middleSheaves.proj k H V) :=
  pullback.lift (pullback.fst _ _ ≫ middleSheaves.fromSpace k H V) (pullback.snd _ _)
    (by rw [Category.assoc, middleSheaves.fromSpace_proj, pullback.condition])

variable (τ : PointwiseTensor (moduleFamilyProj k))

/-- **The action** of sheaves on a space over the tuples on those on the middle spaces. -/
def spaceAction : Limits.pullback (spaceSheaves.proj V) (middleSheaves.proj k H V) ⟶
    middleSheaves k H V :=
  actionPair V H ≫ sheafTensor _ _ τ

/-- The action lies over the operators. -/
theorem spaceAction_proj : spaceAction V H τ ≫ middleSheaves.proj k H V =
    pullback.snd _ _ ≫ middleSheaves.proj k H V := by
  rw [spaceAction, Category.assoc, sheafTensor_proj, actionPair, pullback.lift_fst_assoc,
    Category.assoc, middleSheaves.fromSpace_proj, pullback.condition]

/-- A sheaf on the space over the tuples beside the pullback of a half-twisted crystal. -/
def crystalPair : Limits.pullback (spaceSheaves.proj V) (automorphicFamily.proj k H X) ⟶
    Limits.pullback (spaceSheaves.proj V) (middleSheaves.proj k H V) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ (automorphicFamily k H X).ι ≫ middleSheaves.fromChains k H V)
    (by
      rw [Category.assoc, Category.assoc, middleSheaves.fromChains_proj]
      exact pullback.condition)

/-- External products are actions on pullbacks of half-twisted crystals. -/
theorem crystalPair_spaceAction : crystalPair V H ≫ spaceAction V H τ = middleTensor V H τ := by
  rw [spaceAction, middleTensor, ← Category.assoc]
  refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
  · simp only [actionPair, middlePair, crystalPair, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
  · simp only [actionPair, middlePair, crystalPair, Category.assoc, pullback.lift_snd]

end SatakeTheory

end

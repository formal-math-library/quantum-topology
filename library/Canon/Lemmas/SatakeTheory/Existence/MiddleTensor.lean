import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.SectionTensor
import Canon.Lemmas.SatakeTheory.Existence.MiddleSpace

/-!
# External products on the middle spaces of kernels

The tensor product of a sheaf on a space over the tuples, for instance of a bundle of
representations, with a half-twisted crystal on the local Hecke spaces is a sheaf on the middle
spaces.

## Main definitions

* `SatakeTheory.spaceSheaves`: the sheaves on a space over the tuples.
* `SatakeTheory.middleTensor`: the external product, as a map over the operators.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

section Tensor

variable {k : Type u} [Field k] [CharZero k] {W : SSet.{u + 1}}
  (ω : W ⟶ nerve FactorisationOperation.{u + 1}) (a : W ⟶ animatedAlgebras k)
  (τ : PointwiseTensor (moduleFamilyProj k))

/-- The tensor product of sheaves on the spaces of the operations, over the operators. -/
def sheafTensor :
    Limits.pullback (sheafFamily.proj ω a) (sheafFamily.proj ω a) ⟶ sheafFamily ω a :=
  have := quasicategory_dgAlgebra k
  FamilyTransform.tensor _ _ τ (isCoCartesianFibration_moduleFamilyProj k)

/-- The tensor product lies over the operators. -/
@[reassoc]
theorem sheafTensor_proj :
    sheafTensor ω a τ ≫ sheafFamily.proj ω a = pullback.fst _ _ ≫ sheafFamily.proj ω a :=
  have := quasicategory_dgAlgebra k
  FamilyTransform.tensor_proj _ _ τ (isCoCartesianFibration_moduleFamilyProj k)

end Tensor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (V : Over (operationTuples X).left)

/-- The sheaves on a space over the tuples, over the operators. -/
abbrev spaceSheaves : SSet.{u + 1} :=
  sheafFamily (V.hom ≫ operationTuples.toOperation X) (V.hom ≫ operationTuples.toAlgebras X)

/-- The projection of these sheaves to the operators. -/
abbrev spaceSheaves.proj : spaceSheaves V ⟶ nerve FactorisationOperad.{u + 1} :=
  sheafFamily.proj _ _

variable (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The pullbacks of a sheaf on the space over the tuples and of a half-twisted crystal to the
middle spaces. -/
def middlePair : Limits.pullback (spaceSheaves.proj V) (automorphicFamily.proj k H X) ⟶
    Limits.pullback (middleSheaves.proj k H V) (middleSheaves.proj k H V) :=
  pullback.lift (pullback.fst _ _ ≫ middleSheaves.fromSpace k H V)
    (pullback.snd _ _ ≫ (automorphicFamily k H X).ι ≫ middleSheaves.fromChains k H V)
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, middleSheaves.fromSpace_proj,
        middleSheaves.fromChains_proj]
      exact pullback.condition)

/-- **The external product** on the middle spaces of a sheaf on a space over the tuples and a
half-twisted crystal on the local Hecke spaces. -/
def middleTensor (τ : PointwiseTensor (moduleFamilyProj k)) :
    Limits.pullback (spaceSheaves.proj V) (automorphicFamily.proj k H X) ⟶ middleSheaves k H V :=
  middlePair V H ≫ sheafTensor _ _ τ

/-- The external product lies over the operators. -/
theorem middleTensor_proj (τ : PointwiseTensor (moduleFamilyProj k)) :
    middleTensor V H τ ≫ middleSheaves.proj k H V = pullback.fst _ _ ≫ spaceSheaves.proj V := by
  rw [middleTensor, Category.assoc, sheafTensor_proj, middlePair, pullback.lift_fst_assoc,
    Category.assoc, middleSheaves.fromSpace_proj]

end SatakeTheory

end

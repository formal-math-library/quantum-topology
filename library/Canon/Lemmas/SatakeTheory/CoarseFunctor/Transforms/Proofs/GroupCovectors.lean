import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# Covectors on products with a group

A covector of an affine scheme has a value on each tangent vector of the scheme.  On the product of
the scheme with a group there are the tangent vectors along the group, which are translates of
tangent vectors at the unit.

## Main definitions

* `SatakeTheory.Transforms.tangentValue`: the value of a covector on a tangent vector.
* `SatakeTheory.Transforms.groupPair`: the points of a product with a group.
* `SatakeTheory.Transforms.groupDirection`: the tangent vectors along the group.
* `SatakeTheory.Transforms.IsAlgebraCovector`: the covectors of a crystal on an affine scheme.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open ClassicalLanglands DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open PositiveGradedBialgebra (pointHom)
open scoped TensorProduct

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

section Points

variable {A K : CommAlgCat.{u} k}

/-- A map of algebras as a point of the spectrum. -/
abbrev algPoint (φ : A ⟶ K) : (schemePoints (testScheme A)).obj := ⟨K, testHom φ⟩

/-- **The value of a covector of an affine scheme** on a tangent vector. -/
def tangentValue {φ : A ⟶ K} (ξ : Covector (algPoint φ)) (d : A ⟶ dual K) (hd : d ≫ dualπ K = φ) :
    K :=
  ξ.toFun (w := algPoint (𝟙 A)) ⟨φ, (PuncturedDiscData.testHom_comp (𝟙 A) φ).symm.trans
    (congrArg testHom (Category.id_comp φ))⟩ (dualTangent d hd)

end Points

/-- The functions on a product with a group. -/
def withGroup (A : CommAlgCat.{u} k) (H : Type u) [CommRing H] [Algebra k H] : CommAlgCat.{u} k :=
  .of k (A ⊗[k] H)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {A K : CommAlgCat.{u} k}

/-- A point of a product with a group. -/
def groupPair (s : A ⟶ K) (g : Points k H K) : withGroup A H ⟶ K :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift s.hom (pointHom g) fun _ _ ↦ .all _ _)

/-- The component in the group of a point of a product. -/
def groupPart (φ : withGroup A H ⟶ K) : Points k H K :=
  Points.ofAlgHom k H (φ.hom.comp Algebra.TensorProduct.includeRight)

/-- The other component. -/
def basePart (φ : withGroup A H ⟶ K) : A ⟶ K :=
  CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft) ≫ φ

/-- The tangent vector at a point of a product with a group of a tangent vector at the unit, moved
by the point of the group. -/
def groupDirection (φ : withGroup A H ⟶ K) (v : tangentSpace k H K) :
    withGroup A H ⟶ dual K :=
  groupPair (basePart φ ≫ dualι K) (pointsMap k H (inlAlgHom k K) (groupPart φ) * tangentPoint v)

theorem groupDirection_comp (φ : withGroup A H ⟶ K) (v : tangentSpace k H K) :
    groupDirection φ v ≫ dualπ K = φ := by
  have h₁ : pointsMap k H (fstAlgHom k K) (tangentPoint v) = 1 :=
    Points.toAlgHom_injective (AlgHom.ext fun x ↦ by
      simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, Points.toAlgHom_one_apply])
  have h₂ : pointsMap k H (fstAlgHom k K) (pointsMap k H (inlAlgHom k K) (groupPart φ)) =
      groupPart φ := Points.toAlgHom_injective (AlgHom.ext fun x ↦ by
    simp [Points.toAlgHom_pointsMap])
  have h : pointsMap k H (fstAlgHom k K)
      (pointsMap k H (inlAlgHom k K) (groupPart φ) * tangentPoint v) = groupPart φ := by
    rw [map_mul, h₁, h₂, mul_one]
  refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ ?_)
    (AlgHom.ext fun a ↦ ?_))
  · refine (congrArg (fstAlgHom k K)
      (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) a 1)).trans ?_
    rw [map_one, mul_one]
    rfl
  · refine (congrArg (fstAlgHom k K)
      (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) 1 a)).trans ?_
    rw [map_one, one_mul]
    exact congrArg (fun g ↦ pointHom g a) h

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The covectors of a crystal with action on an affine scheme, over algebraically closed fields. -/
def IsAlgebraCovector {B : Type u} [CommRing B] [Algebra k B]
    {M : Crystals (schemePoints (testScheme A))} (α : B →ₐ[k] End M) {φ : A ⟶ K}
    (ξ : Covector (algPoint φ)) : Prop :=
  MainEquivalence.IsCovectorOf (mapAction (Crystals.toStable (schemePoints (testScheme A))) α) ξ

end SatakeTheory.Transforms

end

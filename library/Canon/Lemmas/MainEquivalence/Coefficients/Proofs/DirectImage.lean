import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Direct images of modules over the operators

Derived inverse image along a map of smooth algebras has a right adjoint, the direct image. It is
exact, and direct images compose. With the inverse image of left modules, which keeps functions in
degree zero, the direct image of a module along a smooth map is its relative de Rham complex with
the module itself in degree zero.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.directImage`: the direct image.
* `SatakeTheory.CoarseFunctor.Joint.directImageAdjunction`: it is right adjoint to the inverse image.
* `SatakeTheory.CoarseFunctor.Joint.directImageComp`: composites.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits Triangulated

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B C : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [CommRing C] [Algebra k C]

instance isTriangulated_derivedPullback (f : A →ₐ[k] B) : (derivedPullback f).IsTriangulated :=
  (exists_exact_isInverseImageAlong f).choose_spec.choose_spec.1

instance preservesCoproducts_derivedPullback (f : A →ₐ[k] B) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (derivedPullback f) :=
  (exists_exact_isInverseImageAlong f).choose_spec.choose_spec.2.1 J

instance isLeftAdjoint_derivedPullback (f : A →ₐ[k] B) : (derivedPullback f).IsLeftAdjoint :=
  isLeftAdjoint_of_compact_generators.{u} (F := derivedPullback f)
    (fun _ : PUnit => (DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of (differentialOperators k A) (differentialOperators k A)))
    (fun _ => DerivedCategory.factorsFiniteSums_free)
    fun _ h => DerivedCategory.isZero_of_free_shift (h PUnit.unit)

/-- **The direct image** of complexes of modules over the operators. -/
def directImage (f : A →ₐ[k] B) : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k A)) :=
  (derivedPullback f).rightAdjoint

/-- It is right adjoint to the derived inverse image. -/
def directImageAdjunction (f : A →ₐ[k] B) : derivedPullback f ⊣ directImage f :=
  Adjunction.ofIsLeftAdjoint _

instance (f : A →ₐ[k] B) : (directImage f).CommShift ℤ :=
  (directImageAdjunction f).rightAdjointCommShift ℤ

instance (f : A →ₐ[k] B) : (directImageAdjunction f).CommShift ℤ :=
  (directImageAdjunction f).commShift_of_leftAdjoint ℤ

instance isTriangulated_directImage (f : A →ₐ[k] B) : (directImage f).IsTriangulated :=
  (directImageAdjunction f).isTriangulated_rightAdjoint

variable [Algebra.Smooth k B] [Algebra.Smooth k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C)

/-- Derived inverse images compose. -/
def derivedPullbackComp :
    derivedPullback f ⋙ derivedPullback g ≅ derivedPullback (g.comp f) :=
  ((isInverseImageAlong_derivedPullback f).nonempty_comp_iso rfl
    (isInverseImageAlong_derivedPullback g) (isInverseImageAlong_derivedPullback _)).some

/-- Direct images compose. -/
def directImageComp : directImage (g.comp f) ≅ directImage g ⋙ directImage f :=
  conjugateIsoEquiv (directImageAdjunction (g.comp f))
    ((directImageAdjunction f).comp (directImageAdjunction g)) (derivedPullbackComp f g)

end SatakeTheory.CoarseFunctor.Joint

end

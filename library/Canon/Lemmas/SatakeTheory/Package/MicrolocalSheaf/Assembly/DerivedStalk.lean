import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Stalks, supports and restriction on derived categories of sheaves

On the derived category of sheaves of modules being zero and being an isomorphism are checked on
derived stalks. An object whose stalks vanish outside an open subspace is the extension by zero of
its restriction, so morphisms out of it are those of the restrictions.
-/

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace SatakePackage.CategoryTheory

/-- The identity functor induces the identity functor of the derived category. -/
def Functor.mapDerivedId {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] :
    (𝟭 A).mapDerivedCategory ≅ 𝟭 (DerivedCategory A) :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 (DerivedCategory A)) :=
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents fun K ↦
        HomologicalComplex.Hom.isoOfComponents fun _ ↦ Iso.refl _) _⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

end SatakePackage.CategoryTheory

import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.PointExt
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.Unit
import Canon.Lemmas.SatakeTheory.RankOne.IndProper.PointCohomology.ScalarPullback

/-!
# The point clause from crystals on smooth schemes

Where crystals on smooth separated schemes of finite type localise the complexes of D-modules, the
pushforward of the unit of a prestack with smooth proper underlying scheme to the point has the
de Rham cohomology of the scheme, shifted by twice the dimension, once that cohomology is symmetric
about the dimension.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory (IsUnitObject)

noncomputable section

namespace SatakeTheory.RankOne.PointCohomology

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable (k : Type u) [Field k]

attribute [local instance] sectionsAlgebra

/-- The global functions on a scheme isomorphic to `Spec k` are the constants. -/
theorem bijective_smul_id_structureModule_of_isIso
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsIso X.hom] :
    Function.Bijective fun a : k => a • 𝟙 (structureModule X) := by
  have hs : Function.Bijective (algebraMap k Γ(X.left, ⊤)) := by
    change Function.Bijective ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      X.hom.appLE ⊤ ⊤ le_top).hom
    have : IsIso (X.hom.appLE ⊤ ⊤ le_top) := by
      change IsIso (X.hom.appLE ⊤ (X.hom ⁻¹ᵁ ⊤) le_rfl)
      rw [← X.hom.app_eq_appLE]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso
      ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top)
  have : Nontrivial Γ(X.left, ⊤) := hs.1.nontrivial
  exact ClassicalLanglands.bijective_smul_id_structureModule (X := X) hs.2

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

end SatakeTheory.RankOne.PointCohomology

end

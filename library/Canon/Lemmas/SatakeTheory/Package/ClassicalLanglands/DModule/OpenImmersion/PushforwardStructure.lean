import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.TransferLeft

/-!
# The pushforward of D-modules along an isomorphism

Along an open immersion the pushforward through the transfer bimodule is the pushforward of
sections; along a surjective one, so along an isomorphism, it takes functions to functions.

## Main results

* `ClassicalLanglands.pushforwardDModuleOpenIso`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {V Y : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth Y.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]

attribute [local instance] sectionsAlgebra

omit [CharZero k] [Smooth V.hom] [Smooth Y.hom] in
/-- `D_V`-modules are recovered from their germs. -/
theorem isIso_unit_toGermModulesAdjunction : IsIso (toGermModulesAdjunction j).unit :=
  isIso_unit_pushforwardIsoAdjunction (operatorsGermsIso j).symm

/-- Along an open immersion the pushforward through the transfer bimodule is the pushforward of
sections. -/
def pushforwardDModuleOpenIso : pushforwardDModule j ≅ pushforwardDModules j :=
  Functor.isoWhiskerRight (sheafTensorTransferLeftIso j) _ ≪≫
    Functor.isoWhiskerLeft (toGermModules j) (pushforwardModulesOpenIso j).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (@asIso _ _ _ _ (toGermModulesAdjunction j).unit
            (isIso_unit_toGermModulesAdjunction j)).symm _ ≪≫
          (pushforwardDModules j).leftUnitor

end SatakePackage.ClassicalLanglands

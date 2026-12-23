import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorLeftUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorUnit

/-!
# Automorphisms of the functions act invertibly on all modules

Tensoring over the functions with an automorphism of the structure module gives an automorphism of
the identity functor of the D-modules, whose value at the structure module is that automorphism.

## Main results

* `LanglandsSatake.exists_natIso_app_structureModule`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- The two units agree at the functions. -/
theorem tensorFunctorLeftUnit_app_structureModule :
    (tensorFunctorLeftUnit (X := X)).hom.app (structureModule X) =
      (tensorFunctorUnit (X := X)).hom.app (structureModule X) :=
  SheafOfModules.hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
    refine (stalkAb_map_tensorFunctorLeftUnit (structureModule X) x t).trans ?_
    refine Eq.trans ?_ (stalkAb_map_tensorFunctorUnit (structureModule X) x t).symm
    obtain ⟨r, rfl⟩ : ∃ r, stalkStructureEquiv X x r = t := (stalkStructureEquiv X x).surjective t
    refine congrArg _ ?_
    change stalkOne X x ⊗ₜ (r • stalkOne X x) = (r • stalkOne X x) ⊗ₜ stalkOne X x
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- **Automorphisms of the functions act naturally and invertibly.** -/
theorem exists_natIso_app_structureModule (f : structureModule X ≅ structureModule X) :
    ∃ η : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ≅ 𝟭 _,
      η.hom.app (structureModule X) = f.hom := by
  let l := tensorFunctorLeftUnit (X := X)
  refine ⟨l ≪≫ (tensorFunctor X).mapIso f ≪≫ l.symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc]
  refine (Iso.comp_inv_eq (l.app (structureModule X))).2 ?_
  change l.hom.app (structureModule X) ≫ _ = f.hom ≫ l.hom.app (structureModule X)
  rw [tensorFunctorLeftUnit_app_structureModule]
  exact ((tensorFunctorUnit (X := X)).hom.naturality f.hom).symm

end SatakePackage.LanglandsSatake

end

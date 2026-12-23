import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionClass
import Mathlib.Tactic.Clean

/-!
# The pushforward along the identity

On D-modules the pushforward along the identity is isomorphic to the identity functor: it is fully
faithful and, the direct image of a composite being the composite of direct images, idempotent.

## Main results

* `LanglandsSatake.nonempty_pushforwardDModule_id_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.SixOperations

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The pushforward of modules along the identity is isomorphic to the identity functor. -/
theorem nonempty_pushforwardDModule_id_iso :
    Nonempty (pushforwardDModule (𝟙 X) ≅ 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
        zeta% clean% by
  let C := SheafOfModules.{u} (differentialOperatorSheaf X)
  have : IsClosedImmersion (𝟙 X : X ⟶ X).left := inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  let := HasDerivedCategory.standard C
  obtain ⟨e⟩ := nonempty_directImage_single_iso (𝟙 X)
  obtain ⟨ec₀⟩ := nonempty_directImage_comp_iso (𝟙 X) (𝟙 X)
  let ec : singleFunctor C 0 ⋙ directImage (𝟙 X) ⋙ directImage (𝟙 X) ≅
      singleFunctor C 0 ⋙ directImage (𝟙 X ≫ 𝟙 X) :=
    singleIsoOfMinus 0 ec₀
  let J := pushforwardDModule (𝟙 X)
  let h : (J ⋙ J) ⋙ singleFunctor C 0 ≅ J ⋙ singleFunctor C 0 :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft J e.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm (directImage (𝟙 X)) ≪≫
      Functor.associator _ _ _ ≪≫ ec ≪≫
      eqToIso (congrArg (fun f => singleFunctor C 0 ⋙ directImage f) (Category.id_comp (𝟙 X))) ≪≫ e
  have : J.Full := ⟨fun {A B} => (bijective_map_pushforwardDModule (𝟙 X) A B).2⟩
  have : J.Faithful := ⟨fun {A B} _ _ h => (bijective_map_pushforwardDModule (𝟙 X) A B).1 h⟩
  let hJ := Functor.FullyFaithful.ofFullyFaithful J
  exact ⟨NatIso.ofComponents (fun M => hJ.preimageIso
      ((Functor.fullyFaithfulCancelRight (singleFunctor C 0) h).app M)) fun f => hJ.map_injective
    (by simpa using (Functor.fullyFaithfulCancelRight (singleFunctor C 0) h).hom.naturality f)⟩

end SatakePackage.LanglandsSatake

end

import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedDModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.OperatorExtension

/-!
# Universal arrows to induced D-modules

Forgetting the action of differential operators is exact, and so is induction.  Hence the map from a
quasi-coherent module to the D-module that it induces stays universal in the derived categories.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isUniversalArrowTo_mapDerivedCategory`: the statement.
* `SatakeTheory.CoarseFunctor.isInducedDModule_operatorModule`: the operators are induced from the
  structure sheaf.
-/

universe w' w u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
open DerivedCategory (singleFunctor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- Induced D-modules are values of induction. -/
theorem nonempty_iso_induceQuasicoherent {L : (Scheme.Modules.qcProp X.left).FullSubcategory}
    {M : DModule X} (h : IsInducedDModule L.obj M) :
    Nonempty ((induceQuasicoherent X).obj L ≅ M) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := isInducedDModule_induceQuasicoherent X L
  obtain ⟨f, hf⟩ := (hu' M.obj).2 u
  have hf' : u' ≫ (forgetAction X).map f = u := hf
  have := Functor.IsUniversalArrowTo.isIso_of_comp (Φ := forgetAction X) (u := u') hu' (d := f)
    (hf'.symm ▸ hu)
  exact ⟨ObjectProperty.isoMk _ (asIso f)⟩

/-- **The map from a quasi-coherent module to the D-module that it induces** is universal in the
derived categories. -/
theorem exists_isUniversalArrowTo_mapDerivedCategory
    [HasDerivedCategory.{w'} (Scheme.Modules.qcProp X.left).FullSubcategory]
    [HasDerivedCategory.{w} (DModule X)] {L : (Scheme.Modules.qcProp X.left).FullSubcategory}
    {M : DModule X} (h : IsInducedDModule L.obj M) :
    ∃ η : (singleFunctor _ 0).obj L ⟶
        (forgetQuasicoherent X).mapDerivedCategory.obj ((singleFunctor _ 0).obj M),
      (forgetQuasicoherent X).mapDerivedCategory.IsUniversalArrowTo η := by
  obtain ⟨i⟩ := nonempty_iso_induceQuasicoherent h
  let j := ((induceQuasicoherent X).mapDerivedCategorySingleFunctor 0).app L ≪≫
    (singleFunctor _ 0).mapIso i
  exact ⟨_, (Functor.IsUniversalArrowTo.postcomp_iff j.hom _).2
    ((derivedInductionAdjunction X).isUniversalArrowTo_unit _)⟩

variable (X) in
/-- **The D-module of operators is induced** from the structure sheaf. -/
theorem isInducedDModule_operatorModule :
    IsInducedDModule (SheafOfModules.unit X.left.ringCatSheaf) (operatorModule X) := by
  let s : ((forgetAction X).obj (operatorModule X).obj).sections :=
    (operatorModule X).obj.unitHomEquiv (𝟙 _)
  refine ⟨((forgetAction X).obj (operatorModule X).obj).unitHomEquiv.symm s, fun N => ?_⟩
  refine (Function.Bijective.of_comp_iff' ((forgetAction X).obj N).unitHomEquiv.bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp N.unitHomEquiv.bijective
  refine Eq.trans ?_ (SheafOfModules.unitHomEquiv_comp_apply _ _).symm
  exact congrArg (SheafOfModules.sectionsMap ((forgetAction X).map f))
    (Equiv.apply_symm_apply _ s).symm

end SatakeTheory.CoarseFunctor

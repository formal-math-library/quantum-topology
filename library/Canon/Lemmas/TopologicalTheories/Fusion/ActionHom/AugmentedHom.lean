/-
Tensoring with a 1-morphism as a module transformation of augmented objects.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Augmented
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.RegularHom

/-!
# Tensoring with a 1-morphism on augmented objects

All cells and equations are those of the regular module.

* `FarTopology.Fusion.algActHom`: the module transformation.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  {x x' : B} (f : x ⟶ x')

/-- The comparison on augmented objects. -/
def algActComparison (c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (algActFunctor H x).χApp c m ≫
        (algModule MB μ η).actHom f (𝟙 ((algModule MB μ η).actObj c m)) ≅
      (algModule MB μ η).actHom (𝟙 c) ((algModule MB μ η).actHom f (𝟙 m)) ≫
        (algActFunctor H x').χApp c m :=
  TransMonad.isoMk (Twist.comparisonCell (ModuleTwoCategory.regular MB) β f c m.obj)

/-- **Tensoring with `f` on the left as a module transformation of augmented objects.** -/
def algActHom : algActFunctor (μ := μ) (η := η) H x ⟶ algActFunctor (μ := μ) (η := η) H x' where
  trans := actTrans (algModule MB μ η) f
  comparison c m := algActComparison H f c m
  comparison_naturality g y := by apply (regularActHom H f).comparison_naturality g y.1
  assoc_axiom c d m := by
    have h := (regularActHom H f).assoc_axiom c d m.obj
    simp only [bicategoricalComp, BicategoricalCoherence.iso,
      ActionData.actComp, ActionData.actHomIso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
    apply h
  unit_axiom m := by
    have h := (regularActHom H f).unit_axiom m.obj
    simp only [bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom] at h ⊢
    apply h

end FarTopology.Fusion

end

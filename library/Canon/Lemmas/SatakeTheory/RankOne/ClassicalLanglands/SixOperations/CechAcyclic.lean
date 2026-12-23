import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.AffineDirectImage

/-!
# The Čech resolution computes derived direct image

On a separated scheme the terms of the Čech complex, for finitely many affine opens, of a module
over a sheaf of rings that is quasi-coherent over `O_X` belong to the class adapted to direct
image along any morphism to a separated scheme. So the Čech complex computes the derived direct
image of such modules, for example of quasi-coherent D-modules.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {X : Scheme.{u}} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (ι : X.ringCatSheaf ⟶ R') (D : X.Opens) (M : SheafOfModules.{u} R')

/-- A scalar restricts to `D ⊓ W` before or after mapping it to `R'`. -/
lemma smul_extendFromOpen (W : X.Opens) (r : Γ(X, W))
    (x : Γ((toModules ι).obj M, D ⊓ W)) :
    (show Γ((toModules ι).obj M, D ⊓ W) from
      r • (show Γ((toModules ι).obj ((extendFromOpen D R').obj M), W) from x)) =
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r • x :=
  congrArg (fun a : R'.obj.obj (op (D ⊓ W)) ↦ a • (show M.val.obj (op (D ⊓ W)) from x))
    (ConcreteCategory.congr_hom (ι.hom.naturality (homOfLE (inf_le_right : D ⊓ W ≤ W)).op) r).symm

/-- Forgetting to `O_X`-modules commutes with extension from an open. -/
def toModulesExtendIso :
    (toModules ι).obj ((extendFromOpen D R').obj M) ≅
      Scheme.Modules.extendOpen D ((toModules ι).obj M) where
  hom := Scheme.Modules.homOfSections
    (M := (toModules ι).obj ((extendFromOpen D R').obj M))
    (fun W ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).symm.toAddMonoidHom)
    (fun {W V} h x ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) V).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((Scheme.Modules.extendEquiv_res h _).trans
        (congrArg (fun z ↦ ((toModules ι).obj M).res (inf_le_inf_left D h) z)
          (AddEquiv.apply_symm_apply _ _))).symm))
    (fun W r x ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((smul_extendFromOpen ι D M W r x).trans
        ((Scheme.Modules.extendEquiv_smul (M := (toModules ι).obj M) r
          ((Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).symm x)).trans
          (congrArg (fun z ↦ X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r • z)
            (AddEquiv.apply_symm_apply _ _))).symm)))
  inv := Scheme.Modules.homOfSections
    (M := Scheme.Modules.extendOpen D ((toModules ι).obj M))
    (N := (toModules ι).obj ((extendFromOpen D R').obj M))
    (fun W ↦ (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).toAddMonoidHom)
    (fun {W V} h x ↦ Scheme.Modules.extendEquiv_res h x)
    (fun W r x ↦ (Scheme.Modules.extendEquiv_smul r x).trans
      (smul_extendFromOpen ι D M W r _).symm)
  hom_inv_id := Scheme.Modules.hom_ext _ _ fun W ↦ by
    ext x
    exact (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).apply_symm_apply x
  inv_hom_id := Scheme.Modules.hom_ext _ _ fun W ↦ by
    ext x
    exact (Scheme.Modules.extendEquiv D ((toModules ι).obj M) W).symm_apply_apply x

end SatakeTheory.RankOne.ClassicalLanglands

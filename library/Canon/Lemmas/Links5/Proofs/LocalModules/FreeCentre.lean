/-
The half-braidings of free modules in the proofs are those of the free module functor.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.RightCentre
import Canon.Published5.FreeModuleCentre

/-!
# Free modules in the centre of the category of modules

Let `A` be a commutative algebra of a braided monoidal category.  The free module on an object `X`
passes every module by the braiding of `X`.  In `Published5.freeCentralFunctor` this is a
half-braiding of the category of right modules, in `Canon.ModuleCompletion.freeCentre` one of the
category of the idempotents of free modules.  A right module which is the image of an idempotent has
the same crossing in both.

## Main definitions

* `Links5.freeRightMinus A`: the functor from the free modules to the right modules, monoidal for
  the tensor product through the inverse braiding.

## Main results

* `Links5.freeCentralFunctor_β`: the half-braiding of the free module functor at the image of an
  idempotent of a free module is that of the proofs.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits BraidedCategory

namespace Links5

open Canon Canon.CentralAlgebra TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The half-braiding of a free module.**  Let the right module `M` be the image of an idempotent
`U` of a free module.  The half-braiding of the free module on `X` at `M` is that of
`Canon.ModuleCompletion.freeCentre` at `U`, for the reverse braiding, cut down by the idempotent. -/
theorem freeBraiding_eq_freeCentre_β (X : C) (U : ModuleCompletion (centralOf (RevBraided.of A)))
    {M : RightMod A} {j : M ⟶ (freeRight A).obj U.X} {r : (freeRight A).obj U.X ⟶ M}
    (hrj : r ≫ j = (freeRight A).map U.p) :
    RightMod.free A X ◁ r ≫ (Published5.freeBraiding X M).hom ≫ j ▷ RightMod.free A X =
      Functor.LaxMonoidal.μ (freeRight A) ⟨RevBraided.of X⟩ U.X ≫
        (freeRight A).map
          ((ModuleCompletion.freeCentre (RevBraided.of A) (RevBraided.of X)).2.β U).hom.f ≫
            Functor.OplaxMonoidal.δ (freeRight A) U.X ⟨RevBraided.of X⟩ := by
  let X' : FreeModule (centralOf (RevBraided.of A)) := ⟨RevBraided.of X⟩
  let W : C := U.X.of
  have h1 : ((ModuleCompletion.freeCentre (RevBraided.of A) (RevBraided.of X)).2.β U).hom.f =
      (FreeModule.braid X' U.X).hom ≫ U.p ▷ X' :=
    (ModuleCompletion.freeCentre_β_hom_f (RevBraided.of A) (RevBraided.of X) U).trans
      (FreeModule.braid_naturality_right X' U.p)
  have h2 : (Published5.freeBraiding X (RightMod.free A W)).hom =
      Functor.LaxMonoidal.μ (freeRight A) X' U.X ≫ (freeRight A).map (FreeModule.braid X' U.X).hom ≫
        Functor.OplaxMonoidal.δ (freeRight A) U.X X' := by
    refine (Iso.eq_comp_inv (RightMod.freeTensorIso A W X)).2 ?_ |>.trans (Category.assoc _ _ _)
    exact (Published5.freeTensorIso_map_braiding_inv (A := A) X W).symm
  have h3 : r ▷ RightMod.free A X ≫ j ▷ RightMod.free A X =
      (freeRight A).map U.p ▷ (freeRight A).obj X' :=
    (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ RightMod.free A X) hrj)
  have h4 : (Functor.LaxMonoidal.μ (freeRight A) X' U.X ≫
      (freeRight A).map (FreeModule.braid X' U.X).hom ≫
        Functor.OplaxMonoidal.δ (freeRight A) U.X X') ≫
          (freeRight A).map U.p ▷ (freeRight A).obj X' =
      Functor.LaxMonoidal.μ (freeRight A) X' U.X ≫
        (freeRight A).map ((FreeModule.braid X' U.X).hom ≫ U.p ▷ X') ≫
          Functor.OplaxMonoidal.δ (freeRight A) U.X X' := by
    rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      Functor.OplaxMonoidal.δ_natural_left]
  refine Eq.trans ?_ (h4.trans (congrArg (fun t => Functor.LaxMonoidal.μ (freeRight A) X' U.X ≫
    (freeRight A).map t ≫ Functor.OplaxMonoidal.δ (freeRight A) U.X X') h1.symm))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j ▷ RightMod.free A X)
    (Published5.freeBraiding_naturality X r)).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg₂ (· ≫ ·) h2 h3

variable (A) in
/-- The free modules as right modules, for the tensor product through the inverse braiding. -/
abbrev freeRightMinus : FreeModule (centralOf A) ⥤ RightMod A :=
  @freeRight C _ _ (reverseBraiding C) A _

variable (A) in
/-- The free modules as right modules, with the tensor product through the inverse braiding, form a
monoidal functor. -/
@[instance_reducible]
noncomputable def freeRightMinusMonoidal :
    @Functor.Monoidal _ _ _ _ _ (Published5.minusMonoidal A) (freeRightMinus A) :=
  @instMonoidalFreeModuleRevBraidedCentralOfOfRightModFreeRight C _ _ (reverseBraiding C) A _
    (Published5.isCommMonObj_reverseBraiding A) _ _ _

/-- **The free module functor as a central functor.**  Let the right module `M` be the image of an
idempotent `U` of a free module.  The half-braiding at `M` of the free module on `X`, in
`Published5.freeCentralFunctor`, is that of `Canon.ModuleCompletion.freeCentre` at `U`, cut down by
the idempotent. -/
theorem freeCentralFunctor_β (X : C) (U : ModuleCompletion (centralOf A)) {M : RightMod A}
    {j : M ⟶ (freeRightMinus A).obj U.X} {r : (freeRightMinus A).obj U.X ⟶ M}
    (hrj : r ≫ j = (freeRightMinus A).map U.p) :
    letI := Published5.minusMonoidal A
    letI := freeRightMinusMonoidal A
    RightMod.free A X ◁ r ≫ (((Published5.freeCentralFunctor A).toCenter.obj X).2.β M).hom ≫
        j ▷ RightMod.free A X =
      Functor.LaxMonoidal.μ (freeRightMinus A) ⟨X⟩ U.X ≫
        (freeRightMinus A).map ((ModuleCompletion.freeCentre A X).2.β U).hom.f ≫
          Functor.OplaxMonoidal.δ (freeRightMinus A) U.X ⟨X⟩ :=
  @freeBraiding_eq_freeCentre_β C _ _ (reverseBraiding C) A _
    (Published5.isCommMonObj_reverseBraiding A) _ _ _ X U M j r hrj

end Links5

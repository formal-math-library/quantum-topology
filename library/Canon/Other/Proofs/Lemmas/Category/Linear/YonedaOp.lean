import Canon.Other.Proofs.Lemmas.Category.Linear.Opposite
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Maps into an object, covariantly into opposite modules

An object `N` of a linear category gives the cocontinuous linear functor `a ↦ Hom(a, N)` into the
opposite of the category of modules, contravariantly and fully faithfully in `N`.

## Main definitions

* `Canon.linearYonedaOp`: maps into an object, as a covariant functor into opposite modules.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace Canon

universe w v u

attribute [local instance] ModuleActions.linearOpposite

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- Maps into an object, as a covariant functor into opposite modules. -/
def linearYonedaOp : Cᵒᵖ ⥤ C ⥤ (ModuleCat.{v} k)ᵒᵖ :=
  (linearYoneda k C).op ⋙ (Functor.leftOpRightOpEquiv C (ModuleCat.{v} k)).functor

instance : (linearYonedaOp k C).Full := Functor.Full.comp _ _

instance : (linearYonedaOp k C).Faithful := Functor.Faithful.comp _ _

instance (N : Cᵒᵖ) : PreservesColimitsOfSize.{v, v} ((linearYonedaOp k C).obj N) :=
  have : PreservesLimitsOfSize.{v, v}
      ((linearYoneda k C).obj N.unop ⋙ forget (ModuleCat.{v} k)) :=
    inferInstanceAs (PreservesLimitsOfSize.{v, v} (yoneda.obj N.unop))
  have : ReflectsLimitsOfSize.{v, v} (forget (ModuleCat.{v} k)) :=
    reflectsLimits_of_reflectsIsomorphisms
  have : PreservesLimitsOfSize.{v, v} ((linearYoneda k C).obj N.unop) :=
    preservesLimits_of_reflects_of_preserves _ (forget (ModuleCat.{v} k))
  show PreservesColimitsOfSize.{v, v} ((linearYoneda k C).obj N.unop).rightOp from
    preservesColimitsOfSize_rightOp _

instance (N : Cᵒᵖ) : ((linearYonedaOp k C).obj N).Additive where
  map_add {_ _ f g} := Quiver.Hom.unop_inj
    (((linearYoneda k C).obj N.unop).map_add (f := f.op) (g := g.op))

instance (N : Cᵒᵖ) : ((linearYonedaOp k C).obj N).Linear k where
  map_smul {_ _} f c := Quiver.Hom.unop_inj <| ModuleCat.hom_ext <| LinearMap.ext fun h =>
    Linear.smul_comp _ _ _ c f h

variable {k C}

/-- Maps into a subobject are some of the maps into the object. -/
instance epi_linearYonedaOp_map_app {N' N : C} (ι : N' ⟶ N) [Mono ι] (a : C) :
    Epi (((linearYonedaOp k C).map ι.op).app a) := by
  have h : Mono (((linearYonedaOp k C).map ι.op).app a).unop :=
    (ModuleCat.mono_iff_injective _).2 fun x y hxy => (cancel_mono ι).1 hxy
  exact op_epi_of_mono (((linearYonedaOp k C).map ι.op).app a).unop

end Canon

end

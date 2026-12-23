/-
The data of a braided G-crossed structure pulled back along a monoidal equivalence.
-/
import Canon.TensorCat.GCrossed
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Pulling back along a monoidal equivalence: the data

Let `e : C₀ ≌ D` be an equivalence of monoidal categories (both functors monoidal, unit and
counit monoidal).  An action `T` of a group on `D` pulls back to the functors
`e.functor ⋙ T_g ⋙ e.inverse` of `C₀`, and the crossed braiding of a braided `G`-crossed
structure on `D` pulls back through the fully faithful functor `e.functor`.

* `TensorCat.GroupAction.pullbackγ e A g h`: the isomorphism `γ_{g,h}` of the pulled back
  action, a monoidal natural isomorphism; `TensorCat.GroupAction.pullbackγ_hom_app`: its
  components.
* `TensorCat.BraidedGCrossed.pullbackBraiding e S g X hX Y`: the pulled back crossed braiding;
  `TensorCat.BraidedGCrossed.map_pullbackBraiding_hom`: its image under `e.functor`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v₀ u₀ v u

namespace TensorCat

section Action

variable {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (e : C₀ ≌ D) (A : GroupAction G D)

/-- The isomorphism `γ_{g,h}` of the pulled back action: the counit of the equivalence between
the two functors of the action, followed by `γ_{g,h}`. -/
def GroupAction.pullbackγ (g h : G) :
    (e.functor ⋙ A.F h ⋙ e.inverse) ⋙ (e.functor ⋙ A.F g ⋙ e.inverse) ≅
      e.functor ⋙ A.F (g * h) ⋙ e.inverse :=
  Functor.associator e.functor (A.F h ⋙ e.inverse) (e.functor ⋙ A.F g ⋙ e.inverse) ≪≫
    Functor.isoWhiskerLeft e.functor
      (Functor.associator (A.F h) e.inverse (e.functor ⋙ A.F g ⋙ e.inverse) ≪≫
        Functor.isoWhiskerLeft (A.F h)
          ((Functor.associator e.inverse e.functor (A.F g ⋙ e.inverse)).symm ≪≫
            Functor.isoWhiskerRight e.counitIso (A.F g ⋙ e.inverse) ≪≫
            Functor.leftUnitor (A.F g ⋙ e.inverse)) ≪≫
        (Functor.associator (A.F h) (A.F g) e.inverse).symm ≪≫
        Functor.isoWhiskerRight (A.γ g h) e.inverse)

/-- The component of `γ_{g,h}` of the pulled back action. -/
theorem GroupAction.pullbackγ_hom_app (g h : G) (X : C₀) :
    (GroupAction.pullbackγ e A g h).hom.app X =
      e.inverse.map ((A.F g).map (e.counit.app ((A.F h).obj (e.functor.obj X))) ≫
        (A.γ g h).hom.app (e.functor.obj X)) := by
  simp [GroupAction.pullbackγ]

/-- The isomorphism `γ_{g,h}` of the pulled back action is monoidal. -/
instance GroupAction.isMonoidal_pullbackγ [MonoidalCategory C₀] [e.functor.Monoidal]
    [e.inverse.Monoidal] [e.IsMonoidal] (g h : G) :
    NatTrans.IsMonoidal (GroupAction.pullbackγ e A g h).hom := by
  simp only [GroupAction.pullbackγ, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  infer_instance

end Action

section Braiding

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (e : C₀ ≌ D) [e.functor.Monoidal] (S : BraidedGCrossed k G D)

/-- The crossed braiding pulled back along a monoidal equivalence `e : C₀ ≌ D`: the
isomorphism of `C₀` whose image under `e.functor` is the crossed braiding of the images,
between the comparison isomorphisms of `e.functor` and the counit of `e`. -/
noncomputable def BraidedGCrossed.pullbackBraiding (g : G) (X : C₀)
    (hX : S.grading.component g (e.functor.obj X)) (Y : C₀) :
    X ⊗ Y ≅ (e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y ⊗ X :=
  e.fullyFaithfulFunctor.preimageIso
    ((Functor.Monoidal.μIso e.functor X Y).symm ≪≫
      S.braiding g (e.functor.obj X) hX (e.functor.obj Y) ≪≫
      whiskerRightIso (e.counitIso.app ((S.action.F g).obj (e.functor.obj Y))).symm
        (e.functor.obj X) ≪≫
      Functor.Monoidal.μIso e.functor ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y) X)

/-- The image under `e.functor` of the pulled back crossed braiding. -/
theorem BraidedGCrossed.map_pullbackBraiding_hom (g : G) (X : C₀)
    (hX : S.grading.component g (e.functor.obj X)) (Y : C₀) :
    e.functor.map (BraidedGCrossed.pullbackBraiding e S g X hX Y).hom =
      δ e.functor X Y ≫ (S.braiding g (e.functor.obj X) hX (e.functor.obj Y)).hom ≫
        e.counitInv.app ((S.action.F g).obj (e.functor.obj Y)) ▷ e.functor.obj X ≫
        μ e.functor ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y) X := by
  simp [BraidedGCrossed.pullbackBraiding]

end Braiding

end TensorCat

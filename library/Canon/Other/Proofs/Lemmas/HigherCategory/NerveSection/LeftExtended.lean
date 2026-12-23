import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Sections left extended from a full subcategory

A section over the nerve of `D` is left extended along `j : D₀ ⥤ D` when its value at every
object `d`, pushed forward along any arrow out of the base of `d`, is the colimit of the pushed
forward values at the objects of `D₀` over `d`.

## Main definitions

* `Canon.NerveSection.commaProj`, `Canon.NerveSection.IsLeftExtended`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.NerveSection

/-- Equal simplices go to equivalences together. -/
theorem isEquivalenceEdge_app_congr {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I}
    {F : I ⥤ SSet.{u}} {s : NerveSection p F} {x y : X _⦋1⦌} (h : x = y)
    (hx : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) x))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) y)) := by
  subst h; exact hx

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀]

/-- The prism on the objects of `D₀` over `d`: the arrows to `d`. -/
def commaProj (j : D₀ ⥤ D) (d : D) : Fin 2 × CostructuredArrow j d ⥤ D :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun x ↦ x.hom
       naturality := fun _ _ f ↦ (CostructuredArrow.w f).trans (Category.comp_id _).symm } :
      CostructuredArrow.proj j d ⋙ j ⟶ (Functor.const _).obj d))

/-- At every object `d`, after pushing forward along an arrow `h` out of its base, the cocone on
the values at the objects of `D₀` over `d` with apex the value at `d` is a colimit cocone.
The apex is fixed as the value at `d`, which matters when no object of `D₀` maps to `d`. -/
def IsLeftExtended {G : D ⥤ I} {F : I ⥤ SSet.{u}} (j : D₀ ⥤ D)
    (s : NerveSection (nerveMap G) F) : Prop :=
  ∀ (d : D) (c : I) (h : G.obj d ⟶ c)
    (β : commaProj j d ⋙ G ⟶ (Functor.const _).obj c)
    (_ : ∀ x : CostructuredArrow j d, HEq (β.app (1, x)) h),
    ∃ H : SSet.Homotopy (SSet.ι₀ ≫ nerveCylinder _ ≫
        (pushforwardNerve (G := commaProj j d ⋙ G) (s.pullback (nerveMap (commaProj j d))) β))
        (SSet.const ((F.map h).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)))),
      H.h = nerveCylinder _ ≫
        (pushforwardNerve (G := commaProj j d ⋙ G) (s.pullback (nerveMap (commaProj j d))) β) ∧
      SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H)

end Canon.NerveSection

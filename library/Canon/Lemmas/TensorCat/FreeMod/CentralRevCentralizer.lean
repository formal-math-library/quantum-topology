/-
The second central functor of a commutative algebra, into the centralizer of the image of the
central functor.
-/
import Canon.Lemmas.TensorCat.FreeMod.CentralizerMinimal
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.SubcategoryLift

/-!
# The second central functor into the centralizer of the central functor

Let `A` be a commutative algebra of a braided category `C` and `G : D ⥤ C` a functor whose
values centralize `A`. The values of the second central functor `TensorCat.ProjMod.centralRev`
centralize the image of the central functor, in the Drinfeld centre of the category of retracts
of free `A`-modules.

* `TensorCat.ProjMod.centralRevCentralizer G h`: the second central functor as a functor from
  `D` to the centralizer of the image of the central functor, taken with the reverse braiding.
* It is monoidal when `G` is braided, with the structure morphisms of `G`, and braided.
-/

universe w v₁ v u₁ u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

namespace ProjMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A]
  {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C) (h : ∀ d, Centralize (G.obj d) A)

/-- The second central functor, as a functor to the centralizer of the image of the central
functor, taken with the reverse braiding. -/
noncomputable def centralRevCentralizer :
    D ⥤ RevBraided (centralizer (central A).essImage).FullSubcategory :=
  (centralizer (central A).essImage).lift (centralRev G h) (centralizer_essImage_centralRev G h)

section Braided

variable [MonoidalCategory D] [BraidedCategory D] [G.Braided]

/-- The second central functor to the centralizer of the image of the central functor is
monoidal, with the structure morphisms of `G`. -/
noncomputable instance centralRevCentralizerMonoidal : (centralRevCentralizer G h).Monoidal :=
  letI := (centralRevBraided G h).toMonoidal
  SubcategoryLift.monoidal (centralizer (central A).essImage) (centralRev G h)
    (centralizer_essImage_centralRev G h)

/-- The second central functor to the centralizer of the image of the central functor, taken
with the reverse braiding, is braided: it sends the braiding of its source to the inverse of
the braiding of the Drinfeld centre. -/
noncomputable instance centralRevCentralizerBraided : (centralRevCentralizer G h).Braided where
  braided X Y := by
    let _ := (centralRevBraided G h).toMonoidal
    have hb : Functor.LaxMonoidal.μ (centralRev G h) Y X ≫ (centralRev G h).map (β_ X Y).inv =
        (β_ ((centralRev G h).obj Y) ((centralRev G h).obj X)).hom ≫
          Functor.LaxMonoidal.μ (centralRev G h) X Y :=
      (centralRevBraided G h).braided Y X
    refine ObjectProperty.hom_ext (centralizer (central A).essImage) ?_
    change Functor.LaxMonoidal.μ (centralRev G h) X Y ≫ (centralRev G h).map (β_ X Y).hom =
      (β_ ((centralRev G h).obj Y) ((centralRev G h).obj X)).inv ≫
        Functor.LaxMonoidal.μ (centralRev G h) Y X
    rw [Iso.eq_inv_comp, ← reassoc_of% hb, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

end Braided

end ProjMod

end TensorCat

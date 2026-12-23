/-
The reverse of a braided fusion category over super vector spaces.
-/
import Canon.Lemmas.TensorCat.RevBraided
import Canon.TensorCat.SuperWittGroup

/-!
# The reverse of a braided fusion category over super vector spaces

* `TensorCat.RevBraided.superEmb e`: a functor from super vector spaces to a braided category,
  into the category with the reversed braiding; it is braided when the functor is, as super
  vector spaces are symmetric;
* `TensorCat.RevBraided.essImage_superEmb_eq_mugerCenter`: its image is the Müger centre if that
  of the functor is;
* `TensorCat.SuperBraidedFusionCat.reverse D`: the category `D` with the reversed braiding, over
  super vector spaces.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace TensorCat

namespace RevBraided

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A functor from super vector spaces to `D`, as a functor to `RevBraided D`. -/
def superEmb (e : (SuperVec k).1 ⥤ D) : (SuperVec k).1 ⥤ RevBraided D :=
  e

/-- A braided functor from super vector spaces is braided for the reversed braiding of the
target. -/
instance superEmbBraided (e : (SuperVec k).1 ⥤ D) [e.Braided] : (superEmb e).Braided where
  toMonoidal := inferInstanceAs e.Monoidal
  braided X Y := by
    change Functor.LaxMonoidal.μ e X Y ≫ e.map (β_ X Y).hom =
      (β_ (e.obj Y) (e.obj X)).inv ≫ Functor.LaxMonoidal.μ e Y X
    rw [Iso.eq_inv_comp, ← reassoc_of% (Functor.LaxBraided.braided (F := e) Y X), ← e.map_comp,
      SymmetricCategory.symmetry, e.map_id, Category.comp_id]

/-- The image of `superEmb e` is the Müger centre when that of `e` is. -/
theorem essImage_superEmb_eq_mugerCenter {e : (SuperVec k).1 ⥤ D}
    (h : e.essImage = mugerCenter D) : (superEmb e).essImage = mugerCenter (RevBraided D) :=
  h.trans (mugerCenter_eq D).symm

end RevBraided

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- The category `D` over super vector spaces with the reversed braiding. -/
def SuperBraidedFusionCat.reverse {k : Type w} [Field k] (D : SuperBraidedFusionCat.{w, v} k) :
    SuperBraidedFusionCat.{w, v} k :=
  ⟨RevBraided D.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    RevBraided.superEmb D.emb, RevBraided.superEmbBraided D.emb, inferInstance,
    inferInstanceAs D.emb.Additive, inferInstanceAs (D.emb.Linear k), inferInstanceAs D.emb.Full,
    inferInstanceAs D.emb.Faithful,
    RevBraided.essImage_superEmb_eq_mugerCenter D.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end TensorCat

import Canon.Lemmas.SatakeTheory.NerveCartesian
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# The family of subsets of the values of a functor

The subsets of the values of a functor `F : B ⥤ Type` form a category over `B`: a morphism over `h`
from `A` to `A'` says that `F h` maps `A` into `A'`.  It is coCartesian when `A'` is the image of
`A`, and Cartesian when `A` is the preimage of `A'`.

## Main definitions

* `SatakeTheory.SubsetOver F`, `SatakeTheory.SubsetOver.forget F`: the category and its map to `B`.
* `SatakeTheory.SubsetOver.singleton F`: an element as a subset.
* `SatakeTheory.SubsetOver.ofSubfunctor S`: the subsets that a subfunctor consists of.
-/

universe u v

open CategoryTheory SSet Simplicial InfinityCat

namespace SatakeTheory

variable {B : Type u} [Category.{v} B]

/-- A subset of a value of the functor `F`. -/
structure SubsetOver (F : B ⥤ Type u) where
  /-- The object at which the value is taken. -/
  base : B
  /-- The subset. -/
  carrier : Set (F.obj base)

namespace SubsetOver

variable (F : B ⥤ Type u)

instance : Category.{v} (SubsetOver F) where
  Hom X Y := {h : X.base ⟶ Y.base // ∀ x ∈ X.carrier, F.map h x ∈ Y.carrier}
  id X := ⟨𝟙 _, fun x hx => by rwa [F.map_id]⟩
  comp f g := ⟨f.1 ≫ g.1, fun x hx => by rw [F.map_comp]; exact g.2 _ (f.2 _ hx)⟩

/-- A subset goes to the object at which the value is taken. -/
@[simps]
def forget : SubsetOver F ⥤ B where
  obj X := X.base
  map h := h.1

/-- An element as a subset. -/
@[simps]
def singleton : F.Elements ⥤ SubsetOver F where
  obj x := ⟨x.1, {x.2}⟩
  map h := ⟨h.1, by rintro _ rfl; exact h.2⟩

variable {F}

/-- The subsets of the values that a subfunctor consists of. -/
@[simps]
def ofSubfunctor (S : Subfunctor F) : B ⥤ SubsetOver F where
  obj b := ⟨b, S.obj b⟩
  map h := ⟨h, S.map h⟩

/-- A morphism of subsets is coCartesian exactly when the second is the image of the first. -/
theorem isCoCartesianEdge_iff {X Y : SubsetOver F} (f : X ⟶ Y) :
    IsCoCartesianEdge (nerveMap (forget F)) (ComposableArrows.mk₁ f) ↔
      Y.carrier = F.map f.1 '' X.carrier := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ _).trans ⟨fun h => ?_,
    fun h Z g (w : Y.base ⟶ Z.base) (hw : f.1 ≫ w = g.1) => ?_⟩
  · obtain ⟨k, ⟨hk, -⟩, -⟩ := h (z := ⟨Y.base, F.map f.1 '' X.carrier⟩)
      ⟨f.1, fun x hx => ⟨x, hx, rfl⟩⟩ (𝟙 _) (Category.comp_id _)
    refine Set.Subset.antisymm (fun y hy => ?_) (Set.image_subset_iff.2 f.2)
    have := k.2 y hy
    rwa [show k.1 = 𝟙 _ from hk, F.map_id] at this
  · refine ⟨⟨w, fun y hy => ?_⟩, ⟨rfl, Subtype.ext hw⟩, fun k hk => Subtype.ext hk.1⟩
    obtain ⟨x, hx, rfl⟩ := h ▸ hy
    have := g.2 x hx
    rwa [← hw, F.map_comp] at this

/-- A morphism of subsets is Cartesian exactly when the first is the preimage of the second. -/
theorem isCartesianEdge_iff {X Y : SubsetOver F} (f : X ⟶ Y) :
    SSet.IsCartesianEdge (nerveMap (forget F)) (ComposableArrows.mk₁ f) ↔
      X.carrier = F.map f.1 ⁻¹' Y.carrier := by
  refine (isCartesianEdge_nerveMap_mk₁_iff _ _).trans ⟨fun h => ?_,
    fun h Z g (w : Z.base ⟶ X.base) (hw : w ≫ f.1 = g.1) => ?_⟩
  · obtain ⟨k, ⟨hk, -⟩, -⟩ := h (z := ⟨X.base, F.map f.1 ⁻¹' Y.carrier⟩)
      ⟨f.1, fun x hx => hx⟩ (𝟙 _) (Category.id_comp _)
    refine Set.Subset.antisymm f.2 fun y hy => ?_
    have := k.2 y hy
    rwa [show k.1 = 𝟙 _ from hk, F.map_id] at this
  · refine ⟨⟨w, fun x hx => ?_⟩, ⟨rfl, Subtype.ext hw⟩, fun k hk => Subtype.ext hk.1⟩
    have := g.2 x hx
    rw [← hw, F.map_comp] at this
    exact h ▸ this

/-- A subset is its image under the identity. -/
theorem eq_image_id (b : B) (A : Set (F.obj b)) : A = F.map (𝟙 b) '' A := by
  rw [F.map_id]
  exact (Set.image_id A).symm

/-- A subset is its preimage under the identity. -/
theorem eq_preimage_id (b : B) (A : Set (F.obj b)) : A = F.map (𝟙 b) ⁻¹' A := by
  rw [F.map_id]
  rfl

/-- Elements over a morphism are coCartesian subsets. -/
theorem isCoCartesianEdge_singleton (u : (nerve F.Elements) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (forget F)) ((nerveMap (singleton F)).app _ u) := by
  obtain ⟨X, Y, g, rfl⟩ := ComposableArrows.mk₁_surjective u
  refine (nerveMap_app_mk₁ (singleton F) g) ▸ (isCoCartesianEdge_iff _).2 ?_
  exact (congrArg _ g.2.symm).trans Set.image_singleton.symm

end SubsetOver

end SatakeTheory

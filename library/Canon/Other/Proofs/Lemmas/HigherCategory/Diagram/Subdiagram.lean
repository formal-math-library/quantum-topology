import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Subdiagrams of diagrams of simplicial sets

A family of subcomplexes which is stable under the maps of a diagram cuts out a subdiagram.

## Main definitions

* `Canon.subdiagram`, `Canon.subdiagramι`
-/

open CategoryTheory Simplicial

universe u

namespace Canon

variable {J : Type} [SmallCategory J]

/-- The diagram cut out by a family of subcomplexes which is stable under the maps of a diagram. -/
def subdiagram (W : J ⥤ SSet.{u}) (S : ∀ j, (W.obj j).Subcomplex)
    (hS : ∀ {j j'} (a : j ⟶ j') {l : SimplexCategoryᵒᵖ} (z : (W.obj j).obj l),
      z ∈ (S j).obj l → (W.map a).app l z ∈ (S j').obj l) :
    J ⥤ SSet.{u} where
  obj j := (S j).toSSet
  map {j j'} a := SSet.Subcomplex.lift ((S j).ι ≫ W.map a) (by
    rintro l _ ⟨⟨z, hz⟩, rfl⟩
    exact hS a z hz)
  map_id j := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id j) l) z.1)
  map_comp a a' := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_comp a a') l) z.1)

/-- The inclusion of a diagram cut out by subcomplexes. -/
def subdiagramι (W : J ⥤ SSet.{u}) (S : ∀ j, (W.obj j).Subcomplex)
    (hS : ∀ {j j'} (a : j ⟶ j') {l : SimplexCategoryᵒᵖ} (z : (W.obj j).obj l),
      z ∈ (S j).obj l → (W.map a).app l z ∈ (S j').obj l) :
    subdiagram W S hS ⟶ W where
  app j := (S j).ι
  naturality _ _ _ := rfl

theorem mono_subdiagramι (W : J ⥤ SSet.{u}) (S : ∀ j, (W.obj j).Subcomplex)
    (hS : ∀ {j j'} (a : j ⟶ j') {l : SimplexCategoryᵒᵖ} (z : (W.obj j).obj l),
      z ∈ (S j).obj l → (W.map a).app l z ∈ (S j').obj l) :
    Mono (subdiagramι W S hS) := by
  have : ∀ j, Mono ((subdiagramι W S hS).app j) := fun j ↦ inferInstanceAs (Mono (S j).ι)
  exact NatTrans.mono_of_mono_app _

end Canon

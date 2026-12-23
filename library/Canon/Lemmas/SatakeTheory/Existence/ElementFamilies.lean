import Canon.DerivedGeometry.CechPrestack.Strict
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Fibre powers of the elements of a functor

The fibre powers of the elements of a functor `E` along a map to a nerve are the elements of the
functor of families of elements of `E`.

## Main definitions and results

* `SatakeTheory.elementFamilies E ι`: the functor of families.
* `SatakeTheory.familiesComparison`, with `SatakeTheory.isIso_familiesComparison`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open DerivedGeometry (fibrePowerObj)

noncomputable section

namespace SatakeTheory

variable {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}} (r : S ⟶ nerve B)
  (E : B ⥤ Type (u + 1))

/-- The families of elements. -/
def elementFamilies (ι : Type) : B ⥤ Type (u + 1) where
  obj b := ι → E.obj b
  map f := ↾fun h i => E.map f (h i)
  map_id b := ConcreteCategory.hom_ext _ _ fun h =>
    show (fun i => E.map (𝟙 b) (h i)) = h from funext fun i => Functor.map_id_apply E b (h i)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun h =>
    show (fun i => E.map (f ≫ g) (h i)) = fun i => E.map g (E.map f (h i)) from
      funext fun i => Functor.map_comp_apply E f g (h i)

/-- A member of a family. -/
def elementFamilies.member {ι : Type} (i : ι) : elementFamilies E ι ⟶ E where
  app _ := ↾fun h => h i

/-- A family of elements as a tuple of elements over the same simplex. -/
def familiesComparison (m : SimplexCategory) :
    (nerveElements r (elementFamilies E (Fin (m.len + 1)))).left ⟶
      fibrePowerObj (nerveElements r E).hom m where
  app n := ↾fun z => ⟨((nerveElements r _).hom.app n z, fun i =>
    (elementsOverMap r (elementFamilies.member E i)).left.app n z), fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (elementsOverMap_fst r _) n) z⟩
  naturality n l φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
    · exact NatTrans.naturality_apply (nerveElements r _).hom φ z
    · exact NatTrans.naturality_apply (elementsOverMap r (elementFamilies.member E i)).left φ z

/-- The tuples of elements are the families of elements. -/
theorem isIso_familiesComparison (m : SimplexCategory) : IsIso (familiesComparison r E m) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals obtain ⟨n⟩ := n
  · intro z z' h
    obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk r z
    obtain ⟨σ', a', rfl⟩ := exists_elementsOverMk r z'
    have h₀ : σ = σ' := ((fst_elementsOverMk r σ a).symm.trans
      (congrArg (fun p => p.1.1) h)).trans (fst_elementsOverMk r σ' a')
    subst h₀
    refine congrArg _ (funext fun i => elementsOverMk_injective r ?_)
    exact (elementsOverMap_mk r (elementFamilies.member E i) σ a).symm.trans
      ((congrArg (fun p => p.1.2 i) h).trans (elementsOverMap_mk r _ σ a'))
  · rintro ⟨⟨σ, z⟩, hz⟩
    have hz' : ∀ i, ∃ a, z i = elementsOverMk r E σ a := fun i => by
      obtain ⟨σ', a, ha⟩ := exists_elementsOverMk r (z i)
      obtain rfl : σ' = σ := (fst_elementsOverMk r σ' a).symm.trans
        ((congrArg ((nerveElements r E).hom.app (op n)) ha).symm.trans (hz i))
      exact ⟨a, ha⟩
    choose a ha using hz'
    refine ⟨elementsOverMk r _ σ a, Subtype.ext (Prod.ext (fst_elementsOverMk r σ _)
      (funext fun i => ?_))⟩
    exact (elementsOverMap_mk r (elementFamilies.member E i) σ a).trans (ha i).symm

end SatakeTheory

end

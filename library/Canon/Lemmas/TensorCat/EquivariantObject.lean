/-
Basic facts on equivariant objects for a group action on a category.
-/
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.TensorCat.EquivariantObject
import Canon.TensorCat.Equivariantization.Basic

/-!
# Equivariant objects: first properties

* `TensorCat.EquivariantObject.u_one`: the structure isomorphism at the unit element is the
  unit isomorphism of the action.
* `TensorCat.EquivariantObject.forget T`: the forgetful functor to `C`, which is faithful.
* `TensorCat.EquivariantObject.isoMk`: isomorphisms of equivariant objects from isomorphisms
  of the underlying objects.
* `TensorCat.EquivariantObject.equivalenceEquivariant T`: for an action `T` on a monoidal
  category, the equivariant objects of the underlying action on the category are those of
  `TensorCat.Equivariant T`, with the same morphisms.
-/

namespace TensorCat

open CategoryTheory

universe w v u

namespace EquivariantObject

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {T : CategoryGroupAction G C}

/-- The structure isomorphisms of an equivariant object at two equal elements agree up to
`eqToHom`. -/
theorem u_congr (X : EquivariantObject T) {g g' : G} (h : g = g') :
    (X.u g).hom = eqToHom (congrArg (fun m => (T.F m).obj X.obj) h) ≫ (X.u g').hom := by
  subst h
  simp

/-- The structure isomorphism of an equivariant object at the unit element is the unit
isomorphism of the action. -/
theorem u_one (X : EquivariantObject T) : (X.u 1).hom = T.unitIso.hom.app X.obj := by
  have h := X.comm 1 1
  rw [X.u_congr (one_mul 1), ← Category.assoc, cancel_mono] at h
  apply (T.F 1).map_injective
  rw [← h, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]

variable (T) in
/-- The forgetful functor from the equivariant objects to `C`. -/
def forget : EquivariantObject T ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- The forgetful functor from the equivariant objects to `C` is faithful. -/
instance : (forget T).Faithful where
  map_injective h := Hom.ext h

/-- The inverse of an isomorphism of `C` that commutes with the structure isomorphisms of two
equivariant objects commutes with them. -/
theorem comm_inv {X Y : EquivariantObject T} (e : X.obj ≅ Y.obj)
    (h : ∀ g, (X.u g).hom ≫ e.hom = (T.F g).map e.hom ≫ (Y.u g).hom) (g : G) :
    (Y.u g).hom ≫ e.inv = (T.F g).map e.inv ≫ (X.u g).hom := by
  rw [← cancel_epi ((T.F g).map e.hom), ← Functor.map_comp_assoc, e.hom_inv_id,
    ← reassoc_of% h g, e.hom_inv_id]
  simp

/-- An isomorphism of equivariant objects from an isomorphism of the underlying objects that
commutes with the structure isomorphisms. -/
def isoMk {X Y : EquivariantObject T} (e : X.obj ≅ Y.obj)
    (h : ∀ g, (X.u g).hom ≫ e.hom = (T.F g).map e.hom ≫ (Y.u g).hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, comm_inv e h⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

end EquivariantObject

namespace EquivariantObject

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For an action `T` on a monoidal category, the equivalence between the equivariant objects
`TensorCat.Equivariant T` and the equivariant objects of the underlying action on the
category: the underlying objects, the structure isomorphisms and the underlying morphisms
are not changed. -/
def equivalenceEquivariant (T : GroupAction G C) :
    Equivariant T ≌ EquivariantObject T.toCategoryGroupAction where
  functor :=
    { obj := fun X => ⟨X.obj, X.u, fun g h => (X.comm g h).symm⟩
      map := fun f => ⟨f.1, fun g => (f.2 g).symm⟩ }
  inverse :=
    { obj := fun X => ⟨X.obj, X.u, fun g h => (X.comm g h).symm⟩
      map := fun f => ⟨f.hom, fun g => (f.comm g).symm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end EquivariantObject

end TensorCat

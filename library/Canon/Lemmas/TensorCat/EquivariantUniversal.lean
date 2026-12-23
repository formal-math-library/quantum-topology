/-
Monoidal functors to the category of equivariant objects.
-/
import Canon.Lemmas.TensorCat.Equivariantization

/-!
# Monoidal functors to the equivariantization

The tensor product of equivariant objects is the one for which the forgetful functor to `C` is
monoidal and the isomorphisms `u_g : T_g X ≅ X` of the equivariant objects `X` are monoidal in `X`.
This determines it: a functor `F` from a monoidal category `D` to the equivariantization is monoidal
exactly when its underlying functor to `C` is and the isomorphisms of the objects `F X` are monoidal
in `X`.  For the identity functor of the equivariantization, with another such tensor product on the
source, it says that the two tensor products are isomorphic.

## Main result

* `TensorCat.Equivariant.exists_monoidal_iff`.
-/

namespace TensorCat.Equivariant

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v' u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C} {D : Type u'} [Category.{v'} D]

/-- The objects of `C` under the values of a functor to the equivariantization. -/
def underlying (F : D ⥤ Equivariant T) : D ⥤ C := F ⋙ forget T

/-- The isomorphisms `u g` of the values of a functor to the equivariantization. -/
def structureMap (F : D ⥤ Equivariant T) (g : G) : underlying F ⋙ T.F g ⟶ underlying F where
  app X := ((F.obj X).u g).hom
  naturality _ _ f := (F.map f).2 g

omit [MonoidalCategory C] in
private theorem comp_eq_iff {X Y Z W : C} (e : X ≅ Y) (f : Y ⟶ Z) (g : Z ⟶ W) (h : X ⟶ W) :
    (e.hom ≫ f) ≫ g = h ↔ f ≫ g = e.inv ≫ h := by
  rw [Category.assoc, ← Iso.eq_inv_comp]

/-- **Monoidal functors to the equivariantization** are the functors whose underlying functor to `C`
is monoidal, if the isomorphisms `u g` of their values are monoidal. -/
theorem exists_monoidal_iff [MonoidalCategory D] (F : D ⥤ Equivariant T)
    [(underlying F).Monoidal] :
    (∃ _ : F.Monoidal, (∀ X Y, (μ F X Y).1 = μ (underlying F) X Y) ∧
        (ε F).1 = ε (underlying F)) ↔
      ∀ g, NatTrans.IsMonoidal (structureMap F g) := by
  constructor
  · rintro ⟨_, hμ, hε⟩ g
    exact
      { unit := (comp_eq_iff (Functor.Monoidal.εIso (T.F g)) _ _ _).2 (hε ▸ (ε F).2 g)
        tensor := fun X Y => (comp_eq_iff (Functor.Monoidal.μIso (T.F g) _ _) _ _ _).2
          ((hμ X Y ▸ (μ F X Y).2 g).trans (Category.assoc _ _ _)) }
  · intro h
    let e : F.CoreMonoidal :=
      { εIso := isoMk (Functor.Monoidal.εIso (underlying F)) fun g =>
          (comp_eq_iff (Functor.Monoidal.εIso (T.F g)) _ _ _).1 (h g).unit
        μIso := fun X Y => isoMk (Functor.Monoidal.μIso (underlying F) X Y) fun g =>
          ((comp_eq_iff (Functor.Monoidal.μIso (T.F g) _ _) _ _ _).1 ((h g).tensor X Y)).trans
            (Category.assoc _ _ _).symm
        μIso_hom_natural_left := fun f X => hom_ext (μ_natural_left (underlying F) f X)
        μIso_hom_natural_right := fun X f => hom_ext (μ_natural_right (underlying F) X f)
        associativity := fun X Y Z => hom_ext (associativity (underlying F) X Y Z)
        left_unitality := fun X => hom_ext (left_unitality (underlying F) X)
        right_unitality := fun X => hom_ext (right_unitality (underlying F) X) }
    exact ⟨e.toMonoidal, fun _ _ => rfl, rfl⟩

end TensorCat.Equivariant

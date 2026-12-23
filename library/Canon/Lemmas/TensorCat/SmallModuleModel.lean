/-
A model of a semisimple finite module category with a small type of objects.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# A small model of a semisimple finite module category

Let a monoidal category `C₀`, with objects in the universe `u`, act on a category `M` whose
objects form a type of any universe.  If every object of `M` is isomorphic to a member of a
family `g : T → M` indexed by a type `T` of the universe `u`, then the objects
`c₁ ⊙ₗ c₂ ⊙ₗ ⋯ ⊙ₗ g t`, indexed by the lists `[c₁, c₂, …]` of objects of `C₀` and the indices
`t`, form a full subcategory of `M` that is closed under the action, has a type of objects of
the universe `u`, and is equivalent to `M`.  A semisimple finite linear category has such a
family: the direct sums of finitely many members of a finite list of simple objects.

## Main definitions

* `TensorCat.orbitObj C₀ g`: the object of `M` that a list and an index stand for.
* `TensorCat.orbitAction g`: the action of `C₀` on the category induced by `orbitObj C₀ g`
  (Mathlib's `CategoryTheory.InducedCategory`); an object acts on a list by going in front of
  it.
* `TensorCat.orbitLeftLinear g`: the functor from the induced category to `M` is a
  module functor.

## Main results

* `TensorCat.isEquivalence_inducedFunctor_orbitObj`: this functor is an equivalence.
* `TensorCat.exists_small_moduleCategory`: a semisimple finite linear category with an action
  of `C₀` has a model whose objects form a type of the universe of the objects of `C₀`.
-/

universe w v u u₃ v₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

section Orbit

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C₀ M] {T : Type u}

/-- The object of `M` that a list of objects of `C₀` and an index `t` stand for: the objects of
the list act one after the other on `g t`, the head of the list last. -/
def orbitObj (C₀ : Type u) [Category.{v} C₀] [MonoidalCategory C₀] [MonoidalLeftAction C₀ M]
    (g : T → M) (x : List C₀ × T) : M :=
  x.1.foldr (fun c m => c ⊙ₗ m) (g x.2)

/-- One more object in front of the list; the object of the new list is the image of the object
of the old one under the action of the new object, by definition. -/
def orbitCons (c : C₀) (x : List C₀ × T) : List C₀ × T :=
  (c :: x.1, x.2)

/-- The action of `C₀` on the category induced by `orbitObj C₀ g`: an object acts on a list by
going in front of it, and on the morphisms as in `M`. -/
instance orbitAction (g : T → M) :
    MonoidalLeftAction C₀ (InducedCategory M (orbitObj C₀ g)) where
  actionObj c x := orbitCons c x
  actionHomLeft f x := InducedCategory.homMk (f ⊵ₗ orbitObj C₀ g x)
  actionHomRight c _ _ f := InducedCategory.homMk (c ⊴ₗ f.hom)
  actionHom f h := InducedCategory.homMk (f ⊙ₗₘ h.hom)
  actionAssocIso c c' x := InducedCategory.isoMk (αₗ c c' (orbitObj C₀ g x))
  actionUnitIso x := InducedCategory.isoMk (λₗ (orbitObj C₀ g x))
  actionHom_def f h := InducedCategory.hom_ext (actionHom_def f h.hom)
  actionHomRight_id c x := InducedCategory.hom_ext (actionHomRight_id c (orbitObj C₀ g x))
  id_actionHomLeft c x := InducedCategory.hom_ext (id_actionHomLeft c (orbitObj C₀ g x))
  actionHom_comp f₁ f₂ h₁ h₂ := InducedCategory.hom_ext (actionHom_comp f₁ f₂ h₁.hom h₂.hom)
  actionAssocIso_hom_naturality f f' h :=
    InducedCategory.hom_ext (actionAssocIso_hom_naturality f f' h.hom)
  actionUnitIso_hom_naturality h := InducedCategory.hom_ext (actionUnitIso_hom_naturality h.hom)
  whiskerLeft_actionHomLeft c _ _ f x :=
    InducedCategory.hom_ext (whiskerLeft_actionHomLeft c f (orbitObj C₀ g x))
  whiskerRight_actionHomLeft c f x :=
    InducedCategory.hom_ext (whiskerRight_actionHomLeft c f (orbitObj C₀ g x))
  associator_actionHom c₁ c₂ c₃ x :=
    InducedCategory.hom_ext (associator_actionHom c₁ c₂ c₃ (orbitObj C₀ g x))
  leftUnitor_actionHom c x := InducedCategory.hom_ext (leftUnitor_actionHom c (orbitObj C₀ g x))
  rightUnitor_actionHom c x := InducedCategory.hom_ext (rightUnitor_actionHom c (orbitObj C₀ g x))

/-- The functor from the category induced by `orbitObj C₀ g` to `M` is a module functor, with
the identities as structure morphisms. -/
instance orbitLeftLinear (g : T → M) :
    (inducedFunctor (orbitObj C₀ g)).LeftLinear C₀ where
  μₗ c x := 𝟙 (c ⊙ₗ orbitObj C₀ g x)
  δₗ c x := 𝟙 (c ⊙ₗ orbitObj C₀ g x)
  μₗ_naturality_left f x := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right c _ _ h := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity c c' x := by
    have h : c ⊴ₗ 𝟙 (c' ⊙ₗ orbitObj C₀ g x) = 𝟙 (c ⊙ₗ c' ⊙ₗ orbitObj C₀ g x) :=
      actionHomRight_id c _
    change 𝟙 ((c ⊗ c') ⊙ₗ orbitObj C₀ g x) ≫ (αₗ c c' (orbitObj C₀ g x)).hom =
      (αₗ c c' (orbitObj C₀ g x)).hom ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ orbitObj C₀ g x) ≫
        𝟙 (c ⊙ₗ c' ⊙ₗ orbitObj C₀ g x)
    rw [h, Category.id_comp, Category.comp_id, Category.comp_id]
  μₗ_unitality x := (Category.id_comp _).symm
  δₗ_naturality_left f x := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right c _ _ h := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity c c' x := by
    have h : c ⊴ₗ 𝟙 (c' ⊙ₗ orbitObj C₀ g x) = 𝟙 (c ⊙ₗ c' ⊙ₗ orbitObj C₀ g x) :=
      actionHomRight_id c _
    change 𝟙 ((c ⊗ c') ⊙ₗ orbitObj C₀ g x) ≫ (αₗ c c' (orbitObj C₀ g x)).hom =
      (αₗ c c' (orbitObj C₀ g x)).hom ≫ 𝟙 (c ⊙ₗ c' ⊙ₗ orbitObj C₀ g x) ≫
        c ⊴ₗ 𝟙 (c' ⊙ₗ orbitObj C₀ g x)
    rw [h, Category.id_comp, Category.comp_id, Category.comp_id]
  δₗ_unitality_inv x := (Category.comp_id _).symm
  μₗ_comp_δₗ c x := Category.comp_id _
  δₗ_comp_μₗ c x := Category.comp_id _

/-- The functor from the category induced by `orbitObj C₀ g` to `M` is an equivalence as soon
as every object of `M` is isomorphic to some `g t`. -/
theorem isEquivalence_inducedFunctor_orbitObj (g : T → M) (hg : ∀ X : M, ∃ t, Nonempty (X ≅ g t)) :
    (inducedFunctor (orbitObj C₀ g)).IsEquivalence where
  essSurj := ⟨fun X => by
    obtain ⟨t, ⟨e⟩⟩ := hg X
    exact ⟨(([], t) : List C₀ × T), ⟨e.symm⟩⟩⟩

end Orbit

section Small

variable (k : Type w) [Field k]

/-- The objects of a semisimple finite linear category are, up to isomorphism, the members of
a family indexed by a type of any given universe: the direct sums of finitely many members of a
finite list of simple objects. -/
theorem exists_family_forall_exists_iso (M : Type u₃) [Category.{v} M] [Preadditive M]
    [Linear k M] (hss : IsSemisimple M) (hfin : IsFiniteAbelian k M) :
    ∃ (T : Type u) (g : T → M), ∀ X : M, ∃ t, Nonempty (X ≅ g t) := by
  obtain ⟨N, S, -, hall⟩ := hfin.finite_simples
  have : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts k M
  refine ⟨ULift.{u} (Σ n : ℕ, Fin n → Fin N), fun t => ⨁ fun i => S (t.down.2 i), fun X => ?_⟩
  have := hfin.toIsLocallyFinite
  obtain ⟨n, S', b, hS', ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  choose t ht using fun i => hall (S' i) (hS' i)
  exact ⟨⟨⟨n, t⟩⟩,
    ⟨e ≪≫ biproduct.uniqueUpToIso S' hb ≪≫ biproduct.mapIso fun i => (ht i).some⟩⟩

/-- A semisimple finite linear category on which a monoidal category `C₀` acts has a model
whose objects form a type of the universe of the objects of `C₀`: a category `M₀` with an
action of `C₀` and a linear equivalence `M₀ ⥤ M` that is a module functor. -/
theorem exists_small_moduleCategory {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀]
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C₀ M]
    (hss : IsSemisimple M) (hfin : IsFiniteAbelian k M) :
    ∃ (M₀ : Type u) (_ : Category.{v₃} M₀) (_ : Preadditive M₀) (_ : Linear k M₀)
      (_ : MonoidalLeftAction C₀ M₀) (F : M₀ ⥤ M) (_ : F.LeftLinear C₀),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence := by
  obtain ⟨T, g, hg⟩ := exists_family_forall_exists_iso.{w, v₃, u, u₃} k M hss hfin
  exact ⟨InducedCategory M (orbitObj C₀ g), inferInstance, inferInstance, inferInstance,
    inferInstance, inducedFunctor (orbitObj C₀ g), inferInstance, inferInstance, inferInstance,
    isEquivalence_inducedFunctor_orbitObj g hg⟩

end Small

end TensorCat

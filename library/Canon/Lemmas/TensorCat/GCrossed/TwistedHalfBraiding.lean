/-
Half-braidings twisted by a monoidal functor, and isomorphisms of monoidal functors.
-/
import Canon.TensorCat.GCrossed

/-!
# Twisted half-braidings and monoidally isomorphic functors

Two auxiliary notions for the count of the braided `G`-crossed structures on a fusion category.

* `TensorCat.IsTwistedHalfBraiding X T β`: the family `β Y : X ⊗ Y ⟶ T Y ⊗ X` is a half-braiding
  on `X` twisted by the monoidal functor `T`: its members are isomorphisms, natural in `Y`, and
  `β (Y ⊗ Z)` is the composite of `β Y` and `β Z`.  For `X` of degree `g` in a braided
  `G`-crossed category the crossed braidings `c_{X,-}` form a half-braiding twisted by `T_g`
  (`TensorCat.BraidedGCrossed.isTwistedHalfBraiding`), and composing with a monoidal isomorphism
  `T_g ≅ P` gives one twisted by `P` (`TensorCat.IsTwistedHalfBraiding.comp_iso`).
* `TensorCat.IsMonoidalIso F F' m m'`: the functors `F` and `F'`, with the monoidal structures
  `m` and `m'`, are isomorphic by a monoidal natural isomorphism.  It is symmetric and
  transitive.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

section Twisted

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A half-braiding on the object `X` twisted by the monoidal functor `T`: isomorphisms
`β Y : X ⊗ Y ⟶ T Y ⊗ X`, natural in `Y`, such that `β (Y ⊗ Z)` followed by the comparison
`T (Y ⊗ Z) ⟶ T Y ⊗ T Z` is `β Y` on the first two factors followed by `β Z` on the last two. -/
def IsTwistedHalfBraiding (X : C) (T : C ⥤ C) [T.OplaxMonoidal]
    (β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X) : Prop :=
  (∀ Y : C, IsIso (β Y)) ∧
    (∀ {Y Y' : C} (f : Y ⟶ Y'), X ◁ f ≫ β Y' = β Y ≫ T.map f ▷ X) ∧
    ∀ Y Z : C, (α_ X Y Z).hom ≫ β (Y ⊗ Z) ≫ δ T Y Z ▷ X ≫ (α_ (T.obj Y) (T.obj Z) X).hom =
      β Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ β Z

/-- A half-braiding twisted by `T`, composed with a monoidal isomorphism `T ≅ P`, is a
half-braiding twisted by `P`. -/
theorem IsTwistedHalfBraiding.comp_iso {X : C} {T P : C ⥤ C} [T.Monoidal] [P.Monoidal]
    {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X} (hβ : IsTwistedHalfBraiding X T β) (e : T ≅ P)
    [NatTrans.IsMonoidal e.hom] :
    IsTwistedHalfBraiding X P fun Y => β Y ≫ e.hom.app Y ▷ X := by
  obtain ⟨h1, h2, h3⟩ := hβ
  refine ⟨fun Y => ?_, fun {Y Y'} f => ?_, fun Y Z => ?_⟩
  · have := h1 Y
    infer_instance
  · change X ◁ f ≫ β Y' ≫ e.hom.app Y' ▷ X = (β Y ≫ e.hom.app Y ▷ X) ≫ P.map f ▷ X
    rw [reassoc_of% (h2 f), Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      e.hom.naturality]
  · have key : e.hom.app (Y ⊗ Z) ≫ δ P Y Z = δ T Y Z ≫ (e.hom.app Y ⊗ₘ e.hom.app Z) := by
      rw [← cancel_epi (μ T Y Z), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
        Functor.Monoidal.μ_δ_assoc, Category.comp_id]
    have h3' := h3 Y Z
    have nat : (e.hom.app Y ⊗ₘ e.hom.app Z) ▷ X ≫ (α_ (P.obj Y) (P.obj Z) X).hom =
        (α_ (T.obj Y) (T.obj Z) X).hom ≫ (e.hom.app Y ⊗ₘ e.hom.app Z ▷ X) := by
      rw [← tensorHom_id, associator_naturality, tensorHom_id]
    calc (α_ X Y Z).hom ≫ (β (Y ⊗ Z) ≫ e.hom.app (Y ⊗ Z) ▷ X) ≫ δ P Y Z ▷ X ≫
          (α_ (P.obj Y) (P.obj Z) X).hom
        = ((α_ X Y Z).hom ≫ β (Y ⊗ Z) ≫ δ T Y Z ▷ X ≫ (α_ (T.obj Y) (T.obj Z) X).hom) ≫
            (e.hom.app Y ⊗ₘ e.hom.app Z ▷ X) := by
          rw [Category.assoc, ← comp_whiskerRight_assoc, key, comp_whiskerRight_assoc, nat]
          simp only [Category.assoc]
      _ = (β Y ≫ e.hom.app Y ▷ X) ▷ Z ≫ (α_ (P.obj Y) X Z).hom ≫
            P.obj Y ◁ (β Z ≫ e.hom.app Z ▷ X) := by
          rw [h3']
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, tensorHom_def,
            associator_naturality_left_assoc, ← whisker_exchange_assoc]

end Twisted

section MonoidalIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- The functors `F` and `F'`, with the monoidal structures `m` and `m'`, are isomorphic by a
monoidal natural isomorphism. -/
def IsMonoidalIso (F F' : C ⥤ D) (m : F.Monoidal) (m' : F'.Monoidal) : Prop :=
  ∃ e : F ≅ F', @NatTrans.IsMonoidal C _ _ D _ _ F F' e.hom m.toLaxMonoidal m'.toLaxMonoidal

/-- Being monoidally isomorphic is symmetric. -/
theorem IsMonoidalIso.symm {F F' : C ⥤ D} {m : F.Monoidal} {m' : F'.Monoidal}
    (h : IsMonoidalIso F F' m m') : IsMonoidalIso F' F m' m := by
  let := m
  let := m'
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, inferInstanceAs (NatTrans.IsMonoidal e.inv)⟩

/-- Being monoidally isomorphic is transitive. -/
theorem IsMonoidalIso.trans {F F' F'' : C ⥤ D} {m : F.Monoidal} {m' : F'.Monoidal}
    {m'' : F''.Monoidal} (h : IsMonoidalIso F F' m m') (h' : IsMonoidalIso F' F'' m' m'') :
    IsMonoidalIso F F'' m m'' := by
  let := m
  let := m'
  let := m''
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e ≪≫ e', inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ e'.hom))⟩

end MonoidalIso

section Crossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- In a braided `G`-crossed category the crossed braidings `c_{X,-}` of an object `X` of
degree `g` form a half-braiding on `X` twisted by the functor `T_g` of the action. -/
theorem BraidedGCrossed.isTwistedHalfBraiding (S : BraidedGCrossed k G C) (g : G) (X : C)
    (hX : S.grading.component g X) :
    IsTwistedHalfBraiding X (S.action.F g) fun Y => (S.braiding g X hX Y).hom :=
  ⟨fun _ => inferInstance, fun f => S.braiding_naturality_right g X hX f,
    fun Y Z => S.hexagon_forward g X hX Y Z⟩

end Crossed

end TensorCat

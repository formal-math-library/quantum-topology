/-
The category of pairs of objects of a category, as functors from the discrete walking pair.
-/
import Canon.Lemmas.TensorCat.SimpleBicone
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The direct sum of a category with itself

The direct sum `C ⊕ C` of a category with itself is taken here as the category
`Discrete WalkingPair ⥤ C` of functors from the discrete category on two objects: an object
is a pair of objects of `C`, a morphism is a pair of morphisms, and all the structure that
Mathlib puts on functor categories (abelian, linear, monoidal with the componentwise tensor
product, rigid) is available for it. For `C` the category of finite-dimensional vector
spaces this is the standard example of a multifusion category that is not a fusion
category: its unit object is the pair `(𝟙, 𝟙)`, the sum of the two non-isomorphic simple
objects `(𝟙, 0)` and `(0, 𝟙)`.

This file proves, in Mathlib's terms alone, what is needed to recognise such categories:

* morphisms, zero objects, monomorphisms, epimorphisms, isomorphisms and cokernels are
  computed componentwise (`TensorCat.pair_hom_ext`, `TensorCat.pair_isZero_iff`,
  `TensorCat.pair_mono_iff`, `TensorCat.pair_epi_iff`, `TensorCat.pair_isIso_iff`,
  `TensorCat.pair_nonempty_isColimit_cokernelCofork`);
* morphism spaces are finite dimensional if those of `C` are (`TensorCat.pair_finite_hom`);
* a pair is simple exactly when one entry is simple and the other is zero
  (`TensorCat.pair_simple_iff`), so finitely many simple objects of `C` give finitely many
  of the category of pairs (`TensorCat.pair_finite_simples`);
* the Jordan–Hölder induction, enough projectives and decompositions into simple objects
  pass from `C` to the category of pairs (`TensorCat.pair_induction_simple_extension`,
  `TensorCat.pair_enoughProjectives`, `TensorCat.pair_exists_bicone_simple`);
* the componentwise tensor product is bilinear and rigid
  (`TensorCat.functorCategory_monoidalPreadditive`, `TensorCat.functorCategory_monoidalLinear`,
  `TensorCat.pair_nonempty_rigidCategory`);
* the unit object is not simple and has endomorphisms that are not scalars, while the
  scalars still act faithfully on it (`TensorCat.pair_not_simple_unit`,
  `TensorCat.pair_unit_end_not_surjective`, `TensorCat.pair_unit_end_injective`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w'' w' w v u

section Category

variable {C : Type u} [Category.{v} C]

/-- A natural transformation between functors from the walking pair is determined by its
two components. -/
theorem pair_hom_ext {F G : Discrete WalkingPair ⥤ C} {α β : F ⟶ G}
    (hl : α.app ⟨WalkingPair.left⟩ = β.app ⟨WalkingPair.left⟩)
    (hr : α.app ⟨WalkingPair.right⟩ = β.app ⟨WalkingPair.right⟩) : α = β := by
  ext ⟨j⟩
  cases j
  · exact hl
  · exact hr

/-- A natural transformation between functors from the walking pair is `mapPair` of its
components. -/
theorem pair_hom_eq_mapPair {F G : Discrete WalkingPair ⥤ C} (α : F ⟶ G) :
    α = mapPair (α.app ⟨WalkingPair.left⟩) (α.app ⟨WalkingPair.right⟩) :=
  pair_hom_ext rfl rfl

/-- A functor from the walking pair is the pair of its two values. -/
theorem pair_obj_left_obj_right (F : Discrete WalkingPair ⥤ C) :
    pair (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩) = F := by
  refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => ?_)
  · rcases j with ⟨j⟩
    cases j <;> rfl
  · rcases i with ⟨i⟩
    rcases j with ⟨j⟩
    have h : i = j := Discrete.eq_of_hom f
    subst h
    have hf : f = 𝟙 _ := Subsingleton.elim _ _
    subst hf
    cases i <;> simp <;> rfl

/-- A natural transformation between functors from the walking pair is an isomorphism
exactly when both of its components are. -/
theorem pair_isIso_iff {F G : Discrete WalkingPair ⥤ C} (α : F ⟶ G) :
    IsIso α ↔ IsIso (α.app ⟨WalkingPair.left⟩) ∧ IsIso (α.app ⟨WalkingPair.right⟩) := by
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨hl, hr⟩ ⟨j⟩
    cases j
    · exact hl
    · exact hr

/-- A functor from the walking pair is a zero object exactly when both of its values
are. -/
theorem pair_isZero_iff [HasZeroMorphisms C] (F : Discrete WalkingPair ⥤ C) :
    IsZero F ↔ IsZero (F.obj ⟨WalkingPair.left⟩) ∧ IsZero (F.obj ⟨WalkingPair.right⟩) := by
  constructor
  · intro h
    have h0 : 𝟙 F = 0 := (IsZero.iff_id_eq_zero F).1 h
    constructor
    · rw [IsZero.iff_id_eq_zero]
      simpa using congrArg (fun α => α.app ⟨WalkingPair.left⟩) h0
    · rw [IsZero.iff_id_eq_zero]
      simpa using congrArg (fun α => α.app ⟨WalkingPair.right⟩) h0
  · rintro ⟨hl, hr⟩
    refine Functor.isZero _ ?_
    rintro ⟨j⟩
    cases j
    · exact hl
    · exact hr

end Category

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A natural transformation between functors from the walking pair is zero exactly when
both of its components are. -/
theorem pair_hom_eq_zero_iff {F G : Discrete WalkingPair ⥤ C} (α : F ⟶ G) :
    α = 0 ↔ α.app ⟨WalkingPair.left⟩ = 0 ∧ α.app ⟨WalkingPair.right⟩ = 0 :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨hl, hr⟩ => pair_hom_ext (by simpa using hl)
    (by simpa using hr)⟩

/-- The morphisms between two functors from the walking pair to a linear category with
finite-dimensional morphism spaces form a finite-dimensional space: they are the pairs of
a morphism between the left values and a morphism between the right values. -/
theorem pair_finite_hom (k : Type w) [Field k] [Linear k C]
    (h : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (F G : Discrete WalkingPair ⥤ C) :
    Module.Finite k (F ⟶ G) := by
  let φ : ((F.obj ⟨WalkingPair.left⟩ ⟶ G.obj ⟨WalkingPair.left⟩) ×
      (F.obj ⟨WalkingPair.right⟩ ⟶ G.obj ⟨WalkingPair.right⟩)) →ₗ[k] (F ⟶ G) :=
    { toFun := fun p => mapPair p.1 p.2
      map_add' := fun p q => pair_hom_ext (by simp) (by simp)
      map_smul' := fun a p => pair_hom_ext (by simp) (by simp) }
  have hφ : Function.Surjective φ := fun α =>
    ⟨(α.app ⟨WalkingPair.left⟩, α.app ⟨WalkingPair.right⟩), (pair_hom_eq_mapPair α).symm⟩
  have := h (F.obj ⟨WalkingPair.left⟩) (G.obj ⟨WalkingPair.left⟩)
  have := h (F.obj ⟨WalkingPair.right⟩) (G.obj ⟨WalkingPair.right⟩)
  exact Module.Finite.of_surjective φ hφ

/-- A cokernel cofork in the category of functors from the walking pair is a colimit when
both of its components are: cokernels of pairs are computed componentwise. -/
theorem pair_nonempty_isColimit_cokernelCofork {F G H : Discrete WalkingPair ⥤ C}
    (α : F ⟶ G) (β : G ⟶ H) (w : α ≫ β = 0)
    (wl : α.app ⟨WalkingPair.left⟩ ≫ β.app ⟨WalkingPair.left⟩ = 0)
    (wr : α.app ⟨WalkingPair.right⟩ ≫ β.app ⟨WalkingPair.right⟩ = 0)
    (hl : Nonempty (IsColimit (CokernelCofork.ofπ (β.app ⟨WalkingPair.left⟩) wl)))
    (hr : Nonempty (IsColimit (CokernelCofork.ofπ (β.app ⟨WalkingPair.right⟩) wr))) :
    Nonempty (IsColimit (CokernelCofork.ofπ β w)) := by
  obtain ⟨hl⟩ := hl
  obtain ⟨hr⟩ := hr
  have hcomp : ∀ {K : Discrete WalkingPair ⥤ C} (g : G ⟶ K), α ≫ g = 0 →
      α.app ⟨WalkingPair.left⟩ ≫ g.app ⟨WalkingPair.left⟩ = 0 ∧
        α.app ⟨WalkingPair.right⟩ ≫ g.app ⟨WalkingPair.right⟩ = 0 := by
    intro K g hg
    exact ⟨by simpa using congrArg (fun t => t.app ⟨WalkingPair.left⟩) hg,
      by simpa using congrArg (fun t => t.app ⟨WalkingPair.right⟩) hg⟩
  refine ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun {K} g hg => mapPair
      (CokernelCofork.IsColimit.desc' hl (g.app ⟨WalkingPair.left⟩) (hcomp g hg).1).1
      (CokernelCofork.IsColimit.desc' hr (g.app ⟨WalkingPair.right⟩) (hcomp g hg).2).1) ?_ ?_⟩
  · intro K g hg
    exact pair_hom_ext
      (CokernelCofork.IsColimit.desc' hl (g.app ⟨WalkingPair.left⟩) (hcomp g hg).1).2
      (CokernelCofork.IsColimit.desc' hr (g.app ⟨WalkingPair.right⟩) (hcomp g hg).2).2
  · intro K g hg m hm
    refine pair_hom_ext ?_ ?_
    · apply Cofork.IsColimit.hom_ext hl
      rw [mapPair_left]
      rw [(CokernelCofork.IsColimit.desc' hl (g.app ⟨WalkingPair.left⟩) (hcomp g hg).1).2,
        ← hm]
      rfl
    · apply Cofork.IsColimit.hom_ext hr
      rw [mapPair_right]
      rw [(CokernelCofork.IsColimit.desc' hr (g.app ⟨WalkingPair.right⟩) (hcomp g hg).2).2,
        ← hm]
      rfl

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A natural transformation between functors from the walking pair is a monomorphism
exactly when both of its components are. -/
theorem pair_mono_iff {F G : Discrete WalkingPair ⥤ C} (α : F ⟶ G) :
    Mono α ↔ Mono (α.app ⟨WalkingPair.left⟩) ∧ Mono (α.app ⟨WalkingPair.right⟩) := by
  rw [NatTrans.mono_iff_mono_app]
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨hl, hr⟩ ⟨j⟩
    cases j
    · exact hl
    · exact hr

/-- A natural transformation between functors from the walking pair is an epimorphism
exactly when both of its components are. -/
theorem pair_epi_iff {F G : Discrete WalkingPair ⥤ C} (α : F ⟶ G) :
    Epi α ↔ Epi (α.app ⟨WalkingPair.left⟩) ∧ Epi (α.app ⟨WalkingPair.right⟩) := by
  rw [NatTrans.epi_iff_epi_app]
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨hl, hr⟩ ⟨j⟩
    cases j
    · exact hl
    · exact hr

/-- A functor from the walking pair whose left value is simple and whose right value is
zero is a simple object of the functor category. -/
theorem pair_simple_of_simple_left {F : Discrete WalkingPair ⥤ C}
    (hl : Simple (F.obj ⟨WalkingPair.left⟩)) (hr : IsZero (F.obj ⟨WalkingPair.right⟩)) :
    Simple F := by
  refine ⟨fun {G} α _ => ?_⟩
  have hmono := (pair_mono_iff α).1 inferInstance
  constructor
  · intro hiso hzero
    have h1 := ((pair_isIso_iff α).1 hiso).1
    have h2 : α.app ⟨WalkingPair.left⟩ = 0 := by rw [hzero]; rfl
    apply id_nonzero (F.obj ⟨WalkingPair.left⟩)
    calc 𝟙 (F.obj ⟨WalkingPair.left⟩)
        = inv (α.app ⟨WalkingPair.left⟩) ≫ α.app ⟨WalkingPair.left⟩ := by simp
      _ = 0 := (congrArg (fun t => inv (α.app ⟨WalkingPair.left⟩) ≫ t) h2).trans comp_zero
  · intro hne
    rw [pair_isIso_iff]
    constructor
    · have hne' : α.app ⟨WalkingPair.left⟩ ≠ 0 := fun h0 =>
        hne ((pair_hom_eq_zero_iff α).2 ⟨h0, hr.eq_of_tgt _ _⟩)
      have := hmono.1
      exact isIso_of_mono_of_nonzero hne'
    · have := hmono.2
      have hz : IsZero (G.obj ⟨WalkingPair.right⟩) :=
        IsZero.of_mono (α.app ⟨WalkingPair.right⟩) hr
      exact ⟨⟨hr.to_ _, hz.eq_of_src _ _, hr.eq_of_src _ _⟩⟩

/-- A functor from the walking pair whose left value is zero and whose right value is
simple is a simple object of the functor category. -/
theorem pair_simple_of_simple_right {F : Discrete WalkingPair ⥤ C}
    (hl : IsZero (F.obj ⟨WalkingPair.left⟩)) (hr : Simple (F.obj ⟨WalkingPair.right⟩)) :
    Simple F := by
  refine ⟨fun {G} α _ => ?_⟩
  have hmono := (pair_mono_iff α).1 inferInstance
  constructor
  · intro hiso hzero
    have h1 := ((pair_isIso_iff α).1 hiso).2
    have h2 : α.app ⟨WalkingPair.right⟩ = 0 := by rw [hzero]; rfl
    apply id_nonzero (F.obj ⟨WalkingPair.right⟩)
    calc 𝟙 (F.obj ⟨WalkingPair.right⟩)
        = inv (α.app ⟨WalkingPair.right⟩) ≫ α.app ⟨WalkingPair.right⟩ := by simp
      _ = 0 := (congrArg (fun t => inv (α.app ⟨WalkingPair.right⟩) ≫ t) h2).trans comp_zero
  · intro hne
    rw [pair_isIso_iff]
    constructor
    · have := hmono.1
      have hz : IsZero (G.obj ⟨WalkingPair.left⟩) :=
        IsZero.of_mono (α.app ⟨WalkingPair.left⟩) hl
      exact ⟨⟨hl.to_ _, hz.eq_of_src _ _, hl.eq_of_src _ _⟩⟩
    · have hne' : α.app ⟨WalkingPair.right⟩ ≠ 0 := fun h0 =>
        hne ((pair_hom_eq_zero_iff α).2 ⟨hl.eq_of_tgt _ _, h0⟩)
      have := hmono.2
      exact isIso_of_mono_of_nonzero hne'

/-- If a functor from the walking pair is simple and its right value is zero, then its left
value is simple. -/
theorem pair_simple_left_of_simple {F : Discrete WalkingPair ⥤ C} (hF : Simple F)
    (hr : IsZero (F.obj ⟨WalkingPair.right⟩)) : Simple (F.obj ⟨WalkingPair.left⟩) := by
  refine ⟨fun {W} f _ => ?_⟩
  let β : pair W (F.obj ⟨WalkingPair.right⟩) ⟶ F := mapPair f (𝟙 _)
  have hβ : Mono β := (pair_mono_iff β).2
    ⟨‹Mono f›, (inferInstance : Mono (𝟙 (F.obj ⟨WalkingPair.right⟩)))⟩
  constructor
  · intro hiso h0
    have hz : IsZero (F.obj ⟨WalkingPair.left⟩) := by
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 (F.obj ⟨WalkingPair.left⟩) = inv f ≫ f := by simp
        _ = 0 := (congrArg (fun t => inv f ≫ t) h0).trans comp_zero
    exact Simple.not_isZero F ((pair_isZero_iff F).2 ⟨hz, hr⟩)
  · intro hne
    have hβne : β ≠ 0 := fun h0 => hne (((pair_hom_eq_zero_iff β).1 h0).1)
    have hiso : IsIso β := isIso_of_mono_of_nonzero hβne
    exact ((pair_isIso_iff β).1 hiso).1

/-- If a functor from the walking pair is simple and its left value is zero, then its right
value is simple. -/
theorem pair_simple_right_of_simple {F : Discrete WalkingPair ⥤ C} (hF : Simple F)
    (hl : IsZero (F.obj ⟨WalkingPair.left⟩)) : Simple (F.obj ⟨WalkingPair.right⟩) := by
  refine ⟨fun {W} f _ => ?_⟩
  let β : pair (F.obj ⟨WalkingPair.left⟩) W ⟶ F := mapPair (𝟙 _) f
  have hβ : Mono β := (pair_mono_iff β).2
    ⟨(inferInstance : Mono (𝟙 (F.obj ⟨WalkingPair.left⟩))), ‹Mono f›⟩
  constructor
  · intro hiso h0
    have hz : IsZero (F.obj ⟨WalkingPair.right⟩) := by
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 (F.obj ⟨WalkingPair.right⟩) = inv f ≫ f := by simp
        _ = 0 := (congrArg (fun t => inv f ≫ t) h0).trans comp_zero
    exact Simple.not_isZero F ((pair_isZero_iff F).2 ⟨hl, hz⟩)
  · intro hne
    have hβne : β ≠ 0 := fun h0 => hne (((pair_hom_eq_zero_iff β).1 h0).2)
    have hiso : IsIso β := isIso_of_mono_of_nonzero hβne
    exact ((pair_isIso_iff β).1 hiso).2

open ZeroObject in
/-- The simple objects of the category of functors from the walking pair: a functor is
simple exactly when one of its two values is simple and the other one is zero. -/
theorem pair_simple_iff (F : Discrete WalkingPair ⥤ C) :
    Simple F ↔ (Simple (F.obj ⟨WalkingPair.left⟩) ∧ IsZero (F.obj ⟨WalkingPair.right⟩)) ∨
      (IsZero (F.obj ⟨WalkingPair.left⟩) ∧ Simple (F.obj ⟨WalkingPair.right⟩)) := by
  constructor
  · intro hF
    -- the subobject of `F` with the same left value and zero right value
    let α : pair (F.obj ⟨WalkingPair.left⟩) (0 : C) ⟶ F := mapPair (𝟙 _) 0
    have hα : Mono α := (pair_mono_iff α).2
      ⟨(inferInstance : Mono (𝟙 (F.obj ⟨WalkingPair.left⟩))),
        ⟨fun g h _ => (isZero_zero C).eq_of_tgt g h⟩⟩
    by_cases h0 : α = 0
    · right
      have hz : IsZero (F.obj ⟨WalkingPair.left⟩) := by
        rw [IsZero.iff_id_eq_zero]
        exact ((pair_hom_eq_zero_iff α).1 h0).1
      exact ⟨hz, pair_simple_right_of_simple hF hz⟩
    · left
      have hiso : IsIso α := isIso_of_mono_of_nonzero h0
      have hiso' : IsIso (α.app ⟨WalkingPair.right⟩) := ((pair_isIso_iff α).1 hiso).2
      have hz : IsZero (F.obj ⟨WalkingPair.right⟩) :=
        (isZero_zero C).of_iso (asIso (α.app ⟨WalkingPair.right⟩)).symm
      exact ⟨pair_simple_left_of_simple hF hz, hz⟩
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
    · exact pair_simple_of_simple_left hl hr
    · exact pair_simple_of_simple_right hl hr

open ZeroObject in
/-- The Jordan–Hölder induction passes from a category to its category of pairs. Suppose
that in `C` every property of objects that holds for zero objects and passes from a
subobject to the whole object when the quotient is simple holds for all objects. Then the
same is true in the category of functors from the walking pair to `C`: a pair is built up
by extending first its left value and then its right value. -/
theorem pair_induction_simple_extension
    (hC : ∀ P : C → Prop, (∀ X : C, IsZero X → P X) →
      (∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
        Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y) →
      ∀ X : C, P X)
    {Q : (Discrete WalkingPair ⥤ C) → Prop}
    (zero : ∀ F : Discrete WalkingPair ⥤ C, IsZero F → Q F)
    (step : ∀ {F G H : Discrete WalkingPair ⥤ C} (i : F ⟶ G) (p : G ⟶ H) (w : i ≫ p = 0),
      Mono i → Nonempty (IsColimit (CokernelCofork.ofπ p w)) → Q F → Simple H → Q G)
    (F : Discrete WalkingPair ⥤ C) : Q F := by
  -- pairs with zero right value, by induction on the left value
  have h1 : ∀ X Y : C, IsZero Y → Q (pair X Y) := by
    intro X
    refine hC (fun X => ∀ Y : C, IsZero Y → Q (pair X Y)) ?_ ?_ X
    · intro X hX Y hY
      exact zero _ ((pair_isZero_iff _).2 ⟨hX, hY⟩)
    · intro X X' Z i p w hi hp hX hZ Y hY
      have w' : (mapPair i (𝟙 Y) : pair X Y ⟶ pair X' Y) ≫
          (mapPair p 0 : pair X' Y ⟶ pair Z Y) = 0 :=
        pair_hom_ext w comp_zero
      refine step (mapPair i (𝟙 Y) : pair X Y ⟶ pair X' Y)
        (mapPair p 0 : pair X' Y ⟶ pair Z Y) w'
        ((pair_mono_iff _).2 ⟨hi, (inferInstance : Mono (𝟙 Y))⟩) ?_ (hX Y hY)
        (pair_simple_of_simple_left hZ hY)
      exact pair_nonempty_isColimit_cokernelCofork _ _ w' w comp_zero hp
        ⟨CokernelCofork.IsColimit.ofEpiOfIsZero _ (inferInstance : Epi (𝟙 Y)) hY⟩
  -- all pairs, by induction on the right value
  have h2 : ∀ Y X : C, Q (pair X Y) := by
    intro Y
    refine hC (fun Y => ∀ X : C, Q (pair X Y)) ?_ ?_ Y
    · intro Y hY X
      exact h1 X Y hY
    · intro Y Y' Z i p w hi hp hY hZ X
      have w' : (mapPair (𝟙 X) i : pair X Y ⟶ pair X Y') ≫
          (mapPair 0 p : pair X Y' ⟶ pair (0 : C) Z) = 0 :=
        pair_hom_ext comp_zero w
      refine step (mapPair (𝟙 X) i : pair X Y ⟶ pair X Y')
        (mapPair 0 p : pair X Y' ⟶ pair (0 : C) Z) w'
        ((pair_mono_iff _).2 ⟨(inferInstance : Mono (𝟙 X)), hi⟩) ?_ (hY X)
        (pair_simple_of_simple_right (isZero_zero C) hZ)
      exact pair_nonempty_isColimit_cokernelCofork _ _ w' comp_zero w
        ⟨CokernelCofork.IsColimit.ofEpiOfIsZero _ (inferInstance : Epi (𝟙 X))
          (isZero_zero C)⟩ hp
  rw [← pair_obj_left_obj_right F]
  exact h2 _ _

/-- A functor from the walking pair with projective values is a projective object of the
functor category. -/
theorem pair_projective {F : Discrete WalkingPair ⥤ C}
    (hl : Projective (F.obj ⟨WalkingPair.left⟩))
    (hr : Projective (F.obj ⟨WalkingPair.right⟩)) : Projective F := by
  refine ⟨fun {E G} f e he => ?_⟩
  obtain ⟨h1, h2⟩ := (pair_epi_iff e).1 he
  exact ⟨mapPair (Projective.factorThru (f.app ⟨WalkingPair.left⟩) (e.app ⟨WalkingPair.left⟩))
    (Projective.factorThru (f.app ⟨WalkingPair.right⟩) (e.app ⟨WalkingPair.right⟩)),
    pair_hom_ext (by simp) (by simp)⟩

/-- If `C` has enough projectives, so has the category of functors from the walking pair
to `C`. -/
theorem pair_enoughProjectives [EnoughProjectives C] :
    EnoughProjectives (Discrete WalkingPair ⥤ C) := by
  refine ⟨fun F => ⟨?_⟩⟩
  exact
    { p := pair (Projective.over (F.obj ⟨WalkingPair.left⟩))
        (Projective.over (F.obj ⟨WalkingPair.right⟩))
      projective := pair_projective
        (inferInstance : Projective (Projective.over (F.obj ⟨WalkingPair.left⟩)))
        (inferInstance : Projective (Projective.over (F.obj ⟨WalkingPair.right⟩)))
      f := mapPair (Projective.π _) (Projective.π _)
      epi := (pair_epi_iff _).2
        ⟨(inferInstance : Epi (Projective.π (F.obj ⟨WalkingPair.left⟩))),
          (inferInstance : Epi (Projective.π (F.obj ⟨WalkingPair.right⟩)))⟩ }

open ZeroObject in
/-- If a finite list of simple objects of `C` contains every simple object up to
isomorphism, then the pairs with one entry from the list and the other entry zero form such
a list for the category of functors from the walking pair to `C`. -/
theorem pair_finite_simples
    (h : ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    ∃ (n : ℕ) (S : Fin n → Discrete WalkingPair ⥤ C),
      (∀ i, Simple (S i)) ∧
        ∀ F : Discrete WalkingPair ⥤ C, Simple F → ∃ i, Nonempty (F ≅ S i) := by
  obtain ⟨n, S, hS, hall⟩ := h
  let T : Fin n ⊕ Fin n → Discrete WalkingPair ⥤ C :=
    Sum.elim (fun i => pair (S i) (0 : C)) (fun i => pair (0 : C) (S i))
  have hT : ∀ j, Simple (T j) := by
    rintro (i | i)
    · exact pair_simple_of_simple_left (hS i) (isZero_zero C)
    · exact pair_simple_of_simple_right (isZero_zero C) (hS i)
  have hTall : ∀ F : Discrete WalkingPair ⥤ C, Simple F → ∃ j, Nonempty (F ≅ T j) := by
    intro F hF
    rcases (pair_simple_iff F).1 hF with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · obtain ⟨i, ⟨e⟩⟩ := hall _ hl
      let α : F ⟶ pair (S i) (0 : C) := mapPair e.hom 0
      have hα : IsIso α := (pair_isIso_iff α).2
        ⟨(inferInstance : IsIso e.hom),
          ⟨⟨(isZero_zero C).to_ _, hr.eq_of_src _ _, (isZero_zero C).eq_of_src _ _⟩⟩⟩
      exact ⟨Sum.inl i, ⟨@asIso _ _ _ _ α hα⟩⟩
    · obtain ⟨i, ⟨e⟩⟩ := hall _ hr
      let α : F ⟶ pair (0 : C) (S i) := mapPair 0 e.hom
      have hα : IsIso α := (pair_isIso_iff α).2
        ⟨⟨⟨(isZero_zero C).to_ _, hl.eq_of_src _ _, (isZero_zero C).eq_of_src _ _⟩⟩,
          (inferInstance : IsIso e.hom)⟩
      exact ⟨Sum.inr i, ⟨@asIso _ _ _ _ α hα⟩⟩
  refine ⟨n + n, T ∘ finSumFinEquiv.symm, fun i => hT _, fun F hF => ?_⟩
  obtain ⟨j, ⟨e⟩⟩ := hTall F hF
  exact ⟨finSumFinEquiv j, ⟨e ≪≫ eqToIso (by simp)⟩⟩

/-- If `X` is a finite direct sum of simple objects of `C` and `Y` is a zero object, then
the pair of `X` and `Y` is a finite direct sum of simple objects of the category of functors
from the walking pair to `C`. -/
theorem pair_exists_bicone_simple_left {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    {Y : C} (hY : IsZero Y) :
    ∃ (n : ℕ) (S : Fin n → Discrete WalkingPair ⥤ C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (pair X Y ≅ b.pt) := by
  classical
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨b', ⟨hb'⟩, rfl⟩ := exists_bicone_eq_of_iso b hb e
  let d : Bicone (fun i => pair (S i) Y) :=
    { pt := pair b'.pt Y
      π := fun i => mapPair (b'.π i) 0
      ι := fun i => mapPair (b'.ι i) 0
      ι_π := fun i j => by
        by_cases h : i = j
        · subst h
          rw [dif_pos rfl]
          exact pair_hom_ext (bicone_ι_π_self b' i) (hY.eq_of_src _ _)
        · rw [dif_neg h]
          exact pair_hom_ext (bicone_ι_π_ne b' h) (hY.eq_of_src _ _) }
  refine ⟨n, fun i => pair (S i) Y, d, fun i => pair_simple_of_simple_left (hS i) hY,
    ⟨isBilimitOfTotal d ?_⟩, ⟨Iso.refl _⟩⟩
  refine pair_hom_ext ?_ (hY.eq_of_src _ _)
  rw [NatTrans.app_sum]
  exact IsBilimit.total hb'

/-- If `X` is a zero object and `Y` is a finite direct sum of simple objects of `C`, then
the pair of `X` and `Y` is a finite direct sum of simple objects of the category of functors
from the walking pair to `C`. -/
theorem pair_exists_bicone_simple_right {Y : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    {X : C} (hX : IsZero X) :
    ∃ (n : ℕ) (S : Fin n → Discrete WalkingPair ⥤ C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (pair X Y ≅ b.pt) := by
  classical
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨b', ⟨hb'⟩, rfl⟩ := exists_bicone_eq_of_iso b hb e
  let d : Bicone (fun i => pair X (S i)) :=
    { pt := pair X b'.pt
      π := fun i => mapPair 0 (b'.π i)
      ι := fun i => mapPair 0 (b'.ι i)
      ι_π := fun i j => by
        by_cases h : i = j
        · subst h
          rw [dif_pos rfl]
          exact pair_hom_ext (hX.eq_of_src _ _) (bicone_ι_π_self b' i)
        · rw [dif_neg h]
          exact pair_hom_ext (hX.eq_of_src _ _) (bicone_ι_π_ne b' h) }
  refine ⟨n, fun i => pair X (S i), d, fun i => pair_simple_of_simple_right hX (hS i),
    ⟨isBilimitOfTotal d ?_⟩, ⟨Iso.refl _⟩⟩
  refine pair_hom_ext (hX.eq_of_src _ _) ?_
  rw [NatTrans.app_sum]
  exact IsBilimit.total hb'

open ZeroObject in
/-- A functor from the walking pair whose two values are finite direct sums of simple
objects of `C` is a finite direct sum of simple objects of the functor category: it is the
biproduct of the pair of its left value and zero with the pair of zero and its right
value. -/
theorem pair_exists_bicone_simple (F : Discrete WalkingPair ⥤ C)
    (hl : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (F.obj ⟨WalkingPair.left⟩ ≅ b.pt))
    (hr : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (F.obj ⟨WalkingPair.right⟩ ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → Discrete WalkingPair ⥤ C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (F ≅ b.pt) := by
  let c : BinaryBicone (pair (F.obj ⟨WalkingPair.left⟩) (0 : C))
      (pair (0 : C) (F.obj ⟨WalkingPair.right⟩)) :=
    { pt := F
      fst := mapPair (𝟙 _) 0
      snd := mapPair 0 (𝟙 _)
      inl := mapPair (𝟙 _) 0
      inr := mapPair 0 (𝟙 _)
      inl_fst := pair_hom_ext (Category.comp_id _) ((isZero_zero C).eq_of_src _ _)
      inl_snd := pair_hom_ext comp_zero ((isZero_zero C).eq_of_src _ _)
      inr_fst := pair_hom_ext ((isZero_zero C).eq_of_src _ _) comp_zero
      inr_snd := pair_hom_ext ((isZero_zero C).eq_of_src _ _) (Category.comp_id _) }
  have hc : c.IsBilimit := isBinaryBilimitOfTotal c
    (pair_hom_ext
      (by
        rw [NatTrans.app_add]
        change 𝟙 _ ≫ 𝟙 _ + (0 : F.obj ⟨WalkingPair.left⟩ ⟶ (0 : C)) ≫ 0 = 𝟙 _
        simp)
      (by
        rw [NatTrans.app_add]
        change (0 : F.obj ⟨WalkingPair.right⟩ ⟶ (0 : C)) ≫ 0 + 𝟙 _ ≫ 𝟙 _ = 𝟙 _
        simp))
  exact exists_bicone_simple_of_binaryBicone c hc
    (pair_exists_bicone_simple_left hl (isZero_zero C))
    (pair_exists_bicone_simple_right hr (isZero_zero C))

end Abelian

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The category of functors from the walking pair to a rigid monoidal category is rigid:
duals are taken in each component. -/
theorem pair_nonempty_rigidCategory (h : Nonempty (RigidCategory C)) :
    Nonempty (RigidCategory (Discrete WalkingPair ⥤ C)) := by
  obtain ⟨_⟩ := h
  exact ⟨inferInstance⟩

end Rigid

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The pointwise tensor product of functors into a monoidal preadditive category is
additive in each variable. -/
theorem functorCategory_monoidalPreadditive (J : Type w) [Category.{w'} J]
    [MonoidalPreadditive C] : MonoidalPreadditive (J ⥤ C) where
  whiskerLeft_zero := by
    intro X Y Z
    ext j
    exact MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := by
    intro X Y Z
    ext j
    exact MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := by
    intro X Y Z f g
    ext j
    exact MonoidalPreadditive.whiskerLeft_add _ _
  add_whiskerRight := by
    intro X Y Z f g
    ext j
    exact MonoidalPreadditive.add_whiskerRight _ _

/-- The pointwise tensor product of functors into a monoidal linear category is linear in
each variable. -/
theorem functorCategory_monoidalLinear (k : Type w'') [Field k] [Linear k C] (J : Type w)
    [Category.{w'} J] [MonoidalPreadditive C] [MonoidalLinear k C] :
    @MonoidalLinear k _ (J ⥤ C) _ _ _ _ (functorCategory_monoidalPreadditive J) :=
  @MonoidalLinear.mk k _ (J ⥤ C) _ _ _ _ (functorCategory_monoidalPreadditive J)
    (by
      intro X Y Z r f
      ext j
      exact MonoidalLinear.whiskerLeft_smul _ _ _)
    (by
      intro r Y Z f X
      ext j
      exact MonoidalLinear.smul_whiskerRight _ _ _)

/-- The unit object of the category of functors from the walking pair to a linear monoidal
category with non-zero unit object has an endomorphism that is not a scalar multiple of the
identity: the identity on the left component and zero on the right component. So the
scalars do not exhaust the endomorphisms of the unit object. -/
theorem pair_unit_end_not_surjective (k : Type w) [Field k] [Linear k C]
    (h : 𝟙 (𝟙_ C) ≠ 0) :
    ¬ Function.Surjective (algebraMap k (End (𝟙_ (Discrete WalkingPair ⥤ C)))) := by
  intro hs
  obtain ⟨a, ha⟩ := hs (mapPair (𝟙 (𝟙_ C)) 0 : 𝟙_ (Discrete WalkingPair ⥤ C) ⟶ 𝟙_ _)
  rw [Algebra.algebraMap_eq_smul_one] at ha
  have hl : a • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := congrArg (fun t => t.app ⟨WalkingPair.left⟩) ha
  have hr : a • 𝟙 (𝟙_ C) = 0 := congrArg (fun t => t.app ⟨WalkingPair.right⟩) ha
  exact h (hl.symm.trans hr)

/-- The scalars act faithfully on the unit object of the category of functors from the
walking pair to a linear monoidal category with non-zero unit object. -/
theorem pair_unit_end_injective (k : Type w) [Field k] [Linear k C] (h : 𝟙 (𝟙_ C) ≠ 0) :
    Function.Injective (algebraMap k (End (𝟙_ (Discrete WalkingPair ⥤ C)))) := by
  intro a b hab
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
  have hl : a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C) :=
    congrArg (fun t => t.app ⟨WalkingPair.left⟩) hab
  by_contra hne
  have hsub : (a - b) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, hl, sub_self]
  apply h
  calc 𝟙 (𝟙_ C) = (a - b)⁻¹ • (a - b) • 𝟙 (𝟙_ C) := by
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    _ = 0 := by rw [hsub, smul_zero]

end Monoidal

section AbelianMonoidal

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- The unit object of the category of functors from the walking pair to an abelian
monoidal category is never simple: both of its values are the unit object of `C`, whereas
a simple functor has a zero value and a simple one. -/
theorem pair_not_simple_unit : ¬ Simple (𝟙_ (Discrete WalkingPair ⥤ C)) := by
  intro h
  rcases (pair_simple_iff _).1 h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact @Simple.not_isZero _ _ _ (𝟙_ C) hl hr
  · exact @Simple.not_isZero _ _ _ (𝟙_ C) hr hl

end AbelianMonoidal

end TensorCat

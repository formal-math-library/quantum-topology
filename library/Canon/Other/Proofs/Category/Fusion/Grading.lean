import Canon.Other.Proofs.Category.Fusion.Subcategory
import Canon.Other.Proofs.Category.TensorEquivalence

/-!
# Gradings of semisimple tensor categories

A grading of a semisimple tensor category by a group assigns a degree to every isomorphism
class of simple objects, multiplicatively for the tensor product. Each degree gives a component,
the full subcategory of the direct sums of simple objects of that degree, and the component of the
neutral element is a tensor subcategory, the trivial component.
-/

universe w v v' u u' g

namespace Canon

open CategoryTheory Limits MonoidalCategory ObjectProperty

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- A grading of a semisimple tensor category by a group `G`: a degree for each isomorphism
class of simple objects such that `deg Z = deg X * deg Y` whenever `X`, `Y`, `Z` are simple and
`Z` occurs in `X ⊗ Y`.


-/
@[ext]
structure Grading (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] [IsSemisimpleCategory C] (G : Type g) [Group G] where
  /-- The degree of a class of simple objects. -/
  degree : SimpleClass C → G
  /-- Degrees multiply under the tensor product. -/
  degree_tensor : ∀ (X Y Z : C) [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y), f ≠ 0 →
    degree (SimpleClass.mk Z) = degree (SimpleClass.mk X) * degree (SimpleClass.mk Y)

variable {C} [MonoidalPreadditive C] [RigidCategory C] [IsSemisimpleCategory C]

namespace Grading

variable {G : Type g} [Group G] (Γ : Grading C G)

/-- The component of degree `g` of a grading: the full subcategory of the objects all whose simple
constituents have degree `g`.


-/
def component (g : G) : ObjectProperty C := fun X =>
  ∀ (Z : C) [Simple Z] (f : Z ⟶ X), f ≠ 0 → Γ.degree (SimpleClass.mk Z) = g

/-- A grading is faithful if no component is zero, that is, every group element is the degree of
some simple object.

-/
def IsFaithful : Prop :=
  Function.Surjective Γ.degree

/-- A grading is trivial if every simple object has degree `1`.

-/
def IsTrivial : Prop :=
  ∀ s, Γ.degree s = 1

theorem degree_eq_of_component {g : G} {S X : C} [Simple S] (r : Retract S X)
    (h : Γ.component g X) : Γ.degree (SimpleClass.mk S) = g :=
  h S r.i fun e => id_nonzero S (by rw [← r.retract, e, zero_comp])

theorem component_simple_iff (g : G) (X : C) [Simple X] :
    Γ.component g X ↔ Γ.degree (SimpleClass.mk X) = g := by
  refine ⟨fun h => h X (𝟙 X) (id_nonzero X), fun h Z _ f hf => ?_⟩
  have := isIso_of_hom_simple hf
  rw [← h]
  exact congrArg Γ.degree (SimpleClass.mk_eq_mk_iff.2 ⟨asIso f⟩)

instance (g : G) : (Γ.component g).IsClosedUnderSubobjects where
  prop_of_mono i _ hY Z _ f hf :=
    hY Z (f ≫ i) fun e => hf (by rwa [← cancel_mono i, zero_comp])

instance (g : G) : (Γ.component g).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun X ⟨p⟩ Z _ f hf => by
    obtain ⟨j, hj⟩ : ∃ j, f ≫ p.π.app j ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hf (p.isLimit.hom_ext fun j => by simp [hall j])
    exact p.prop_diag_obj j Z _ hj⟩

section Semisimple

instance (g : G) : (Γ.component g).IsClosedUnderQuotients where
  prop_of_epi p _ hX Z _ f hf := by
    obtain ⟨r, rfl⟩ := exists_retract_of_epi p
    exact hX Z (f ≫ r.i) fun e => hf (by simpa using congrArg (· ≫ r.r) e)

/-- The tensor product carries the components of degrees `g` and `h` into that of degree
`g * h`. -/
theorem component_tensor {g h : G} {X Y : C} (hX : Γ.component g X) (hY : Γ.component h Y) :
    Γ.component (g * h) (X ⊗ Y) := by
  intro Z _ f hf
  obtain ⟨n, S, p, s, hS, hsp, hX'⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  obtain ⟨i, hi⟩ : ∃ i, f ≫ p i ▷ Y ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.comp_id f, ← id_whiskerRight, ← hX', sum_whiskerRight, Preadditive.comp_sum]
    simp [reassoc_of% hall]
  obtain ⟨m, T, q, t, hT, htq, hY'⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject Y).exists_total
  obtain ⟨j, hj⟩ : ∃ j, (f ≫ p i ▷ Y) ≫ S i ◁ q j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hi ?_
    rw [← Category.comp_id (f ≫ p i ▷ Y), ← whiskerLeft_id, ← hY', whiskerLeft_sum,
      Preadditive.comp_sum]
    simp only [whiskerLeft_comp, ← Category.assoc, hall, zero_comp, Finset.sum_const_zero]
  have := hS i
  have := hT j
  rw [Γ.degree_tensor (S i) (T j) Z _ hj, Γ.degree_eq_of_component ⟨s i, p i, hsp i⟩ hX,
    Γ.degree_eq_of_component ⟨t j, q j, htq j⟩ hY]

/-- Every simple constituent of the unit object has degree `1`. -/
theorem component_one_unit : Γ.component 1 (𝟙_ C) := by
  intro Z _ f hf
  have := mono_of_nonzero_from_simple hf
  obtain ⟨r, rfl⟩ := exists_retract_of_mono f
  obtain ⟨n, S, p, s, hS, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject (𝟙_ C)).exists_total
  obtain ⟨j, hj⟩ : ∃ j, Z ◁ p j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_nonzero Z ?_
    rw [← Category.comp_id (𝟙 Z), ← (ρ_ Z).inv_hom_id, ← Category.id_comp (ρ_ Z).hom,
      ← whiskerLeft_id, ← htot, whiskerLeft_sum]
    simp [hall]
  have := hS j
  have : IsSplitMono (Z ◁ s j ≫ (ρ_ Z).hom) :=
    ⟨⟨⟨(ρ_ Z).inv ≫ Z ◁ p j, by simp [← whiskerLeft_comp, hsp j]⟩⟩⟩
  have : IsSplitMono (r.i ▷ S j ≫ (λ_ (S j)).hom) :=
    ⟨⟨⟨(λ_ (S j)).inv ≫ r.r ▷ S j, by simp [← comp_whiskerRight]⟩⟩⟩
  have hne : 𝟙 (Z ⊗ S j) ≠ 0 := fun e => hj (by rw [← Category.comp_id (Z ◁ p j), e, comp_zero])
  have : IsIso (Z ◁ s j ≫ (ρ_ Z).hom) :=
    isIso_of_mono_of_nonzero fun e => hne ((IsZero.iff_isSplitMono_eq_zero _).2 e |>.eq_of_src _ _)
  have : IsIso (r.i ▷ S j ≫ (λ_ (S j)).hom) :=
    isIso_of_mono_of_nonzero fun e => hne ((IsZero.iff_isSplitMono_eq_zero _).2 e |>.eq_of_src _ _)
  let a := asIso (Z ◁ s j ≫ (ρ_ Z).hom)
  let c := asIso (r.i ▷ S j ≫ (λ_ (S j)).hom)
  have hdeg := Γ.degree_tensor Z (S j) Z a.inv fun e => id_nonzero Z (by
    rw [← a.inv_hom_id, e, zero_comp])
  have hb : SimpleClass.mk (S j) = SimpleClass.mk Z :=
    SimpleClass.mk_eq_mk_iff.2 ⟨c.symm ≪≫ a⟩
  rw [hb] at hdeg
  exact left_eq_mul.1 hdeg

theorem degree_eq_one_of_comp_ne_zero {W X : C} [Simple W] (hX : Γ.component 1 X)
    {f : W ⊗ X ⟶ 𝟙_ C} (hf : f ≠ 0) : Γ.degree (SimpleClass.mk W) = 1 := by
  obtain ⟨n, S, p, s, hS, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  obtain ⟨i, hi⟩ : ∃ i, W ◁ s i ≫ f ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.id_comp f, ← whiskerLeft_id, ← htot, whiskerLeft_sum, Preadditive.sum_comp]
    simp [hall]
  obtain ⟨U, _, r, hr⟩ := exists_simple_retract_of_comp_ne_zero hi
  have := hS i
  have := epi_of_nonzero_to_simple hr
  obtain ⟨t, ht⟩ := exists_section_of_simple ((W ◁ s i ≫ f) ≫ r.r)
  have h := Γ.degree_tensor W (S i) U t fun e => id_nonzero U (by rw [← ht, e, zero_comp])
  rwa [Γ.degree_eq_of_component r Γ.component_one_unit,
    Γ.degree_eq_of_component ⟨s i, p i, hsp i⟩ hX, mul_one, eq_comm] at h

theorem degree_eq_one_of_comp_ne_zero' {W X : C} [Simple W] (hX : Γ.component 1 X)
    {f : X ⊗ W ⟶ 𝟙_ C} (hf : f ≠ 0) : Γ.degree (SimpleClass.mk W) = 1 := by
  obtain ⟨n, S, p, s, hS, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  obtain ⟨i, hi⟩ : ∃ i, s i ▷ W ≫ f ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.id_comp f, ← id_whiskerRight, ← htot, sum_whiskerRight, Preadditive.sum_comp]
    simp [hall]
  obtain ⟨U, _, r, hr⟩ := exists_simple_retract_of_comp_ne_zero hi
  have := hS i
  have := epi_of_nonzero_to_simple hr
  obtain ⟨t, ht⟩ := exists_section_of_simple ((s i ▷ W ≫ f) ≫ r.r)
  have h := Γ.degree_tensor (S i) W U t fun e => id_nonzero U (by rw [← ht, e, zero_comp])
  rwa [Γ.degree_eq_of_component r Γ.component_one_unit,
    Γ.degree_eq_of_component ⟨s i, p i, hsp i⟩ hX, one_mul, eq_comm] at h

/-- The trivial component of a grading: the tensor subcategory of the objects all whose simple
constituents have degree `1`.

-/
def trivialComponent : TensorSubcategory C where
  prop := Γ.component 1
  prop_unit := Γ.component_one_unit
  prop_tensor X Y hX hY := by simpa using Γ.component_tensor hX hY
  prop_rightDual X hX W _ f hf := by
    refine Γ.degree_eq_one_of_comp_ne_zero hX (f := f ▷ X ≫ ε_ X Xᘁ) fun e => hf ?_
    have h := (tensorRightHomEquiv W X Xᘁ (𝟙_ C)).symm.injective
      (a₁ := f ≫ (λ_ Xᘁ).inv) (a₂ := 0) ?_
    · simpa using congrArg (· ≫ (λ_ Xᘁ).hom) h
    · simpa [tensorRightHomEquiv, unitors_equal, unitors_inv_equal] using e
  prop_leftDual X hX W _ f hf := by
    refine Γ.degree_eq_one_of_comp_ne_zero' hX (f := X ◁ f ≫ ε_ (ᘁX) X) fun e => hf ?_
    have h := (tensorLeftHomEquiv W (ᘁX) X (𝟙_ C)).symm.injective
      (a₁ := f ≫ (ρ_ (ᘁX)).inv) (a₂ := 0) ?_
    · simpa using congrArg (· ≫ (ρ_ (ᘁX)).hom) h
    · simpa [tensorLeftHomEquiv, unitors_equal] using e
  isClosedUnderSubobjects := inferInstance
  isClosedUnderQuotients := inferInstance
  isClosedUnderFiniteProducts := inferInstance

end Semisimple

end Grading

/-- A semisimple tensor category `C` is a `G`-extension of `D` if it has a faithful grading by
`G` whose trivial component is tensor equivalent to `D`.


-/
def IsGroupExtension (k : Type w) [Semiring k] [Linear k C]
    (G : Type g) [Group G]
    (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] : Prop :=
  ∃ Γ : Grading C G, Γ.IsFaithful ∧
    TensorEquivalent k Γ.trivialComponent.prop.FullSubcategory D

end Canon

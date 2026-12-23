/-
Lemmas on tensor functors, tensor equivalence and braided equivalence.
-/
import Canon.TensorCat.Functor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Tensor functors and tensor equivalences: first properties

* projections of `TensorCat.IsTensorFunctor` and its constructors; a linear monoidal
  equivalence is a tensor functor; identity and composition;
* the inverse of a braided monoidal equivalence is braided (`TensorCat.inverseBraided`);
* `TensorCat.IsTensorEquivalent` and `TensorCat.IsBraidedEquivalent` are reflexive,
  symmetric and transitive, and the second implies the first.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Functor

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

namespace IsTensorFunctor

variable {F : C ⥤ D} [F.Monoidal]

/-- A tensor functor is additive. -/
theorem additive (h : IsTensorFunctor k F) : F.Additive := h.1

/-- A tensor functor is linear over the ground field. -/
theorem linear (h : IsTensorFunctor k F) : F.Linear k := h.2.1

/-- A tensor functor is faithful. -/
theorem faithful (h : IsTensorFunctor k F) : F.Faithful := h.2.2.1

/-- A tensor functor preserves finite limits. -/
theorem preservesFiniteLimits (h : IsTensorFunctor k F) : PreservesFiniteLimits F :=
  h.2.2.2.1

/-- A tensor functor preserves finite colimits. -/
theorem preservesFiniteColimits (h : IsTensorFunctor k F) : PreservesFiniteColimits F :=
  h.2.2.2.2

/-- A tensor functor maps sums of morphisms to sums. -/
theorem map_add (h : IsTensorFunctor k F) {X Y : C} (f g : X ⟶ Y) :
    F.map (f + g) = F.map f + F.map g :=
  haveI := h.additive
  F.map_add

/-- A tensor functor commutes with multiplication of morphisms by scalars. -/
theorem map_smul (h : IsTensorFunctor k F) {X Y : C} (a : k) (f : X ⟶ Y) :
    F.map (a • f) = a • F.map f :=
  haveI := h.linear
  F.map_smul a f

/-- A tensor functor is injective on morphisms. -/
theorem map_injective (h : IsTensorFunctor k F) {X Y : C} :
    Function.Injective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  haveI := h.faithful
  F.map_injective

/-- A monoidal functor with the five properties, given as instances, is a tensor functor. -/
theorem of_instances (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : IsTensorFunctor k F :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A linear monoidal functor that is an equivalence of categories is a tensor functor:
faithfulness and exactness come for free. -/
theorem of_isEquivalence (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.IsEquivalence] : IsTensorFunctor k F :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨fun _ => inferInstance⟩,
    ⟨fun _ => inferInstance⟩⟩

variable (k C) in
/-- The identity functor is a tensor functor. -/
theorem id : IsTensorFunctor k (𝟭 C) :=
  of_isEquivalence (𝟭 C)

end IsTensorFunctor

end Functor

section Comp

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- The composite of two tensor functors is a tensor functor. -/
theorem IsTensorFunctor.comp {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal]
    (hF : IsTensorFunctor k F) (hG : IsTensorFunctor k G) : IsTensorFunctor k (F ⋙ G) := by
  have := hF.additive
  have := hG.additive
  have := hF.linear
  have := hG.linear
  have := hF.faithful
  have := hG.faithful
  have := hF.preservesFiniteLimits
  have := hG.preservesFiniteLimits
  have := hF.preservesFiniteColimits
  have := hG.preservesFiniteColimits
  exact ⟨inferInstance, inferInstance, inferInstance, comp_preservesFiniteLimits F G,
    comp_preservesFiniteColimits F G⟩

end Comp

section Inverse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

open Functor.LaxMonoidal Functor.OplaxMonoidal

set_option backward.isDefEq.respectTransparency false in
/-- The monoidal structure that Mathlib puts on the inverse of a monoidal equivalence makes
the equivalence monoidal. -/
theorem isMonoidal_inverseMonoidal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (e : C ≌ D) [e.functor.Monoidal] :
    letI := e.inverseMonoidal
    e.IsMonoidal :=
  letI := e.inverseMonoidal
  inferInstance

/-- The inverse of an equivalence whose functor is braided monoidal is braided, for the
monoidal structure that Mathlib puts on the inverse. -/
@[instance_reducible]
noncomputable def inverseBraided (e : C ≌ D) [e.functor.Braided] : e.inverse.Braided :=
  letI := e.inverseMonoidal
  haveI := isMonoidal_inverseMonoidal e
  { (inferInstance : e.inverse.Monoidal) with
    braided := fun X Y => by
      apply e.functor.map_injective
      rw [← cancel_mono (e.counitIso.hom.app (Y ⊗ X))]
      simp only [Functor.map_comp, Category.assoc]
      rw [e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor Y X]
      have h1 : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
          e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
        e.counitIso.hom.naturality (β_ X Y).hom
      rw [h1, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc X Y,
        Functor.map_braiding]
      simp }

end Inverse

section Equivalent

variable (k : Type w) [Field k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Tensor equivalence in terms of equivalences of categories: some equivalence has a
monoidal, additive and linear functor. -/
theorem isTensorEquivalent_iff :
    IsTensorEquivalent k C D ↔
      ∃ (e : C ≌ D) (_ : e.functor.Monoidal), e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · rintro ⟨F, hM, hF, hE⟩
    exact ⟨F.asEquivalence, hM, hF.additive, hF.linear⟩
  · rintro ⟨e, hM, hA, hL⟩
    exact ⟨e.functor, hM, IsTensorFunctor.of_isEquivalence e.functor, inferInstance⟩

/-- Braided equivalence in terms of equivalences of categories. -/
theorem isBraidedEquivalent_iff [BraidedCategory C] [BraidedCategory D] :
    IsBraidedEquivalent k C D ↔
      ∃ (e : C ≌ D) (_ : e.functor.Braided), e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · rintro ⟨F, hB, hF, hE⟩
    exact ⟨F.asEquivalence, hB, hF.additive, hF.linear⟩
  · rintro ⟨e, hB, hA, hL⟩
    exact ⟨e.functor, hB, IsTensorFunctor.of_isEquivalence e.functor, inferInstance⟩

/-- Every linear monoidal category is tensor equivalent to itself. -/
theorem IsTensorEquivalent.refl : IsTensorEquivalent k C C :=
  ⟨𝟭 C, inferInstance, IsTensorFunctor.id k C, inferInstance⟩

/-- Every braided linear monoidal category is braided equivalent to itself. -/
theorem IsBraidedEquivalent.refl [BraidedCategory C] : IsBraidedEquivalent k C C :=
  ⟨𝟭 C, inferInstance, IsTensorFunctor.id k C, inferInstance⟩

variable {k C D}

/-- Braided equivalent categories are tensor equivalent. -/
theorem IsBraidedEquivalent.isTensorEquivalent [BraidedCategory C] [BraidedCategory D]
    (h : IsBraidedEquivalent k C D) : IsTensorEquivalent k C D := by
  obtain ⟨F, hB, hF, hE⟩ := h
  exact ⟨F, inferInstance, hF, hE⟩

/-- Tensor equivalence is symmetric. -/
theorem IsTensorEquivalent.symm (h : IsTensorEquivalent k C D) : IsTensorEquivalent k D C := by
  obtain ⟨e, hM, hA, hL⟩ := (isTensorEquivalent_iff k C D).1 h
  let _ := e.inverseMonoidal
  exact ⟨e.inverse, inferInstance, IsTensorFunctor.of_isEquivalence e.inverse, inferInstance⟩

/-- Braided equivalence is symmetric. -/
theorem IsBraidedEquivalent.symm [BraidedCategory C] [BraidedCategory D]
    (h : IsBraidedEquivalent k C D) : IsBraidedEquivalent k D C := by
  obtain ⟨e, hB, hA, hL⟩ := (isBraidedEquivalent_iff k C D).1 h
  let _ := inverseBraided e
  exact ⟨e.inverse, inferInstance, IsTensorFunctor.of_isEquivalence e.inverse, inferInstance⟩

end Equivalent

section Trans

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- Tensor equivalence is transitive. -/
theorem IsTensorEquivalent.trans (h₁ : IsTensorEquivalent k C D)
    (h₂ : IsTensorEquivalent k D E) : IsTensorEquivalent k C E := by
  obtain ⟨F, hM, hF, hE⟩ := h₁
  obtain ⟨G, hM', hG, hE'⟩ := h₂
  exact ⟨F ⋙ G, inferInstance, hF.comp hG, inferInstance⟩

/-- Braided equivalence is transitive. -/
theorem IsBraidedEquivalent.trans [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    (h₁ : IsBraidedEquivalent k C D) (h₂ : IsBraidedEquivalent k D E) :
    IsBraidedEquivalent k C E := by
  obtain ⟨F, hB, hF, hE⟩ := h₁
  obtain ⟨G, hB', hG, hE'⟩ := h₂
  exact ⟨F ⋙ G, inferInstance, hF.comp hG, inferInstance⟩

end Trans

end TensorCat

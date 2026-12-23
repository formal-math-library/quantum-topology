import Canon.Lemmas.MainEquivalence.LinearFunctions.FunctionClasses

/-!
# Classes of functions that split onto others

Let `F` be a braided monoidal functor, and `F X ⟶ 𝟙` and `F Y ⟶ 𝟙` linear families of functions.
The first splits onto the second one if it comes from it by a split epimorphism `X ⟶ Y`.  This
depends on the classes of the families alone, and products and images keep it.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Johnson and Yau, 2-Dimensional Categories, arXiv:2002.06055, Definitions 1.2.1, 1.2.14,
1.2.34; Heunen, Vicary, Categorical Quantum Mechanics, Definition 1.28.

## Main definitions and results

* `MainEquivalence.FunctionClass.SplitsOnto`, with `MainEquivalence.splitsOnto_functionClass_iff`
* `MainEquivalence.FunctionClass.SplitsOnto.prod`, `MainEquivalence.FunctionClass.SplitsOnto.map`
-/

noncomputable section

universe v v' u u'

open CategoryTheory MonoidalCategory

namespace MainEquivalence

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- A class of functions **splits onto** another one if a family of the first class comes from one
of the second class by a split epimorphism. -/
def FunctionClass.SplitsOnto {F : C ⥤ D} (a b : FunctionClass F) : Prop :=
  ∃ (X Y : C) (x : X ⟶ Y) (w : F.obj Y ⟶ 𝟙_ D), IsSplitEpi x ∧
    functionClass F (F.map x ≫ w) = a ∧ functionClass F w = b

/-- The same for given families. -/
theorem splitsOnto_functionClass_iff {F : C ⥤ D} {X Y : C} {a : F.obj X ⟶ 𝟙_ D}
    {b : F.obj Y ⟶ 𝟙_ D} : (functionClass F a).SplitsOnto (functionClass F b) ↔
      ∃ x : X ⟶ Y, IsSplitEpi x ∧ F.map x ≫ b = a := by
  refine ⟨fun ⟨X', Y', x, w, _, ha, hb⟩ => ?_, fun ⟨x, hx, h⟩ => ⟨X, Y, x, b, hx, h ▸ rfl, rfl⟩⟩
  obtain ⟨i, hi⟩ := functionClass_eq_iff.1 ha
  obtain ⟨j, hj⟩ := functionClass_eq_iff.1 hb
  refine ⟨i.inv ≫ x ≫ j.hom, inferInstance, ?_⟩
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hj, ← hi, ← F.map_comp_assoc,
    i.inv_hom_id, F.map_id, Category.id_comp]

section Products

variable [MonoidalCategory C] [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided]

/-- Products keep this. -/
theorem FunctionClass.SplitsOnto.mul {a b a' b' : FunctionClass F} (h : a.SplitsOnto b)
    (h' : a'.SplitsOnto b') : (a * a').SplitsOnto (b * b') := by
  obtain ⟨X, Y, x, w, ⟨⟨s⟩⟩, rfl, rfl⟩ := h
  obtain ⟨X', Y', x', w', ⟨⟨s'⟩⟩, rfl, rfl⟩ := h'
  refine ⟨X ⊗ X', Y ⊗ Y', x ⊗ₘ x', functionMul F w w', ⟨⟨s.section_ ⊗ₘ s'.section_, ?_⟩⟩,
    ?_, rfl⟩
  · simp [tensorHom_comp_tensorHom]
  · rw [map_tensorHom_comp_functionMul, functionClass_mul]

/-- **Finite products** keep this. -/
theorem FunctionClass.SplitsOnto.prod {ι : Type*} {s : Finset ι} {a b : ι → FunctionClass F}
    (h : ∀ i ∈ s, (a i).SplitsOnto (b i)) : (∏ i ∈ s, a i).SplitsOnto (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, 𝟙 (𝟙_ C), Functor.OplaxMonoidal.η F, inferInstance, by simp; rfl, rfl⟩
  | insert i s hi hs =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (s.mem_insert_self i)).mul (hs fun j hj => h j (Finset.mem_insert_of_mem hj))

end Products

section Squares

variable [MonoidalCategory C] {C₀ : Type u} [Category.{v} C₀] {D₀ : Type u'} [Category.{v'} D₀]
  [MonoidalCategory C₀] [MonoidalCategory D₀] [BraidedCategory C] [BraidedCategory D]
  [BraidedCategory C₀] [BraidedCategory D₀] {F : C ⥤ D} {F₀ : C₀ ⥤ D₀} {S : C ⥤ C₀} {S' : D ⥤ D₀}
  [S.Monoidal] [S'.Monoidal] [F.Braided] [F₀.Braided] {e : F ⋙ S' ≅ S ⋙ F₀}
  [NatTrans.IsMonoidal e.hom]

/-- **Images in squares** keep this. -/
theorem FunctionClass.SplitsOnto.map {a b : FunctionClass F} (h : a.SplitsOnto b) :
    (FunctionClass.map e a).SplitsOnto (FunctionClass.map e b) := by
  obtain ⟨X, Y, x, w, _, rfl, rfl⟩ := h
  exact ⟨_, _, S.map x, squareFunction e w, inferInstance,
    congrArg _ (squareFunction_comp e x w).symm, rfl⟩

end Squares

end MainEquivalence

end

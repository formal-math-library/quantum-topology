/-
Expressions in elementary graphs with a strand coloured by a zero object.
-/
import Canon.Lemmas.RibbonDiagram.Colours
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Diagrams with a strand coloured by a zero object

The colours of the drawing of an expression in elementary graphs are exactly the colours of its
strands, and the Reshetikhin–Turaev functor of a preadditive category sends an expression with a
strand coloured by a zero object to zero.

## Main results

* `RibbonDiagramB.colours_figure_subset_strandColours`: the drawing has no other colours.
* `RibbonDiagramB.isZero_obj_of_mem_endColours`: a row with a zero colour has a zero object.
* `RibbonDiagramB.eval_eq_zero_of_mem_strandColours`: an expression with a zero colour evaluates
  to zero.
-/

universe v u

open CategoryTheory MonoidalCategory Limits Set

noncomputable section

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C]

omit [Category.{v} C] in
/-- The colour of a point of the boundary of a row is a colour of the row. -/
theorem mem_endColours_of_mem_boundary_pts {X : FreeMonoidalCategory (C × Bool)}
    {p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hp : p ∈ (boundary X).pts) :
    p.2.2.1 ∈ endColours X := by
  induction X generalizing p with
  | of a =>
    rw [show p = _ from hp]
    exact ⟨a, by simp [ends], rfl⟩
  | unit => exact hp.elim
  | tensor X Y ihX ihY =>
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [endColours_tensor]
      exact Or.inl (ihX (p := q) hq)
    · rw [endColours_tensor]
      exact Or.inr (ihY (p := q) hq)

/-- Vertical ribbons over the points of a row have only colours of the row. -/
theorem colours_cylinder_subset (X : FreeMonoidalCategory (C × Bool)) :
    (boundary X).cylinder.colours ⊆ endColours X := by
  rintro V ⟨_, ⟨a, ha, t, -, x, -, y, -, w, rfl⟩, rfl⟩
  exact mem_endColours_of_mem_boundary_pts ha

/-- Tubes over the points of a row have only colours of the row. -/
theorem colours_tubeFigure_subset (X : FreeMonoidalCategory (C × Bool)) (P : ℝ → Block) :
    ((boundary X).tubeFigure P).colours ⊆ endColours X := by
  rw [Boundary.tubeFigure, Figure.colours_map]
  exact colours_cylinder_subset X

/-- The colours of a union of a family of figures. -/
theorem colours_iSup_subset {ι : Sort*} {f : ι → Figure C} {s : Set C}
    (h : ∀ i, (f i).colours ⊆ s) : (⨆ i, f i).colours ⊆ s := by
  rintro V ⟨z, hz, rfl⟩
  rw [Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hz
  obtain ⟨i, hi⟩ := hz
  exact h i ⟨z, hi, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing of an expression has only the colours of its strands. -/
theorem colours_figure_subset_strandColours {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) : f.figure.colours ⊆ strandColours f := by
  induction f with
  | id X => exact colours_cylinder_subset X
  | comp f g ihf ihg =>
    simp only [strandColours, figure, Figure.colours_sup, Figure.colours_map]
    exact union_subset_union ihf ihg
  | tensor f g ihf ihg =>
    simp only [strandColours, figure, Figure.colours_sup, Figure.colours_map]
    exact union_subset_union ihf ihg
  | @struct X Y s =>
    refine colours_iSup_subset fun z => colours_iSup_subset fun hz => ?_
    refine (colours_tubeFigure_subset (FreeMonoidalCategory.of z.2) _).trans ?_
    rw [endColours_of]
    rintro V rfl
    exact ⟨z.2, (List.of_mem_zip hz).2, rfl⟩
  | crossing X Y =>
    simp only [strandColours, figure, Boundary.braidFigure, Figure.colours_sup]
    exact union_subset_union (colours_tubeFigure_subset X _) (colours_tubeFigure_subset Y _)
  | crossingInv X Y =>
    simp only [strandColours, figure, Figure.colours_sup]
    rw [union_comm (endColours X)]
    exact union_subset_union (colours_tubeFigure_subset Y _) (colours_tubeFigure_subset X _)
  | twist X => exact colours_tubeFigure_subset X _
  | twistInv X => exact colours_tubeFigure_subset X _
  | cup V =>
    refine colours_iSup_subset fun a => colours_iSup_subset fun ha => ?_
    rintro W ⟨_, ⟨s, -, x, -, b, -, e, rfl⟩, rfl⟩
    rw [show a = _ from ha]
    rfl
  | cap V =>
    refine colours_iSup_subset fun a => colours_iSup_subset fun ha => ?_
    rintro W ⟨_, ⟨s, -, x, -, b, -, e, rfl⟩, rfl⟩
    rw [show a = _ from ha]
    rfl
  | coupon X Y f =>
    simp only [figure, Figure.colours_sup]
    refine union_subset (union_subset ?_ ?_) ?_
    · refine colours_iSup_subset fun z => colours_iSup_subset fun hz => ?_
      rintro V ⟨_, ⟨s, -, x, -, b, -, c, rfl⟩, rfl⟩
      exact Or.inl ⟨z.2, (List.of_mem_zip hz).2, rfl⟩
    · refine colours_iSup_subset fun z => colours_iSup_subset fun hz => ?_
      rintro V ⟨_, ⟨s, -, x, -, b, -, c, rfl⟩, rfl⟩
      exact Or.inr ⟨z.2, (List.of_mem_zip hz).2, rfl⟩
    · rintro V ⟨z, hz, rfl⟩
      exact hz.elim

variable [Preadditive C] [MonoidalPreadditive C]

omit [RightRigidCategory C] in
/-- The tensor product with a zero object on the left is zero. -/
theorem isZero_tensor_left {A : C} (hA : IsZero A) (B : C) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hA.eq_of_src (𝟙 A) 0,
    MonoidalPreadditive.zero_whiskerRight]

omit [RightRigidCategory C] in
/-- The tensor product with a zero object on the right is zero. -/
theorem isZero_tensor_right {A : C} (hA : IsZero A) (B : C) : IsZero (B ⊗ A) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, hA.eq_of_src (𝟙 A) 0,
    MonoidalPreadditive.whiskerLeft_zero]

/-- The dual of a zero object is zero. -/
theorem isZero_rightDual {A : C} (hA : IsZero A) : IsZero Aᘁ := by
  have h := ExactPairing.coevaluation_evaluation A Aᘁ
  rw [(isZero_tensor_right hA Aᘁ).eq_of_src (ε_ A Aᘁ) 0,
    MonoidalPreadditive.zero_whiskerRight] at h
  simp only [comp_zero] at h
  rw [IsZero.iff_id_eq_zero]
  have h2 := congrArg (fun φ => (ρ_ Aᘁ).inv ≫ φ ≫ (λ_ Aᘁ).hom) h
  simp only [comp_zero, zero_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
  simpa using h2.symm

/-- A row with a zero colour has a zero object. -/
theorem isZero_obj_of_mem_endColours {X : FreeMonoidalCategory (C × Bool)} {V : C}
    (hV : IsZero V) (h : V ∈ endColours X) : IsZero (obj X) := by
  induction X with
  | of a =>
    rw [endColours_of, mem_singleton_iff] at h
    obtain ⟨A, b⟩ := a
    subst h
    cases b
    · exact isZero_rightDual hV
    · exact hV
  | unit =>
    obtain ⟨a, ha, -⟩ := h
    exact absurd ha List.not_mem_nil
  | tensor X Y ihX ihY =>
    rw [endColours_tensor] at h
    rcases h with h | h
    · exact isZero_tensor_left (ihX h) _
    · exact isZero_tensor_right (ihY h) _

variable [BraidedCategory C]

/-- An expression with a strand coloured by a zero object evaluates to zero. -/
theorem eval_eq_zero_of_mem_strandColours (θ : 𝟭 C ≅ 𝟭 C) {V : C} (hV : IsZero V)
    {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (h : V ∈ strandColours f) : eval θ f = 0 := by
  induction f with
  | id X => exact (isZero_obj_of_mem_endColours hV h).eq_of_src _ _
  | comp f g ihf ihg =>
    show eval θ f ≫ eval θ g = 0
    rcases h with h | h
    · rw [ihf h, zero_comp]
    · rw [ihg h, comp_zero]
  | tensor f g ihf ihg =>
    show eval θ f ⊗ₘ eval θ g = 0
    rcases h with h | h
    · rw [ihf h, MonoidalPreadditive.zero_tensor]
    · rw [ihg h, MonoidalPreadditive.tensor_zero]
  | struct s => exact (isZero_obj_of_mem_endColours hV h).eq_of_src _ _
  | crossing X Y =>
    exact (isZero_obj_of_mem_endColours hV (X := X.tensor Y)
      (endColours_tensor X Y ▸ h)).eq_of_src _ _
  | crossingInv X Y =>
    exact (isZero_obj_of_mem_endColours hV (X := X.tensor Y)
      (endColours_tensor X Y ▸ h)).eq_of_tgt _ _
  | twist X => exact (isZero_obj_of_mem_endColours hV h).eq_of_src _ _
  | twistInv X => exact (isZero_obj_of_mem_endColours hV h).eq_of_src _ _
  | cup W =>
    obtain rfl : V = W := h
    exact (isZero_tensor_left hV _).eq_of_tgt _ _
  | cap W =>
    obtain rfl : V = W := h
    exact (isZero_tensor_right hV _).eq_of_src _ _
  | coupon X Y f =>
    rcases h with h | h
    · exact (isZero_obj_of_mem_endColours hV h).eq_of_src _ _
    · exact (isZero_obj_of_mem_endColours hV h).eq_of_tgt _ _

end RibbonDiagramB

/-
The Reshetikhin–Turaev functor on graded lines over the field with two elements.
-/
import Canon.Lemmas.CategoryTheory.LnCategory
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Monoidal.Linear
import Canon.TensorCat.Ribbon

/-!
# The Reshetikhin–Turaev functor on graded lines over the field with two elements

The lines graded by a commutative group, over a field, form a linear ribbon category: the
braiding and the twist have the scalar `1`. Over the field with two elements every non-zero
morphism of this category has the scalar `1`, so the value of the Reshetikhin–Turaev functor on
an expression in elementary graphs is `1` when no coupon of the drawing of the expression is
coloured by a zero morphism, and `0` otherwise.

## Main results

* `RibbonGraphB.Figure.couponColours`: the morphisms that colour the coupons of a figure.
* `RibbonGraphB.colourWeight`: `1` for a set of non-zero morphisms, `0` otherwise.
* `RibbonDiagramB.v_eval`: the value of the functor on lines over the field with two elements.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace CategoryTheory.SphericalStructureSanity

variable {k : Type} [Field k] {G : Type} [CommGroup G]

/-- The sum of two morphisms of graded lines has the sum of their scalars. -/
@[simp] theorem v_add {X Y : Ln k G} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl

/-- The braiding of graded lines over a commutative group, with the scalar `1`. -/
instance lnBraidedCategory : BraidedCategory (Ln k G) where
  braiding X Y := isoOfEq (mul_comm X.as Y.as) 1
  braiding_naturality_left _ _ := hom_ext (by simp [mul_comm])
  braiding_naturality_right _ _ _ _ := hom_ext (by simp [mul_comm])
  hexagon_forward X Y Z := hom_ext (by simp)
  hexagon_reverse X Y Z := hom_ext (by simp)

/-- The braiding of graded lines has the scalar `1`. -/
@[simp] theorem v_braiding_hom (X Y : Ln k G) : v (β_ X Y).hom = 1 := rfl

/-- The tensor product of morphisms of graded lines is additive in each variable. -/
instance lnMonoidalPreadditive : MonoidalPreadditive (Ln k G) where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

/-- The tensor product of morphisms of graded lines is linear in each variable. -/
instance lnMonoidalLinear : MonoidalLinear k (Ln k G) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := hom_ext (by simp)

/-- An isomorphism of graded lines has a non-zero scalar. -/
theorem v_ne_zero_of_isIso {X Y : Ln k G} (f : X ⟶ Y) [IsIso f] : v f ≠ 0 := by
  intro h
  have e : v (f ≫ inv f) = 1 := by rw [IsIso.hom_inv_id, v_id]
  rw [v_comp, h, zero_mul] at e
  exact zero_ne_one e

/-- A morphism of graded lines is zero exactly when its scalar is zero. -/
theorem eq_zero_iff_v {X Y : Ln k G} (f : X ⟶ Y) : f = 0 ↔ v f = 0 :=
  ⟨fun h => by rw [h, v_zero], fun h => hom_ext (by rw [h, v_zero])⟩

/-- The scalar of a linear combination of morphisms of graded lines. -/
theorem v_sum {X Y : Ln k G} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    v (∑ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, v_add, ih]

/-- The identity is a ribbon structure on the graded lines. -/
theorem isRibbon_refl : TensorCat.IsRibbon (Iso.refl (𝟭 (Ln k G))) :=
  ⟨fun X Y => hom_ext (by simp), fun X => hom_ext (by simp)⟩

end CategoryTheory.SphericalStructureSanity

namespace RibbonGraphB

universe v u

variable {C : Type u} [Category.{v} C]

/-- The morphisms that colour the coupons of a figure in space. -/
def Figure.couponColours (T : Figure C) : Set (Arrow C) :=
  Prod.snd '' T.2

/-- The weight of a set of morphisms of a preadditive category, in the field with two elements:
`1` when none of the morphisms is zero, and `0` otherwise. -/
def colourWeight [Preadditive C] (S : Set (Arrow C)) : ZMod 2 :=
  open Classical in if ∀ φ ∈ S, φ.hom ≠ 0 then 1 else 0

/-- The weight of the empty set of morphisms is `1`. -/
theorem colourWeight_empty [Preadditive C] : colourWeight (∅ : Set (Arrow C)) = 1 := by
  simp [colourWeight]

/-- The weight of a union of two sets of morphisms is the product of their weights. -/
theorem colourWeight_union [Preadditive C] (S S' : Set (Arrow C)) :
    colourWeight (S ∪ S') = colourWeight S * colourWeight S' := by
  classical
  unfold colourWeight
  by_cases h : ∀ φ ∈ S, φ.hom ≠ 0 <;> by_cases h' : ∀ φ ∈ S', φ.hom ≠ 0
  · rw [if_pos h, if_pos h', if_pos (fun φ hφ => hφ.elim (h φ) (h' φ)), mul_one]
  · rw [if_pos h, if_neg h', if_neg (fun H => h' fun φ hφ => H φ (Or.inr hφ)), mul_zero]
  · rw [if_neg h, if_neg (fun H => h fun φ hφ => H φ (Or.inl hφ)), zero_mul]
  · rw [if_neg h, if_neg (fun H => h fun φ hφ => H φ (Or.inl hφ)), zero_mul]

/-- The weight of a single morphism is `1` if the morphism is not zero, and `0` otherwise. -/
theorem colourWeight_singleton [Preadditive C] (φ : Arrow C) :
    colourWeight ({φ} : Set (Arrow C)) = open Classical in if φ.hom ≠ 0 then 1 else 0 := by
  classical
  unfold colourWeight
  by_cases h : φ.hom = 0
  · rw [if_neg (fun H => H φ rfl h), if_neg (not_not.2 h)]
  · rw [if_pos (fun ψ hψ => by rw [mem_singleton_iff.1 hψ]; exact h), if_pos h]

/-- Moving a figure by a map of space does not change the morphisms that colour its coupons. -/
theorem Figure.couponColours_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (T.map h).couponColours = T.couponColours := by
  ext φ
  simp only [Figure.couponColours, Figure.map, mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

/-- The morphisms that colour the coupons of a union of two figures are those of the two figures. -/
theorem Figure.couponColours_sup (T T' : Figure C) : (T ⊔ T').couponColours = T.couponColours ∪ T'.couponColours := by
  simp only [Figure.couponColours, Prod.snd_sup, sup_eq_union, image_union]

/-- A figure without coupons has no morphisms that colour coupons. -/
theorem Figure.couponColours_eq_empty {T : Figure C} (h : T.2 = ∅) : T.couponColours = ∅ := by
  simp [Figure.couponColours, h]

end RibbonGraphB

namespace RibbonGraphB

universe v u

variable {C : Type u} [Category.{v} C]

/-- The morphisms that colour the coupons of a union of a family of figures are those of its
members. -/
theorem Figure.couponColours_iSup {ι : Sort*} (F : ι → Figure C) :
    (⨆ i, F i).couponColours = ⋃ i, (F i).couponColours := by
  simp only [Figure.couponColours, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

/-- No morphism colours a coupon of the cylinder over a boundary. -/
theorem Figure.couponColours_cylinder (A : Boundary C) : A.cylinder.couponColours = ∅ :=
  Figure.couponColours_eq_empty rfl

/-- No morphism colours a coupon of the figure `A.tubeFigure P`. -/
theorem Figure.couponColours_tubeFigure (A : Boundary C) (P : ℝ → Block) :
    (A.tubeFigure P).couponColours = ∅ := by
  rw [Boundary.tubeFigure, Figure.couponColours_map, Figure.couponColours_cylinder]

/-- No morphism colours a coupon of the figure `A.arcsFigure top c`. -/
theorem Figure.couponColours_arcsFigure (top : Bool) (c : ℝ) (A : Boundary C) :
    (A.arcsFigure top c).couponColours = ∅ := by
  rw [Boundary.arcsFigure, Figure.couponColours_iSup]
  simp only [Figure.couponColours_iSup, iUnion_eq_empty]
  intro a _
  exact Figure.couponColours_eq_empty rfl

end RibbonGraphB

namespace RibbonDiagramB

open CategoryTheory.SphericalStructureSanity RibbonGraphB

variable {G : Type} [CommGroup G]

/-- In the field with two elements a non-zero element is `1`. -/
theorem zmod_two_eq_one : ∀ {x : ZMod 2}, x ≠ 0 → x = 1 := by decide

/-- Over the field with two elements an isomorphism of graded lines has the scalar `1`. -/
theorem v_eq_one_of_isIso {X Y : Ln (ZMod 2) G} (f : X ⟶ Y) [IsIso f] : v f = 1 :=
  zmod_two_eq_one (v_ne_zero_of_isIso f)

/-- Over the field with two elements, the value of the Reshetikhin–Turaev functor on an
expression in elementary graphs coloured by graded lines has the scalar `1` when no coupon of
the drawing of the expression is coloured by a zero morphism, and the scalar `0` otherwise. -/
theorem v_eval (θ : 𝟭 (Ln (ZMod 2) G) ≅ 𝟭 (Ln (ZMod 2) G))
    {X Y : FreeMonoidalCategory (Ln (ZMod 2) G × Bool)}
    (D : RibbonDiagramB (Ln (ZMod 2) G) X Y) :
    v (eval θ D) = colourWeight (figure D).couponColours := by
  induction D with
  | id X =>
    rw [figure, Figure.couponColours_cylinder, colourWeight_empty]
    rfl
  | comp f g ihf ihg =>
    rw [figure, Figure.couponColours_sup, Figure.couponColours_map, Figure.couponColours_map, colourWeight_union,
      ← ihf, ← ihg]
    rfl
  | tensor f g ihf ihg =>
    rw [figure, Figure.couponColours_sup, Figure.couponColours_map, Figure.couponColours_map, colourWeight_union,
      ← ihf, ← ihg]
    rfl
  | struct s =>
    have e : (figure (RibbonDiagramB.struct (C := Ln (ZMod 2) G) s)).couponColours = ∅ := by
      rw [figure]
      simp only [Figure.couponColours_iSup, Figure.couponColours_tubeFigure, iUnion_empty]
    rw [e, colourWeight_empty]
    have : IsIso s := IsIso.of_groupoid s
    exact v_eq_one_of_isIso ((FreeMonoidalCategory.project signedObj).map s)
  | crossing X Y =>
    have e : (figure (RibbonDiagramB.crossing (C := Ln (ZMod 2) G) X Y)).couponColours = ∅ := by
      rw [figure, Boundary.braidFigure, Figure.couponColours_sup, Figure.couponColours_tubeFigure,
        Figure.couponColours_tubeFigure, union_empty]
    rw [e, colourWeight_empty]
    exact v_eq_one_of_isIso (β_ (obj X) (obj Y)).hom
  | crossingInv X Y =>
    have e : (figure (RibbonDiagramB.crossingInv (C := Ln (ZMod 2) G) X Y)).couponColours = ∅ := by
      rw [figure, Figure.couponColours_sup, Figure.couponColours_tubeFigure,
        Figure.couponColours_tubeFigure, union_empty]
    rw [e, colourWeight_empty]
    exact v_eq_one_of_isIso (β_ (obj X) (obj Y)).inv
  | twist X =>
    rw [figure, Figure.couponColours_tubeFigure, colourWeight_empty]
    exact v_eq_one_of_isIso (θ.hom.app (obj X))
  | twistInv X =>
    rw [figure, Figure.couponColours_tubeFigure, colourWeight_empty]
    exact v_eq_one_of_isIso (θ.inv.app (obj X))
  | cup V =>
    rw [figure, Figure.couponColours_arcsFigure, colourWeight_empty]
    exact v_coev V
  | cap V =>
    rw [figure, Figure.couponColours_arcsFigure, colourWeight_empty]
    exact v_ev V
  | coupon X Y f =>
    have e : (figure (RibbonDiagramB.coupon X Y f)).couponColours =
        {Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)} := by
      rw [figure, Figure.couponColours_sup, Figure.couponColours_sup]
      simp only [Figure.couponColours_iSup, Figure.couponColours_eq_empty (legFigure_snd _ _ _),
        iUnion_empty, empty_union]
      simp [Figure.couponColours]
    rw [e, colourWeight_singleton]
    have hv : v ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) = v f := by
      rw [v_comp, v_comp, v_eq_one_of_isIso (rowIso X).hom, v_eq_one_of_isIso (rowIso Y).inv,
        one_mul, mul_one]
    change v f = open Classical in
      if (rowIso X).hom ≫ f ≫ (rowIso Y).inv ≠ 0 then (1 : ZMod 2) else 0
    by_cases h : f = 0
    · have h0 : (rowIso X).hom ≫ f ≫ (rowIso Y).inv = 0 := by
        rw [h, Limits.zero_comp, Limits.comp_zero]
      rw [if_neg (not_not.2 h0), h, v_zero]
    · have h1 : v f ≠ 0 := fun H => h ((eq_zero_iff_v f).2 H)
      have h0 : (rowIso X).hom ≫ f ≫ (rowIso Y).inv ≠ 0 := fun H =>
        h1 (hv ▸ (eq_zero_iff_v _).1 H)
      rw [if_pos h0, zmod_two_eq_one h1]

end RibbonDiagramB

import Canon.Lemmas.TensorCat.GradingEpi
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The part of degree one of an object of a graded category

Let `γ` be a grading of a monoidal preadditive category `C` in which idempotents split. The
projection `γ.proj 1 X` of an object onto its part of degree `1` has an image, and this gives a
functor from `C` to the component of degree `1`, which is lax monoidal: the part of degree `1`
of `X ⊗ Y` contains the tensor product of the parts of degree `1`.

* `TensorCat.Grading.onePart`, `onePartι`, `onePartπ`: the part of degree `1` of an object, with
  its inclusion and its projection;
* `TensorCat.Grading.onePartFunctor`: the functor to the component of degree `1`;
* `TensorCat.Grading.onePartLaxMonoidal`: its lax monoidal structure.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Grading

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C) [IsIdempotentComplete C]

/-- The projection onto the part of degree `1` splits. -/
theorem exists_onePart (X : C) :
    ∃ (Y : C) (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = γ.proj 1 X :=
  IsIdempotentComplete.idempotents_split X (γ.proj 1 X)
    (by rw [γ.proj_comp_proj, if_pos rfl])

/-- The part of degree `1` of an object: a chosen image of the projection `γ.proj 1 X`. -/
noncomputable def onePart (X : C) : C := (γ.exists_onePart X).choose

/-- The inclusion of the part of degree `1`. -/
noncomputable def onePartι (X : C) : γ.onePart X ⟶ X :=
  (γ.exists_onePart X).choose_spec.choose

/-- The projection onto the part of degree `1`. -/
noncomputable def onePartπ (X : C) : X ⟶ γ.onePart X :=
  (γ.exists_onePart X).choose_spec.choose_spec.choose

/-- The inclusion of the part of degree `1` followed by the projection onto it is the
identity. -/
@[reassoc (attr := simp)]
theorem onePartι_π (X : C) : γ.onePartι X ≫ γ.onePartπ X = 𝟙 (γ.onePart X) :=
  (γ.exists_onePart X).choose_spec.choose_spec.choose_spec.1

/-- The projection onto the part of degree `1` followed by its inclusion is the idempotent
`γ.proj 1 X`. -/
@[reassoc]
theorem onePartπ_ι (X : C) : γ.onePartπ X ≫ γ.onePartι X = γ.proj 1 X :=
  (γ.exists_onePart X).choose_spec.choose_spec.choose_spec.2

/-- The part of degree `1` is homogeneous of degree `1`. -/
theorem onePart_mem (X : C) : γ.component 1 (γ.onePart X) :=
  γ.of_splitting_proj _ _ (γ.onePartι_π X) (γ.onePartπ_ι X)

/-- A morphism from an object of degree `1` factors through the part of degree `1`. -/
@[reassoc]
theorem comp_onePartπ_ι {Z X : C} (hZ : γ.component 1 Z) (f : Z ⟶ X) :
    f ≫ γ.onePartπ X ≫ γ.onePartι X = f := by
  rw [γ.onePartπ_ι, γ.comp_proj_of_mem hZ, if_pos rfl]

/-- The inclusion of the part of degree `1` is fixed by the idempotent `γ.proj 1 X`. -/
@[reassoc (attr := simp)]
theorem onePartι_proj (X : C) : γ.onePartι X ≫ γ.proj 1 X = γ.onePartι X := by
  rw [← γ.onePartπ_ι, γ.onePartι_π_assoc]

/-- The projection onto the part of degree `1` is fixed by the idempotent `γ.proj 1 X`. -/
@[simp]
theorem proj_onePartπ (X : C) : γ.proj 1 X ≫ γ.onePartπ X = γ.onePartπ X := by
  rw [← γ.onePartπ_ι, Category.assoc, γ.onePartι_π, Category.comp_id]

omit [IsIdempotentComplete C] in
/-- Naturality of the projections onto the parts of degree `a` (`Grading.proj_naturality`),
stated again to have its reassociated form. -/
@[reassoc]
theorem proj_comp (a : G) {X Y : C} (f : X ⟶ Y) : γ.proj a X ≫ f = f ≫ γ.proj a Y :=
  γ.proj_naturality a f

/-- The part of degree `1`, as a functor to the component of degree `1`. -/
noncomputable def onePartFunctor : C ⥤ (γ.component 1).FullSubcategory where
  obj X := ⟨γ.onePart X, γ.onePart_mem X⟩
  map {X Y} f := ObjectProperty.homMk (γ.onePartι X ≫ f ≫ γ.onePartπ Y)
  map_id X := by
    apply ObjectProperty.hom_ext
    simp
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    change γ.onePartι X ≫ (f ≫ g) ≫ γ.onePartπ Z =
      (γ.onePartι X ≫ f ≫ γ.onePartπ Y) ≫ γ.onePartι Y ≫ g ≫ γ.onePartπ Z
    simp only [Category.assoc]
    rw [γ.onePartπ_ι_assoc, γ.proj_comp_assoc, γ.proj_onePartπ]

/-- The tensor product of two parts of degree `1` has degree `1`. -/
theorem onePart_tensor_mem (X Y : C) : γ.component 1 (γ.onePart X ⊗ γ.onePart Y) := by
  have h := γ.tensor_mem (γ.onePart_mem X) (γ.onePart_mem Y)
  rwa [one_mul] at h

/-- The part of degree `1` is a lax monoidal functor. -/
@[instance_reducible]
noncomputable def onePartLaxMonoidal : γ.onePartFunctor.LaxMonoidal where
  ε := ObjectProperty.homMk (γ.onePartπ (𝟙_ C))
  μ X Y := ObjectProperty.homMk ((γ.onePartι X ⊗ₘ γ.onePartι Y) ≫ γ.onePartπ (X ⊗ Y))
  μ_natural_left {X Y} f X' := by
    apply ObjectProperty.hom_ext
    change (γ.onePartι X ≫ f ≫ γ.onePartπ Y) ▷ γ.onePart X' ≫
        (γ.onePartι Y ⊗ₘ γ.onePartι X') ≫ γ.onePartπ (Y ⊗ X') =
      ((γ.onePartι X ⊗ₘ γ.onePartι X') ≫ γ.onePartπ (X ⊗ X')) ≫
        γ.onePartι (X ⊗ X') ≫ f ▷ X' ≫ γ.onePartπ (Y ⊗ X')
    have e0 : γ.onePartι X ≫ f ≫ γ.onePartπ Y ≫ γ.onePartι Y = γ.onePartι X ≫ f := by
      simpa using γ.comp_onePartπ_ι (γ.onePart_mem X) (γ.onePartι X ≫ f)
    have e1 : (γ.onePartι X ≫ f ≫ γ.onePartπ Y) ▷ γ.onePart X' ≫
        (γ.onePartι Y ⊗ₘ γ.onePartι X') = (γ.onePartι X ≫ f) ⊗ₘ γ.onePartι X' := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
        Category.assoc, e0]
    simp only [Category.assoc]
    rw [reassoc_of% e1, γ.comp_onePartπ_ι_assoc (γ.onePart_tensor_mem X X'), ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  μ_natural_right {X Y} X' f := by
    apply ObjectProperty.hom_ext
    change γ.onePart X' ◁ (γ.onePartι X ≫ f ≫ γ.onePartπ Y) ≫
        (γ.onePartι X' ⊗ₘ γ.onePartι Y) ≫ γ.onePartπ (X' ⊗ Y) =
      ((γ.onePartι X' ⊗ₘ γ.onePartι X) ≫ γ.onePartπ (X' ⊗ X)) ≫
        γ.onePartι (X' ⊗ X) ≫ X' ◁ f ≫ γ.onePartπ (X' ⊗ Y)
    have e0 : γ.onePartι X ≫ f ≫ γ.onePartπ Y ≫ γ.onePartι Y = γ.onePartι X ≫ f := by
      simpa using γ.comp_onePartπ_ι (γ.onePart_mem X) (γ.onePartι X ≫ f)
    have e1 : γ.onePart X' ◁ (γ.onePartι X ≫ f ≫ γ.onePartπ Y) ≫
        (γ.onePartι X' ⊗ₘ γ.onePartι Y) = γ.onePartι X' ⊗ₘ (γ.onePartι X ≫ f) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
        Category.assoc, e0]
    simp only [Category.assoc]
    rw [reassoc_of% e1, γ.comp_onePartπ_ι_assoc (γ.onePart_tensor_mem X' X), ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  associativity X Y Z := by
    apply ObjectProperty.hom_ext
    change ((γ.onePartι X ⊗ₘ γ.onePartι Y) ≫ γ.onePartπ (X ⊗ Y)) ▷ γ.onePart Z ≫
        ((γ.onePartι (X ⊗ Y) ⊗ₘ γ.onePartι Z) ≫ γ.onePartπ ((X ⊗ Y) ⊗ Z)) ≫
          γ.onePartι ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom ≫ γ.onePartπ (X ⊗ (Y ⊗ Z)) =
      (α_ (γ.onePart X) (γ.onePart Y) (γ.onePart Z)).hom ≫
        γ.onePart X ◁ ((γ.onePartι Y ⊗ₘ γ.onePartι Z) ≫ γ.onePartπ (Y ⊗ Z)) ≫
          (γ.onePartι X ⊗ₘ γ.onePartι (Y ⊗ Z)) ≫ γ.onePartπ (X ⊗ (Y ⊗ Z))
    have hXY := γ.onePart_tensor_mem X Y
    have hYZ := γ.onePart_tensor_mem Y Z
    have h3 : γ.component 1 ((γ.onePart X ⊗ γ.onePart Y) ⊗ γ.onePart Z) := by
      have h := γ.tensor_mem hXY (γ.onePart_mem Z)
      rwa [one_mul] at h
    have e1 : ((γ.onePartι X ⊗ₘ γ.onePartι Y) ≫ γ.onePartπ (X ⊗ Y)) ▷ γ.onePart Z ≫
        (γ.onePartι (X ⊗ Y) ⊗ₘ γ.onePartι Z) =
        (γ.onePartι X ⊗ₘ γ.onePartι Y) ⊗ₘ γ.onePartι Z := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
        γ.comp_onePartπ_ι hXY]
    have e2 : γ.onePart X ◁ ((γ.onePartι Y ⊗ₘ γ.onePartι Z) ≫ γ.onePartπ (Y ⊗ Z)) ≫
        (γ.onePartι X ⊗ₘ γ.onePartι (Y ⊗ Z)) =
        γ.onePartι X ⊗ₘ (γ.onePartι Y ⊗ₘ γ.onePartι Z) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
        γ.comp_onePartπ_ι hYZ]
    simp only [Category.assoc]
    rw [reassoc_of% e1, reassoc_of% e2, γ.comp_onePartπ_ι_assoc h3, associator_naturality_assoc]
  left_unitality X := by
    apply ObjectProperty.hom_ext
    change (λ_ (γ.onePart X)).hom = γ.onePartπ (𝟙_ C) ▷ γ.onePart X ≫
      ((γ.onePartι (𝟙_ C) ⊗ₘ γ.onePartι X) ≫ γ.onePartπ (𝟙_ C ⊗ X)) ≫
        γ.onePartι (𝟙_ C ⊗ X) ≫ (λ_ X).hom ≫ γ.onePartπ X
    have h1 : γ.component 1 (𝟙_ C ⊗ γ.onePart X) := by
      have h := γ.tensor_mem γ.unit_mem (γ.onePart_mem X)
      rwa [one_mul] at h
    have e1 : γ.onePartπ (𝟙_ C) ▷ γ.onePart X ≫ (γ.onePartι (𝟙_ C) ⊗ₘ γ.onePartι X) =
        𝟙_ C ◁ γ.onePartι X := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, γ.onePartπ_ι,
        γ.proj_one_unit, id_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% e1, γ.comp_onePartπ_ι_assoc h1, leftUnitor_naturality_assoc,
      γ.onePartι_π, Category.comp_id]
  right_unitality X := by
    apply ObjectProperty.hom_ext
    change (ρ_ (γ.onePart X)).hom = γ.onePart X ◁ γ.onePartπ (𝟙_ C) ≫
      ((γ.onePartι X ⊗ₘ γ.onePartι (𝟙_ C)) ≫ γ.onePartπ (X ⊗ 𝟙_ C)) ≫
        γ.onePartι (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom ≫ γ.onePartπ X
    have h1 : γ.component 1 (γ.onePart X ⊗ 𝟙_ C) := by
      have h := γ.tensor_mem (γ.onePart_mem X) γ.unit_mem
      rwa [one_mul] at h
    have e1 : γ.onePart X ◁ γ.onePartπ (𝟙_ C) ≫ (γ.onePartι X ⊗ₘ γ.onePartι (𝟙_ C)) =
        γ.onePartι X ▷ 𝟙_ C := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, γ.onePartπ_ι,
        γ.proj_one_unit, tensorHom_id]
    simp only [Category.assoc]
    rw [reassoc_of% e1, γ.comp_onePartπ_ι_assoc h1, rightUnitor_naturality_assoc,
      γ.onePartι_π, Category.comp_id]

end Grading

end TensorCat

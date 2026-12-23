/-
First properties of gradings of monoidal preadditive categories by groups.
-/
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.GradedFamily

/-!
# First properties of gradings

For a grading `γ : TensorCat.Grading G C`:

* `TensorCat.Grading.of_isZero`: zero objects are homogeneous of every degree;
* `TensorCat.Grading.of_iso`, `TensorCat.Grading.isClosedUnderIsomorphisms_component`: each
  component is closed under isomorphism;
* `TensorCat.Grading.isZero_of_mem_of_mem`: an object that is homogeneous of two different
  degrees is zero;
* `TensorCat.Grading.of_retract`: each component is closed under direct summands;
* `TensorCat.Grading.ofTensorAdditive`: when the tensor product is additive, a grading can
  be given by a decomposition into classes closed under finite direct sums; the law on the
  unit object and closure under isomorphisms, kernels and cokernels follow.
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- Zero objects are homogeneous of every degree. -/
theorem of_isZero (g : G) {X : C} (hX : IsZero X) : γ.component g X :=
  GradedFamily.of_isZero γ.component γ.biproduct_mem g hX

/-- Each component of a grading is closed under isomorphism. -/
theorem of_iso {g : G} {X Y : C} (e : X ≅ Y) (hX : γ.component g X) : γ.component g Y :=
  GradedFamily.of_iso γ.component γ.biproduct_mem e hX

/-- Each component of a grading is closed under isomorphism. -/
instance isClosedUnderIsomorphisms_component (g : G) :
    (γ.component g).IsClosedUnderIsomorphisms :=
  γ.isClosedUnderIsomorphisms g

/-- Each component of a grading is closed under kernels. -/
instance isClosedUnderKernels_component (g : G) : (γ.component g).IsClosedUnderKernels :=
  γ.isClosedUnderKernels g

/-- Each component of a grading is closed under cokernels. -/
instance isClosedUnderCokernels_component (g : G) : (γ.component g).IsClosedUnderCokernels :=
  γ.isClosedUnderCokernels g

/-- An object that is homogeneous of two different degrees is zero. -/
theorem isZero_of_mem_of_mem {g h : G} (hgh : g ≠ h) {X : C} (hg : γ.component g X)
    (hh : γ.component h X) : IsZero X :=
  GradedFamily.isZero_of_mem_of_mem γ.component γ.eq_zero_of_ne hgh hg hh

/-- A direct summand of a homogeneous object is homogeneous of the same degree. -/
theorem of_retract {g : G} {X A : C} (i : A ⟶ X) (r : X ⟶ A) (hir : i ≫ r = 𝟙 A)
    (hX : γ.component g X) : γ.component g A :=
  GradedFamily.of_retract γ.component γ.biproduct_mem γ.eq_zero_of_ne
    γ.exists_decomposition i r hir hX

/-- A non-zero object is homogeneous of at most one degree. -/
theorem eq_of_mem_of_mem {g h : G} {X : C} (hX : ¬ IsZero X) (hg : γ.component g X)
    (hh : γ.component h X) : g = h := by
  by_contra hgh
  exact hX (γ.isZero_of_mem_of_mem hgh hg hh)

/-- A decomposition of a category `C` with additive tensor product into full subcategories
indexed by `G`, each closed under finite direct sums, and compatible with the tensor product
is a grading: the unit object then has degree `1`, and each component is closed under
isomorphisms, kernels and cokernels. -/
def ofTensorAdditive [MonoidalPreadditive C] (component : G → ObjectProperty C)
    (tensor_mem : ∀ {g h : G} {X Y : C}, component g X → component h Y →
      component (g * h) (X ⊗ Y))
    (eq_zero_of_ne : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, component g X → component h Y →
      ∀ f : X ⟶ Y, f = 0)
    (exists_decomposition : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C)
      (b : Bicone Y), (∀ i, component (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (X ≅ b.pt))
    (biproduct_mem : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, component g (Y i)) → component g b.pt) : Grading G C where
  component := component
  tensor_mem := tensor_mem
  eq_zero_of_ne := eq_zero_of_ne
  unit_mem :=
    GradedFamily.unit_mem component tensor_mem biproduct_mem eq_zero_of_ne exists_decomposition
  exists_decomposition := exists_decomposition
  biproduct_mem := biproduct_mem
  isClosedUnderIsomorphisms := GradedFamily.isClosedUnderIsomorphisms component biproduct_mem
  isClosedUnderKernels :=
    GradedFamily.isClosedUnderKernels component biproduct_mem eq_zero_of_ne exists_decomposition
  isClosedUnderCokernels :=
    GradedFamily.isClosedUnderCokernels component biproduct_mem eq_zero_of_ne
      exists_decomposition
  monoidalPreadditive := inferInstance

/-- The components of the grading built from a decomposition are the given classes. -/
@[simp]
theorem ofTensorAdditive_component [MonoidalPreadditive C] (component : G → ObjectProperty C)
    (tensor_mem : ∀ {g h : G} {X Y : C}, component g X → component h Y →
      component (g * h) (X ⊗ Y))
    (eq_zero_of_ne : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, component g X → component h Y →
      ∀ f : X ⟶ Y, f = 0)
    (exists_decomposition : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C)
      (b : Bicone Y), (∀ i, component (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (X ≅ b.pt))
    (biproduct_mem : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
      (∀ i, component g (Y i)) → component g b.pt) :
    (ofTensorAdditive component tensor_mem eq_zero_of_ne exists_decomposition
      biproduct_mem).component = component :=
  rfl

end Grading

end TensorCat

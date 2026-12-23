import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of the scalars of a linear category

For a `k`-linear category `C` and a `k`-algebra `K`, the category with the objects of `C` and the
morphism spaces `K ⊗ Hom(X, Y)` is `K`-linear, and `C` maps to it by `f ↦ 1 ⊗ f`.
-/

open CategoryTheory Limits TensorProduct

namespace Canon

universe w v u

/-- The objects of the extension of scalars of `C` from `k` to `K`, which are those of `C`. -/
structure ScalarExtension (k : Type w) (K : Type v) (C : Type u) : Type u where
  /-- The underlying object of `C`. -/
  obj : C

namespace ScalarExtension

variable {k : Type w} [Field k] {K : Type v} [CommRing K] [Algebra k K] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The composition, the bilinear extension of that of `C`. -/
noncomputable def compBilinear (X Y Z : C) :
    K ⊗[k] (X ⟶ Y) →ₗ[k] K ⊗[k] (Y ⟶ Z) →ₗ[k] K ⊗[k] (X ⟶ Z) :=
  TensorProduct.map₂ (LinearMap.mul k K) (Linear.comp X Y Z)

@[simp]
theorem compBilinear_tmul {X Y Z : C} (a b : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    compBilinear X Y Z (a ⊗ₜ[k] f) (b ⊗ₜ[k] g) = (a * b) ⊗ₜ[k] (f ≫ g) :=
  rfl

noncomputable instance category : Category.{v} (ScalarExtension k K C) where
  Hom X Y := K ⊗[k] (X.obj ⟶ Y.obj)
  id X := 1 ⊗ₜ[k] 𝟙 X.obj
  comp f g := compBilinear _ _ _ f g
  id_comp {X Y} f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | tmul a f => simp
    | add f f' hf hf' => simp [hf, hf']
  comp_id {X Y} f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | tmul a f => simp
    | add f f' hf hf' => simp [hf, hf']
  assoc {X Y Z W} f g h := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | tmul a f =>
      induction g using TensorProduct.induction_on with
      | zero => simp
      | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
      | tmul b g =>
        induction h using TensorProduct.induction_on with
        | zero => simp
        | add h h' hh hh' => simp only [map_add, hh, hh']
        | tmul c h => simp [mul_assoc]

/-- The morphism `a ⊗ f`. -/
noncomputable abbrev homMk (a : K) {X Y : C} (f : X ⟶ Y) :
    (⟨X⟩ : ScalarExtension k K C) ⟶ ⟨Y⟩ :=
  a ⊗ₜ[k] f

noncomputable instance preadditive : Preadditive (ScalarExtension k K C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (K ⊗[k] (X.obj ⟶ Y.obj)))
  add_comp _ _ _ f f' g := LinearMap.congr_fun ((compBilinear _ _ _).map_add f f') g
  comp_add _ _ _ f g g' := (compBilinear _ _ _ f).map_add g g'

theorem induction_hom {X Y : ScalarExtension k K C} {motive : (X ⟶ Y) → Prop}
    (zero : motive 0) (tmul : ∀ (a : K) (f : X.obj ⟶ Y.obj), motive (homMk a f))
    (add : ∀ f g, motive f → motive g → motive (f + g)) (f : X ⟶ Y) : motive f :=
  TensorProduct.induction_on f zero tmul add

@[simp]
theorem homMk_comp {X Y Z : C} (a b : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (homMk a f ≫ homMk b g : (⟨X⟩ : ScalarExtension k K C) ⟶ ⟨Z⟩) = homMk (a * b) (f ≫ g) :=
  rfl

theorem id_eq (X : ScalarExtension k K C) : 𝟙 X = homMk 1 (𝟙 X.obj) :=
  rfl

theorem compBilinear_smul_left (r : K) {X Y Z : C} (f : K ⊗[k] (X ⟶ Y))
    (g : K ⊗[k] (Y ⟶ Z)) :
    compBilinear X Y Z (r • f) g = r • compBilinear X Y Z f g := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [smul_add, hf, hf']
  | tmul a f =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, smul_add, hg, hg']
    | tmul b g => simp [TensorProduct.smul_tmul', mul_assoc]

theorem compBilinear_smul_right (r : K) {X Y Z : C} (f : K ⊗[k] (X ⟶ Y))
    (g : K ⊗[k] (Y ⟶ Z)) :
    compBilinear X Y Z f (r • g) = r • compBilinear X Y Z f g := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [smul_add, hf, hf']
  | tmul a f =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, smul_add, hg, hg']
    | tmul b g => simp [TensorProduct.smul_tmul', mul_left_comm]

noncomputable instance linear : Linear K (ScalarExtension k K C) where
  homModule X Y := inferInstanceAs (Module K (K ⊗[k] (X.obj ⟶ Y.obj)))
  smul_comp _ _ _ r f g := compBilinear_smul_left r f g
  comp_smul _ _ _ f r g := compBilinear_smul_right r f g

@[simp]
theorem smul_homMk (r a : K) {X Y : C} (f : X ⟶ Y) :
    r • (homMk a f : (⟨X⟩ : ScalarExtension k K C) ⟶ ⟨Y⟩) = homMk (r * a) f :=
  TensorProduct.smul_tmul' r a f

variable (k K C) in
/-- The functor `f ↦ 1 ⊗ f` to the extension of scalars. -/
@[simps]
noncomputable def baseFunctor : C ⥤ ScalarExtension k K C where
  obj X := ⟨X⟩
  map f := homMk 1 f
  map_id _ := rfl
  map_comp f g := by simp

instance : (baseFunctor k K C).Additive where
  map_add := TensorProduct.tmul_add _ _ _

/-- Finite biproducts of `C` are those of the extension of scalars. -/
instance hasFiniteBiproducts [HasFiniteBiproducts C] :
    HasFiniteBiproducts (ScalarExtension k K C) :=
  ⟨fun n => ⟨fun F => by
    let b := biproduct.bicone fun j => (F j).obj
    exact HasBiproduct.mk ⟨(baseFunctor k K C).mapBicone b,
      isBilimitOfTotal _ <| by
        change ∑ j, (baseFunctor k K C).map (b.π j) ≫ (baseFunctor k K C).map (b.ι j) = _
        simp only [← Functor.map_comp, ← Functor.map_sum]
        rw [IsBilimit.total (biproduct.isBilimit fun j => (F j).obj)]
        exact (baseFunctor k K C).map_id _⟩⟩⟩

/-- A `k`-linear functional on `K` takes a morphism of the extension of scalars to one of `C`. -/
noncomputable def descend (l : K →ₗ[k] k) {X Y : ScalarExtension k K C} (f : X ⟶ Y) :
    X.obj ⟶ Y.obj :=
  TensorProduct.lid k _ (l.rTensor _ f)

@[simp]
theorem descend_homMk (l : K →ₗ[k] k) {X Y : C} (a : K) (f : X ⟶ Y) :
    descend l (homMk a f : (⟨X⟩ : ScalarExtension k K C) ⟶ ⟨Y⟩) = l a • f := by
  simp [descend]

@[simp]
theorem descend_zero (l : K →ₗ[k] k) {X Y : ScalarExtension k K C} :
    descend l (0 : X ⟶ Y) = 0 := by
  change TensorProduct.lid k _ (l.rTensor _ (0 : K ⊗[k] (X.obj ⟶ Y.obj))) = 0
  simp

@[simp]
theorem descend_add (l : K →ₗ[k] k) {X Y : ScalarExtension k K C} (f g : X ⟶ Y) :
    descend l (f + g) = descend l f + descend l g :=
  ((TensorProduct.lid k _).toLinearMap ∘ₗ l.rTensor _).map_add f g

/-- Descending commutes with composition by morphisms of `C` on the right. -/
theorem descend_comp (l : K →ₗ[k] k) {X Y : ScalarExtension k K C} {Z : C} (f : X ⟶ Y)
    (g : Y.obj ⟶ Z) : descend l (f ≫ (homMk 1 g : Y ⟶ ⟨Z⟩)) = descend l f ≫ g := by
  induction f using induction_hom with
  | zero => simp
  | tmul a f => simp
  | add f f' hf hf' => simp [Preadditive.add_comp, hf, hf']

/-- Descending commutes with composition by morphisms of `C` on the left. -/
theorem comp_descend (l : K →ₗ[k] k) {X : C} {Y Z : ScalarExtension k K C} (f : X ⟶ Y.obj)
    (g : Y ⟶ Z) : descend l ((homMk 1 f : ⟨X⟩ ⟶ Y) ≫ g) = f ≫ descend l g := by
  induction g using induction_hom with
  | zero => simp
  | tmul a g => simp
  | add g g' hg hg' => simp [Preadditive.comp_add, hg, hg']

end ScalarExtension

end Canon

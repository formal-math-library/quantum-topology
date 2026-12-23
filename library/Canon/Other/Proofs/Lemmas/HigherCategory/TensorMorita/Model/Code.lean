import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Finite
import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.Equivalence
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Small
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Coded finite categories

The spaces of a model of the Morita 3-category lie in `Type 0`, while the categories that it
describes do not. A coded category has one fixed type of objects, depending on the field alone,
coordinate spaces as spaces of morphisms and structure constants for composition; coded categories
form a small type and every finite category is linearly equivalent to a coded one.

## Main definitions

* `Canon.LinearCode`: a linear category in coordinates;
* `Canon.FiniteCode`: one that is a finite abelian category, with `FiniteCode.Obj` its small
  category and `FiniteCode.Carrier` the same category on a type of objects one universe up;
* `Canon.FiniteCode.vect`: a code of finite-dimensional vector spaces.

## Main results

* `Canon.FiniteCode.exists_equivalence`: every finite category has a code.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w v u

/-- The objects shared by all coded categories over `k`. -/
abbrev CodeObject (k : Type w) : Type w := ℕ × ℕ × List k

/-- A linear category in coordinates: a dimension for every pair of objects, and structure
constants for identities and composition. -/
structure LinearCode (k : Type w) [Field k] : Type w where
  /-- The dimension of a space of morphisms. -/
  dim : CodeObject k → CodeObject k → ℕ
  /-- The coordinates of an identity. -/
  one : ∀ x, Fin (dim x x) → k
  /-- Composition in coordinates. -/
  mul : ∀ x y z, (Fin (dim x y) → k) →ₗ[k] (Fin (dim y z) → k) →ₗ[k] (Fin (dim x z) → k)
  one_mul : ∀ x y f, mul x x y (one x) f = f
  mul_one : ∀ x y f, mul x y y f (one y) = f
  mul_assoc : ∀ x y z t f g h, mul x z t (mul x y z f g) h = mul x y t f (mul y z t g h)

namespace LinearCode

variable {k : Type w} [Field k]

/-- The objects of the category of a code. -/
def Obj (_ : LinearCode k) : Type w := CodeObject k

variable (A : LinearCode k)

instance : Category.{w} A.Obj where
  Hom x y := Fin (A.dim x y) → k
  id := A.one
  comp {x y z} f g := A.mul x y z f g
  id_comp := A.one_mul _ _
  comp_id := A.mul_one _ _
  assoc := A.mul_assoc _ _ _ _

instance (x y : A.Obj) : AddCommGroup (x ⟶ y) :=
  inferInstanceAs (AddCommGroup (Fin (A.dim x y) → k))

instance (x y : A.Obj) : Module k (x ⟶ y) :=
  inferInstanceAs (Module k (Fin (A.dim x y) → k))

instance : Preadditive A.Obj where
  add_comp x y z f f' g := by
    have h := LinearMap.congr_fun (map_add (A.mul x y z) f f') g
    exact h
  comp_add x y z f g g' := by
    have h := map_add (A.mul x y z f) g g'
    exact h

instance : Linear k A.Obj where
  smul_comp x y z c f g := by
    have h := LinearMap.congr_fun (map_smul (A.mul x y z) c f) g
    exact h
  comp_smul x y z f c g := by
    have h := map_smul (A.mul x y z f) c g
    exact h

theorem id_def (x : A.Obj) : 𝟙 x = A.one x := rfl

theorem comp_def {x y z : A.Obj} (f : x ⟶ y) (g : y ⟶ z) : f ≫ g = A.mul x y z f g := rfl

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] (f : CodeObject k → C)
  [∀ X Y : C, Module.Finite k (X ⟶ Y)]

/-- The coordinates of the morphisms between two objects of a family. -/
def coord (x y : CodeObject k) :
    (f x ⟶ f y) ≃ₗ[k] (Fin (Module.finrank k (f x ⟶ f y)) → k) :=
  (Module.finBasis k (f x ⟶ f y)).equivFun

/-- The code of a family of objects of a linear category with finite spaces of morphisms. -/
def ofFamily : LinearCode k where
  dim x y := Module.finrank k (f x ⟶ f y)
  one x := coord C f x x (𝟙 _)
  mul x y z := ((Linear.comp (f x) (f y) (f z) : (f x ⟶ f y) →ₗ[k] (f y ⟶ f z) →ₗ[k]
      (f x ⟶ f z)).compl₁₂
    (coord C f x y).symm.toLinearMap (coord C f y z).symm.toLinearMap).compr₂
      (coord C f x z).toLinearMap
  one_mul x y g := by simp
  mul_one x y g := by simp
  mul_assoc x y z t g h l := by simp [Category.assoc]

/-- The functor of the code of a family into the category of the family. -/
def decode : (ofFamily C f).Obj ⥤ C where
  obj := f
  map {x y} g := (coord C f x y).symm g
  map_id x := (coord C f x x).symm_apply_apply _
  map_comp {x _ z} _ _ := (coord C f x z).symm_apply_apply _

instance : (decode C f).Additive where
  map_add {x y g h} := map_add (coord C f x y).symm g h

instance : (decode C f).Linear k where
  map_smul {x y} g c := map_smul (coord C f x y).symm c g

instance : (decode C f).Full where
  map_surjective {x y} g := ⟨coord C f x y g, (coord C f x y).symm_apply_apply g⟩

instance : (decode C f).Faithful where
  map_injective {x y} _ _ h := (coord C f x y).symm.injective h

end LinearCode

/-- A coded category that is abelian and finite. -/
structure FiniteCode (k : Type w) [Field k] : Type w extends LinearCode k where
  hasFiniteProducts : HasFiniteProducts toLinearCode.Obj
  hasKernels : HasKernels toLinearCode.Obj
  hasCokernels : HasCokernels toLinearCode.Obj
  normalMono : IsNormalMonoCategory toLinearCode.Obj
  normalEpi : IsNormalEpiCategory toLinearCode.Obj
  isFiniteCategory : @IsFiniteCategory k _ toLinearCode.Obj _
    { has_finite_products := hasFiniteProducts, has_kernels := hasKernels,
      has_cokernels := hasCokernels, normalMonoOfMono := normalMono.normalMonoOfMono,
      normalEpiOfEpi := normalEpi.normalEpiOfEpi } inferInstance

namespace FiniteCode

variable {k : Type w} [Field k]

/-- The objects of the category of a code. -/
abbrev Obj (A : FiniteCode k) : Type w := A.toLinearCode.Obj

instance (A : FiniteCode k) : Abelian A.Obj where
  has_finite_products := A.hasFiniteProducts
  has_kernels := A.hasKernels
  has_cokernels := A.hasCokernels
  normalMonoOfMono := A.normalMono.normalMonoOfMono
  normalEpiOfEpi := A.normalEpi.normalEpiOfEpi

instance (A : FiniteCode k) : IsFiniteCategory k A.Obj := A.isFiniteCategory

variable (k) in
/-- Every finite category is linearly equivalent to the category of a code. -/
theorem exists_equivalence (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [IsFiniteCategory k C] :
    ∃ (A : FiniteCode k) (e : A.Obj ≌ C), e.functor.Additive ∧ e.functor.Linear k := by
  obtain ⟨f, hf⟩ := IsFiniteCategory.exists_objects k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) :=
    IsLocallyFinite.finiteDimensional_hom (k := k)
  let F := LinearCode.decode (k := k) C f
  have : F.EssSurj := ⟨fun X ↦ hf X⟩
  have : F.IsEquivalence := { }
  have hp : HasFiniteProducts (LinearCode.ofFamily (k := k) C f).Obj :=
    ⟨fun n ↦ Adjunction.hasLimitsOfShape_of_equivalence F⟩
  let := abelianOfEquivalence F
  exact ⟨⟨LinearCode.ofFamily (k := k) C f, hp, inferInstance, inferInstance, inferInstance,
    inferInstance, isFiniteCategory_of_equivalence F⟩, F.asEquivalence,
    inferInstanceAs F.Additive, inferInstanceAs (F.Linear k)⟩

/-- The objects of a code one universe up. -/
def liftObj (A : FiniteCode k) : ULift.{w + 1} (CodeObject k) → A.Obj := ULift.down

/-- The category of a code with its objects lifted to the universe of the carriers of finite
tensor categories and finite bimodule categories. -/
abbrev Carrier (A : FiniteCode k) : Type (w + 1) := InducedCategory A.Obj A.liftObj

section Carrier

variable (A : FiniteCode k)

/-- Forgetting the lift of the objects. -/
abbrev down : A.Carrier ⥤ A.Obj := inducedFunctor A.liftObj

instance : A.down.EssSurj := ⟨fun x ↦ ⟨ULift.up x, ⟨Iso.refl _⟩⟩⟩

instance : A.down.IsEquivalence where

instance : HasFiniteProducts A.Carrier :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence A.down⟩

instance : Abelian A.Carrier := abelianOfEquivalence A.down

instance : IsFiniteCategory k A.Carrier := isFiniteCategory_of_equivalence A.down

/-- The category of a code and its lift are equivalent. -/
def carrierEquivalence : A.Carrier ≌ A.Obj := A.down.asEquivalence

instance : A.carrierEquivalence.functor.Additive := inferInstanceAs A.down.Additive

instance : A.carrierEquivalence.functor.Linear k := inferInstanceAs (A.down.Linear k)

end Carrier

variable (k) in
/-- A code of finite-dimensional vector spaces. -/
def vect : FiniteCode k :=
  (exists_equivalence k (FGModuleCat.{w} k)).choose

end FiniteCode

end Canon

end

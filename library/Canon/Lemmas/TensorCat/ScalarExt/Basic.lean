/-
The extension of scalars of a linear category.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of scalars of a linear category

Let `C` be a `k`-linear category and `L` a commutative `k`-algebra. The category
`TensorCat.ScalarExt k L C` has the objects of `C`, and its morphisms from `X` to `Y` are the
elements of `L ⊗[k] (X ⟶ Y)`, composed by `(a ⊗ f) ≫ (b ⊗ g) = (a * b) ⊗ (f ≫ g)`. It is an
`L`-linear category.

* `TensorCat.ScalarExt.embedding k L C`: the functor `C ⥤ ScalarExt k L C`, `f ↦ 1 ⊗ f`.
* `TensorCat.ScalarExt.retract ρ`: for a `k`-linear map `ρ : L → k`, the additive maps
  `a ⊗ f ↦ ρ a • f` from the morphisms of `ScalarExt k L C` to those of `C`. They are
  compatible with composition with morphisms of `C` on both sides, and when `ρ 1 = 1` they
  are retractions of the embedding. Over a field such a `ρ` exists when `L` is not zero.
-/

universe w w' v u

namespace TensorCat

open CategoryTheory TensorProduct

/-- The objects of the extension of scalars of a `k`-linear category `C` to a `k`-algebra
`L`: the objects of `C`. -/
structure ScalarExt (k : Type w) (L : Type w') (C : Type u) : Type u where
  /-- The underlying object of `C`. -/
  obj : C

namespace ScalarExt

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The composition of the extension of scalars, as a bilinear map:
`(a ⊗ f, b ⊗ g) ↦ (a * b) ⊗ (f ≫ g)`. -/
noncomputable def compₗ (X Y Z : C) :
    L ⊗[k] (X ⟶ Y) →ₗ[k] L ⊗[k] (Y ⟶ Z) →ₗ[k] L ⊗[k] (X ⟶ Z) :=
  TensorProduct.map₂ (LinearMap.mul k L) (Linear.comp X Y Z)

/-- The composition of the extension of scalars on pure tensors. -/
theorem compₗ_tmul {X Y Z : C} (a b : L) (f : X ⟶ Y) (g : Y ⟶ Z) :
    compₗ X Y Z (a ⊗ₜ[k] f) (b ⊗ₜ[k] g) = (a * b) ⊗ₜ[k] (f ≫ g) :=
  rfl

/-- The tensor `1 ⊗ 𝟙` is a left unit for the composition of the extension of scalars. -/
theorem compₗ_id_left {X Y : C} (t : L ⊗[k] (X ⟶ Y)) :
    compₗ X X Y ((1 : L) ⊗ₜ[k] 𝟙 X) t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a f => simp [compₗ_tmul]
  | add s t hs ht => rw [map_add, hs, ht]

/-- The tensor `1 ⊗ 𝟙` is a right unit for the composition of the extension of scalars. -/
theorem compₗ_id_right {X Y : C} (t : L ⊗[k] (X ⟶ Y)) :
    compₗ X Y Y t ((1 : L) ⊗ₜ[k] 𝟙 Y) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a f => simp [compₗ_tmul]
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]

/-- The composition of the extension of scalars is associative. -/
theorem compₗ_assoc {X₀ X₁ X₂ X₃ : C} (s : L ⊗[k] (X₀ ⟶ X₁)) (t : L ⊗[k] (X₁ ⟶ X₂))
    (u : L ⊗[k] (X₂ ⟶ X₃)) :
    compₗ X₀ X₂ X₃ (compₗ X₀ X₁ X₂ s t) u = compₗ X₀ X₁ X₃ s (compₗ X₁ X₂ X₃ t u) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul a f =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | tmul b g =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u u' hu hu' => simp only [map_add, hu, hu']
      | tmul c h => simp [compₗ_tmul, mul_assoc]

/-- The composition of the extension of scalars is linear over `L` in its first argument. -/
theorem compₗ_smul_left {X Y Z : C} (b : L) (s : L ⊗[k] (X ⟶ Y)) (t : L ⊗[k] (Y ⟶ Z)) :
    compₗ X Y Z (b • s) t = b • compₗ X Y Z s t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [smul_add, map_add, LinearMap.add_apply, hs, hs']
  | tmul a f =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']
    | tmul c g => simp [TensorProduct.smul_tmul', compₗ_tmul, mul_assoc]

/-- The composition of the extension of scalars is linear over `L` in its second
argument. -/
theorem compₗ_smul_right {X Y Z : C} (b : L) (s : L ⊗[k] (X ⟶ Y)) (t : L ⊗[k] (Y ⟶ Z)) :
    compₗ X Y Z s (b • t) = b • compₗ X Y Z s t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [smul_add, map_add, LinearMap.add_apply, hs, hs']
  | tmul a f =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']
    | tmul c g => simp [TensorProduct.smul_tmul', compₗ_tmul, mul_left_comm]

/-- The extension of scalars `ScalarExt k L C` of a `k`-linear category `C` to a commutative
`k`-algebra `L`: the morphisms from `X` to `Y` are the elements of `L ⊗[k] (X ⟶ Y)`, the
identity of `X` is `1 ⊗ 𝟙 X`, and composition is the bilinear extension of
`(a ⊗ f) ≫ (b ⊗ g) = (a * b) ⊗ (f ≫ g)`. -/
noncomputable instance category : Category.{max w' v} (ScalarExt k L C) where
  Hom X Y := L ⊗[k] (X.obj ⟶ Y.obj)
  id X := (1 : L) ⊗ₜ[k] 𝟙 X.obj
  comp {X Y Z} s t := compₗ X.obj Y.obj Z.obj s t
  id_comp := compₗ_id_left
  comp_id := compₗ_id_right
  assoc := compₗ_assoc

/-- The morphism `a ⊗ f` of the extension of scalars given by a scalar `a` of `L` and a
morphism `f` of `C`. -/
def homMk {X Y : ScalarExt k L C} (a : L) (f : X.obj ⟶ Y.obj) : X ⟶ Y :=
  a ⊗ₜ[k] f

/-- The identity of an object of the extension of scalars is `1 ⊗ 𝟙`. -/
theorem id_def (X : ScalarExt k L C) : 𝟙 X = homMk 1 (𝟙 X.obj) :=
  rfl

/-- Composition of pure tensors: `(a ⊗ f) ≫ (b ⊗ g) = (a * b) ⊗ (f ≫ g)`. -/
@[simp]
theorem homMk_comp_homMk {X Y Z : ScalarExt k L C} (a b : L) (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ Z.obj) : homMk a f ≫ homMk b g = homMk (a * b) (f ≫ g) :=
  rfl

/-- The morphism spaces of the extension of scalars are the tensor products, as abelian
groups. -/
noncomputable instance preadditive : Preadditive (ScalarExt k L C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (L ⊗[k] (X.obj ⟶ Y.obj)))
  add_comp X Y Z s s' t := (compₗ X.obj Y.obj Z.obj).map_add₂ s s' t
  comp_add X Y Z s t t' := (compₗ X.obj Y.obj Z.obj s).map_add t t'

/-- The tensor `a ⊗ f` is additive in `f`. -/
theorem homMk_add_right {X Y : ScalarExt k L C} (a : L) (f f' : X.obj ⟶ Y.obj) :
    homMk a (f + f') = homMk a f + homMk a f' :=
  TensorProduct.tmul_add a f f'

/-- The tensor `a ⊗ 0` is zero. -/
@[simp]
theorem homMk_zero_right {X Y : ScalarExt k L C} (a : L) :
    homMk a (0 : X.obj ⟶ Y.obj) = 0 :=
  TensorProduct.tmul_zero _ a

/-- A property of the morphisms of the extension of scalars that holds for the tensors
`a ⊗ f` and is stable under sums holds for all of them. -/
theorem hom_induction {X Y : ScalarExt k L C} {motive : (X ⟶ Y) → Prop}
    (homMk : ∀ (a : L) (f : X.obj ⟶ Y.obj), motive (homMk a f))
    (add : ∀ s t : X ⟶ Y, motive s → motive t → motive (s + t)) (s : X ⟶ Y) : motive s :=
  TensorProduct.induction_on s (by simpa using homMk 0 0) homMk add

/-- The morphism spaces of the extension of scalars are modules over `L`, which acts on the
first factor: `b • (a ⊗ f) = (b * a) ⊗ f`. -/
noncomputable instance linear : Linear L (ScalarExt k L C) where
  homModule X Y := inferInstanceAs (Module L (L ⊗[k] (X.obj ⟶ Y.obj)))
  smul_comp _ _ _ b s t := compₗ_smul_left b s t
  comp_smul _ _ _ s b t := compₗ_smul_right b s t

/-- A scalar of `L` acts on a tensor `a ⊗ f` through its first factor. -/
theorem smul_homMk {X Y : ScalarExt k L C} (b a : L) (f : X.obj ⟶ Y.obj) :
    b • homMk a f = homMk (b * a) f :=
  rfl

variable (k L C) in
/-- The functor from a `k`-linear category `C` to its extension of scalars: the identity on
objects, `f ↦ 1 ⊗ f` on morphisms. It is reducible, so that its value at `X` and the object
`⟨X⟩` can be used for one another. -/
noncomputable abbrev embedding : C ⥤ ScalarExt k L C where
  obj X := ⟨X⟩
  map f := homMk 1 f
  map_id _ := rfl
  map_comp f g := by rw [homMk_comp_homMk, one_mul]

/-- The embedding into the extension of scalars on morphisms: `f ↦ 1 ⊗ f`. -/
theorem embedding_map {X Y : C} (f : X ⟶ Y) :
    (embedding k L C).map f = homMk (X := ⟨X⟩) (Y := ⟨Y⟩) 1 f :=
  rfl

/-- The embedding into the extension of scalars is additive. -/
instance embedding_additive : (embedding k L C).Additive where
  map_add {_ _ f g} := homMk_add_right 1 f g

section Retract

variable (ρ : L →ₗ[k] k)

/-- For a `k`-linear map `ρ : L → k`, the additive map `a ⊗ f ↦ ρ a • f` from the
morphisms of the extension of scalars to the morphisms of `C`. -/
noncomputable def retract {X Y : ScalarExt k L C} : (X ⟶ Y) →+ (X.obj ⟶ Y.obj) :=
  (TensorProduct.lift ((LinearMap.lsmul k (X.obj ⟶ Y.obj)).comp ρ)).toAddMonoidHom

/-- The retraction of a tensor: `a ⊗ f ↦ ρ a • f`. -/
@[simp]
theorem retract_homMk {X Y : ScalarExt k L C} (a : L) (f : X.obj ⟶ Y.obj) :
    retract ρ (homMk a f) = ρ a • f :=
  rfl

/-- The retraction is compatible with composition with a morphism of `C` on the left. -/
theorem retract_map_comp {X : C} {Y Z : ScalarExt k L C} (f : X ⟶ Y.obj) (s : Y ⟶ Z) :
    retract ρ ((embedding k L C).map f ≫ s) = f ≫ retract ρ s := by
  induction s using hom_induction with
  | add s s' hs hs' => rw [Preadditive.comp_add, map_add, map_add, hs, hs',
      Preadditive.comp_add]
  | homMk a g =>
    rw [embedding_map, homMk_comp_homMk, retract_homMk, retract_homMk, one_mul]
    exact (Linear.comp_smul _ _ _ f (ρ a) g).symm

/-- The retraction is compatible with composition with a morphism of `C` on the right. -/
theorem retract_comp_map {X Y : ScalarExt k L C} {Z : C} (s : X ⟶ Y) (g : Y.obj ⟶ Z) :
    retract ρ (s ≫ (embedding k L C).map g) = retract ρ s ≫ g := by
  induction s using hom_induction with
  | add s s' hs hs' => rw [Preadditive.add_comp, map_add, map_add, hs, hs',
      Preadditive.add_comp]
  | homMk a f =>
    rw [embedding_map, homMk_comp_homMk, retract_homMk, retract_homMk, mul_one]
    exact (Linear.smul_comp _ _ _ (ρ a) f g).symm

/-- The retraction is compatible with composition with morphisms of `C` on both sides. -/
theorem retract_map_comp_comp {X W : C} {Y Z : ScalarExt k L C} (f : X ⟶ Y.obj) (s : Y ⟶ Z)
    (g : Z.obj ⟶ W) :
    retract ρ ((embedding k L C).map f ≫ s ≫ (embedding k L C).map g) =
      f ≫ retract ρ s ≫ g := by
  rw [retract_map_comp, retract_comp_map]

/-- When `ρ 1 = 1`, the retraction is a retraction of the embedding. -/
theorem retract_map (hρ : ρ 1 = 1) {X Y : C} (f : X ⟶ Y) :
    retract ρ ((embedding k L C).map f) = f := by
  rw [embedding_map, retract_homMk, hρ, one_smul]

end Retract

/-- Over a field `k`, a non-zero `k`-algebra `L` has a `k`-linear map `ρ : L → k` with
`ρ 1 = 1`. -/
theorem exists_linearMap_one_eq_one (k : Type w) [Field k] (L : Type w') [CommRing L]
    [Algebra k L] [Nontrivial L] : ∃ ρ : L →ₗ[k] k, ρ 1 = 1 := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k L).injective)
  refine ⟨ρ, ?_⟩
  have h := LinearMap.congr_fun hρ 1
  simpa using h

end ScalarExt

end TensorCat

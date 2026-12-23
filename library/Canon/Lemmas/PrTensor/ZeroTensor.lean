/-
The zero tensor category, and functors into categories with at most one morphism between
any two objects.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.Fusion
import Canon.Lemmas.PrTensor.ZeroCells
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The zero tensor category

The modules over the zero ring form a tensor category in the presentable setting in which
any two parallel morphisms are equal. In such a category every equation between morphisms
holds, so constant functors into it carry all the structures one can ask for.

* `PrTensorLemmas.subsingleton_hom_center`: parallel morphisms are equal in the Drinfeld
  centre of a monoidal category in which parallel morphisms are equal, such as the modules
  over the zero ring (`PrTensor.subsingleton_hom_moduleCat_punit`).
* `PrTensorLemmas.zeroTensCat k`: the zero tensor category.
* `PrTensorLemmas.isCocontinuousLinear_of_subsingleton_hom`,
  `PrTensorLemmas.isCocontinuousBilinear_of_subsingleton_hom`: every functor into such a
  category is cocontinuous and linear.
* `PrTensorLemmas.monoidalOfSubsingletonHom`: a functor into such a monoidal category is
  monoidal as soon as it has tensor and unit constraints.
* `PrTensorLemmas.isMonoidal_of_subsingleton_hom`: every natural transformation between
  lax monoidal functors into such a monoidal category is monoidal.
* `PrTensorLemmas.constBalancedFunctor`: the constant functor of two variables as a
  balanced functor.
* `PrTensorLemmas.isZero_of_additive_of_subsingleton_hom`: an additive functor out of such
  a category takes zero objects as values.
* `PrTensorLemmas.isZero_of_isZero_tensorUnit`: in a monoidal preadditive category whose
  unit object is zero, every object is zero.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

/-- If any two parallel morphisms of a monoidal category are equal, then so are any two
parallel morphisms of its Drinfeld centre. -/
theorem subsingleton_hom_center {M : Type*} [Category M] [MonoidalCategory M]
    (h : ∀ X Y : M, Subsingleton (X ⟶ Y)) (X Y : Center M) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => Center.ext f g ((h X.1 Y.1).elim f.f g.f)⟩

/-- The zero tensor category in the presentable setting over `k`: the modules over the zero
ring, with the tensor product over it. -/
noncomputable def zeroTensCat (k : Type u) [Field k] : TensCat k where
  carrier := ModuleCat.{u} PUnit.{u + 1}
  isPrTensor := isPrTensor_moduleCat_algebra k PUnit.{u + 1}

/-- A functor into a monoidal category in which any two parallel morphisms are equal is
monoidal as soon as it has a unit constraint and tensor constraints. -/
@[instance_reducible]
def monoidalOfSubsingletonHom {J : Type*} [Category J] [MonoidalCategory J] {Z : Type*}
    [Category Z] [MonoidalCategory Z] (h : ∀ X Y : Z, Subsingleton (X ⟶ Y)) (F : J ⥤ Z)
    (e : 𝟙_ Z ≅ F.obj (𝟙_ J)) (m : ∀ X Y : J, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) :
    F.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := e
      μIso := m
      μIso_hom_natural_left := fun _ _ => (h _ _).elim _ _
      μIso_hom_natural_right := fun _ _ => (h _ _).elim _ _
      associativity := fun _ _ _ => (h _ _).elim _ _
      left_unitality := fun _ => (h _ _).elim _ _
      right_unitality := fun _ => (h _ _).elim _ _ }

/-- Every natural transformation between lax monoidal functors into a monoidal category in
which any two parallel morphisms are equal is monoidal. The two lax monoidal structures are
explicit arguments. -/
theorem isMonoidal_of_subsingleton_hom {J : Type*} [Category J] [MonoidalCategory J]
    {Z : Type*} [Category Z] [MonoidalCategory Z] (h : ∀ X Y : Z, Subsingleton (X ⟶ Y))
    {F G : J ⥤ Z} (iF : F.LaxMonoidal) (iG : G.LaxMonoidal) (τ : F ⟶ G) :
    NatTrans.IsMonoidal τ :=
  ⟨(h _ _).elim _ _, fun _ _ => (h _ _).elim _ _⟩

section Linear

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Every functor into a preadditive category in which any two parallel morphisms are equal
is linear and preserves all small colimits. -/
theorem isCocontinuousLinear_of_subsingleton_hom (h : ∀ X Y : L, Subsingleton (X ⟶ Y))
    (F : M ⥤ L) : IsCocontinuousLinear k F :=
  ⟨⟨fun {_ _ _ _} => (h _ _).elim _ _⟩, ⟨fun {_ _} _ _ => (h _ _).elim _ _⟩,
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} _ =>
      ⟨{ desc := fun _ => 0
         fac := fun _ _ => (h _ _).elim _ _
         uniq := fun _ _ _ => (h _ _).elim _ _ }⟩⟩⟩⟩⟩

/-- Every functor of two variables into a preadditive category in which any two parallel
morphisms are equal is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_of_subsingleton_hom (h : ∀ X Y : L, Subsingleton (X ⟶ Y))
    (T : M ⥤ N ⥤ L) : IsCocontinuousBilinear k T :=
  ⟨fun X => isCocontinuousLinear_of_subsingleton_hom h (T.obj X),
    fun Y => isCocontinuousLinear_of_subsingleton_hom h (T.flip.obj Y)⟩

/-- In a monoidal preadditive category whose unit object is zero, every object is zero. -/
theorem isZero_of_isZero_tensorUnit {A : Type*} [Category A] [Preadditive A]
    [MonoidalCategory A] [MonoidalPreadditive A] (h : IsZero (𝟙_ A)) (X : A) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 (X ⊗ 𝟙_ A) = 0 := by
    rw [← MonoidalCategory.whiskerLeft_id, (IsZero.iff_id_eq_zero _).1 h,
      MonoidalPreadditive.whiskerLeft_zero]
  calc 𝟙 X = (ρ_ X).inv ≫ 𝟙 (X ⊗ 𝟙_ A) ≫ (ρ_ X).hom := by simp
    _ = 0 := by rw [h1, zero_comp, comp_zero]

/-- An additive functor out of a preadditive category in which any two parallel morphisms
are equal takes zero objects as values. -/
theorem isZero_of_additive_of_subsingleton_hom (h : ∀ X Y : L, Subsingleton (X ⟶ Y))
    (G : L ⥤ M) (hG : G.Additive) (X : L) : IsZero (G.obj X) := by
  rw [IsZero.iff_id_eq_zero, ← G.map_id, (h X X).elim (𝟙 X) 0, G.map_zero]

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [MonoidalRightAction C M]
  [MonoidalLeftAction C N]

/-- The constant functor of two variables at an object `Z` of a category in which any two
parallel morphisms are equal, as a balanced functor: the balancing is the identity of
`Z`. -/
def constBalancedFunctor (h : ∀ X Y : L, Subsingleton (X ⟶ Y)) (Z : L) :
    TensorCat.BalancedFunctor k C M N L where
  functor := (Functor.const M).obj ((Functor.const N).obj Z)
  isRightExactBilinear := (isCocontinuousBilinear_of_subsingleton_hom h _).isRightExactBilinear
  balancing _ _ _ := Iso.refl Z
  balancing_naturality _ _ _ := (h _ _).elim _ _
  pentagon _ _ _ _ := (h _ _).elim _ _
  triangle _ _ := (h _ _).elim _ _

end Linear

end PrTensorLemmas

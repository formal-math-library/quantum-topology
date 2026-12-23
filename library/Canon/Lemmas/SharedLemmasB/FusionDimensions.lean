/-
The dimension of a fusion category through traces and through its one-object 2-category.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjAdjoint
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SquaredNormValues
import Canon.Lemmas.TensorCat.UnitEndTrace.Basic
import Canon.TensorCat.CategoricalDim

/-!
# The dimension of a fusion category

Every simple object of a fusion category `C` has a squared norm, and the dimension of `C` adds these
up. The library has it in four settings: for fusion categories (`TensorCat.globalDim`), for
multifusion categories, whose unit object may decompose (`TensorCat.categoricalDim`), for semisimple
spherical categories (`CategoryTheory.IsAdditiveSpherical.categoryDim`), and for the categories of
1-morphisms of a presemisimple 2-category (`CategoryTheory.Bicategory.homDim`). On a fusion category
they all agree; for the last one, `C` is the category of 1-morphisms of a bicategory with one
object.

## Main results

* `SharedLemmasB.FusionDimensions.categoricalDim_eq_globalDim`: over any field.
* `SharedLemmasB.FusionDimensions.categoryDim_eq_categoricalDim`: for spherical fusion categories over
  an algebraically closed field.
* `SharedLemmasB.FusionDimensions.homDim_eq_globalDim`: for the one-object 2-category of a fusion
  category over an algebraically closed field.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB.FusionDimensions

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- In a fusion category the squared norm for multifusion categories is the squared norm. -/
theorem multifusionSquaredNorm_eq (X : C) [Simple X] :
    multifusionSquaredNorm k X = squaredNorm k X := by
  have hu := IsFusion.unit_end (k := k) (C := C)
  unfold multifusionSquaredNorm squaredNorm
  refine dite_range_eq_singleton_congr fun ψ => ?_
  unfold multifusionSquaredNormOf squaredNormOf
  rw [trace_rightComp_of_bijective_algebraMap k hu, trace_rightComp_of_bijective_algebraMap k hu,
    quantumTrace_rightAdjointMate]
  rfl

variable (C) in
/-- **Fusion and multifusion categories**: the categorical dimension of a fusion category is its
global dimension. -/
theorem categoricalDim_eq_globalDim : categoricalDim k C = globalDim k C := by
  have h : {a : SimpleClass C | componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) a.out} = Set.univ :=
    Set.eq_univ_of_forall fun a => ⟨by simp, by simp⟩
  rw [globalDim_eq_finsum, categoricalDim, h, finsum_mem_univ]
  exact finsum_congr fun a => multifusionSquaredNorm_eq k a.out

variable (C) in
/-- **Spherical and multifusion categories**: over an algebraically closed field, the dimension that
a spherical fusion category has as a semisimple spherical category is its categorical dimension,
which does not use the spherical structure. -/
theorem categoryDim_eq_categoricalDim [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    [PivotalCategoryB C] [IsSpherical C] :
    haveI := IsAdditiveSpherical.of_isFusion k (C := C)
    IsAdditiveSpherical.categoryDim k C = categoricalDim k C := by
  have := IsAdditiveSpherical.of_isFusion k (C := C)
  rw [categoricalDim_eq_globalDim, globalDim_eq_categoryDim,
    IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass]

section Bicategory

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable [IsAlgClosed k]

/-- The squared norm of a simple object of a fusion category is its squared norm as a 1-morphism of
the one-object 2-category. -/
theorem squaredNorm_singleObj (X : C) [Simple X] :
    Bicategory.squaredNorm (C := MonoidalSingleObj C) k (A := MonoidalSingleObj.star C)
      (B := MonoidalSingleObj.star C) X = squaredNorm k X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu := IsFusion.unit_end (k := k) (C := C)
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hu
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  have hs : ∀ f : 𝟙_ C ⟶ 𝟙_ C, Bicategory.endScalar (C := MonoidalSingleObj C) k
      (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C) (g := 𝟙_ C) f =
      TensorCat.endScalar k f := fun f => by
    obtain ⟨c, rfl⟩ := exists_smul_id_eq hu f
    rw [TensorCat.endScalar_smul_id k h0]
    exact Bicategory.endScalar_smul_id (C := MonoidalSingleObj C) k h0 c
  rw [Bicategory.squaredNorm_eq_squaredNormWith (C := MonoidalSingleObj C) k
    (MonoidalSingleObj.whiskerLeft_smul C k) (MonoidalSingleObj.smul_whiskerRight C k)
    (MonoidalSingleObj.adjunctionOfExactPairing X (Xᘁ : C))
    (MonoidalSingleObj.adjunctionOfExactPairing (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ψ
    fun φ => ⟨_, (isSplit_of_simple k X).eq_smul φ⟩, squaredNorm_eq_squaredNormOf k X ψ]
  exact congrArg₂ (· * ·) (hs _) (hs _)

/-- **Fusion categories and 2-categories**: the global dimension of a fusion category over an
algebraically closed field is the dimension of the category of 1-morphisms of its one-object
2-category. -/
theorem homDim_eq_globalDim (X Y : MonoidalSingleObj C) :
    Bicategory.homDim k X Y = globalDim k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [Bicategory.homDim_eq_sum (C := MonoidalSingleObj C) k
    (MonoidalSingleObj.whiskerLeft_smul C k) (MonoidalSingleObj.smul_whiskerRight C k)
    (A := X) (B := Y) (ι := SimpleClass C) (fun a => a.out)
    (fun a => SimpleClass.simple_out a) (fun _ _ h => SimpleClass.eq_of_nonempty_out_iso h)
    (fun g hg => ⟨@SimpleClass.mk _ _ _ g hg,
      ⟨(@SimpleClass.nonempty_out_mk_iso _ _ _ g hg).some.symm⟩⟩)
    fun a φ => ⟨_, (isSplit_of_simple k a.out).eq_smul φ⟩, globalDim_eq_finsum,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => squaredNorm_singleObj k a.out

end Bicategory

end SharedLemmasB.FusionDimensions

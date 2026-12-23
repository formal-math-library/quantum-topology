import Canon.Lemmas.TensorCat.FRS.ColumnRow
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The matrices plus a copy of the field

* `FGModuleCat.matPlusField`: the product of the rational `2 × 2` matrices and the rationals, with
  `fstColumn`, `fstRow`, `sndLineLeft`, `sndLineRight`, `selfLeft` some of its modules.
* `FGModuleCat.isIso_of_mono_of_surjective`: a surjective monomorphism is an isomorphism.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

namespace FGModuleCat

universe u

variable {k : Type u} [Field k]

/-- A surjective monomorphism of finite-dimensional vector spaces is an isomorphism. -/
theorem isIso_of_mono_of_surjective {X Y : FGModuleCat.{u} k} (f : X ⟶ Y) [Mono f]
    (h : Function.Surjective f.hom.hom) : IsIso f := by
  have hinj : Function.Injective f.hom.hom := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 : FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x) ≫ f =
        FGModuleCat.ofHom (0 : k →ₗ[k] X) ≫ f :=
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (by
        change f.hom.hom ((1 : k) • x) = f.hom.hom 0
        rw [one_smul, LinearMap.mem_ker.1 hx, map_zero])))
    have h1 := congrArg (fun g => g.hom.hom (1 : k)) ((cancel_mono f).1 h0)
    exact (one_smul k x).symm.trans h1
  exact (LinearEquiv.toFGModuleCatIso (LinearEquiv.ofBijective f.hom.hom ⟨hinj, h⟩)).isIso_hom

/-- The matrices plus a copy of the field. -/
abbrev matPlusField : FGModuleCat.{0} ℚ := of ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ)

/-- The product algebra as a monoid object. -/
abbrev matPlusFieldMonObj : MonObj matPlusField where
  one := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ)).one
  mul := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ)).mul
  one_mul := ObjectProperty.hom_ext _
    (ModuleCat.monObjOfAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ)).one_mul
  mul_one := ObjectProperty.hom_ext _
    (ModuleCat.monObjOfAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ)).mul_one
  mul_assoc := ObjectProperty.hom_ext _
    (ModuleCat.monObjOfAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ)).mul_assoc

attribute [local instance] matPlusFieldMonObj matrixFrobenius

/-- The line of rationals as an object. -/
abbrev lineObj : FGModuleCat.{0} ℚ := of ℚ ℚ

/-- The columns, acted on through the first factor. -/
def fstColumn : BimoduleStructure matPlusField (𝟙_ (FGModuleCat.{0} ℚ)) pairs where
  actLeft := ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift
    ((Matrix.mulVecBilin ℚ ℚ).comp (LinearMap.fst ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ))))
  actRight := (ρ_ pairs).hom
  one_actLeft := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun r v => by
    change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ) r).1.mulVec v = r • v
    rw [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.fst_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]))
  mul_actLeft := hom_ext₃ fun a b v =>
    (Matrix.mulVec_mulVec v (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).1
      (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from b).1).symm
  actRight_one := by simp
  actRight_mul := by rw [MonObj.mul_def]; monoidal
  actLeft_actRight := hom_ext₃ fun a v r => by
    change (r : ℚ) • (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).1.mulVec v =
      (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).1.mulVec ((r : ℚ) • v)
    rw [Matrix.mulVec_smul]

/-- The rows, acted on through the first factor. -/
def fstRow : BimoduleStructure (𝟙_ (FGModuleCat.{0} ℚ)) matPlusField pairs where
  actLeft := (λ_ pairs).hom
  actRight := ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift
    ((Matrix.vecMulBilin ℚ ℚ).compl₂ (LinearMap.fst ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ))))
  one_actLeft := by simp
  mul_actLeft := by rw [MonObj.mul_def]; monoidal
  actRight_one := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun v r => by
    change Matrix.vecMul v (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ) r).1 = r • v
    rw [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.fst_one, Matrix.vecMul_smul,
      Matrix.vecMul_one]))
  actRight_mul := hom_ext₃' fun v a b =>
    (Matrix.vecMul_vecMul v (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).1
      (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from b).1).symm
  actLeft_actRight := hom_ext₃ fun r v a => by
    change Matrix.vecMul ((r : ℚ) • v) (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).1 =
      (r : ℚ) • Matrix.vecMul v (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).1
    rw [Matrix.smul_vecMul]

/-- The line, acted on from the left through the second factor. -/
def sndLineLeft : BimoduleStructure matPlusField (𝟙_ (FGModuleCat.{0} ℚ)) lineObj where
  actLeft := ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift
    ((LinearMap.mul ℚ ℚ).comp (LinearMap.snd ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ))))
  actRight := (ρ_ lineObj).hom
  one_actLeft := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  mul_actLeft := hom_ext₃ fun a b v => _root_.mul_assoc
    (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).2 (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from b).2
    (show ℚ from v)
  actRight_one := by simp
  actRight_mul := by rw [MonObj.mul_def]; monoidal
  actLeft_actRight := hom_ext₃ fun a v r =>
    (mul_left_comm (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).2 (show ℚ from r)
      (show ℚ from v)).symm

/-- The line, acted on from the right through the second factor. -/
def sndLineRight : BimoduleStructure (𝟙_ (FGModuleCat.{0} ℚ)) matPlusField lineObj where
  actLeft := (λ_ lineObj).hom
  actRight := ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift
    ((LinearMap.mul ℚ ℚ).compl₂ (LinearMap.snd ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ))))
  one_actLeft := by simp
  mul_actLeft := by rw [MonObj.mul_def]; monoidal
  actRight_one := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun v r => by
    change (show ℚ from v) * (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ × ℚ) r).2 = r • (v : ℚ)
    simp [_root_.mul_comm]))
  actRight_mul := hom_ext₃' fun v a b =>
    (_root_.mul_assoc (show ℚ from v) (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).2
      (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from b).2).symm
  actLeft_actRight := hom_ext₃ fun r v a => _root_.mul_assoc
    (show ℚ from r) (show ℚ from v) (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).2

/-- The product algebra acting on itself from the left. -/
def selfLeft : BimoduleStructure matPlusField (𝟙_ (FGModuleCat.{0} ℚ)) matPlusField where
  actLeft := μ[matPlusField]
  actRight := (ρ_ matPlusField).hom
  one_actLeft := MonObj.one_mul _
  mul_actLeft := MonObj.mul_assoc _
  actRight_one := by simp
  actRight_mul := by rw [MonObj.mul_def]; monoidal
  actLeft_actRight := hom_ext₃ fun a b r =>
    (mul_smul_comm (show ℚ from r) (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a) b).symm

/-- The first coordinate vector in the columns. -/
def firstAxis : lineObj ⟶ pairs :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) (Pi.single 0 1))

/-- The first column of the first factor. -/
def firstColumn : matPlusField ⟶ pairs :=
  FGModuleCat.ofHom (((Matrix.mulVecBilin ℚ ℚ).flip (Pi.single 0 1)).comp
    (LinearMap.fst ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ))

end FGModuleCat

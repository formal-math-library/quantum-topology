import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Columns and rows as bimodules over the matrix algebra

* `FGModuleCat.columnBimodule`, `FGModuleCat.rowBimodule`: the two standard modules of the
  rational `2 × 2` matrices as bimodules over the matrices and the field.
* `FGModuleCat.outerHom`, `FGModuleCat.dotHom`: their pairings, with sections
  `FGModuleCat.splitHom` and `FGModuleCat.secHom`.
* `FGModuleCat.hom_ext₃`, `FGModuleCat.hom_ext₃'`: morphisms out of a triple tensor product agree
  when they agree on pure tensors.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

namespace FGModuleCat

universe u

variable {k : Type u} [Field k]

/-- Morphisms out of `(X ⊗ Y) ⊗ Z` agree when they agree on pure tensors. -/
theorem hom_ext₃ {X Y Z W : FGModuleCat.{u} k} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ (x : X) (y : Y) (z : Z),
      f.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = g.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) : f = g :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext_threefold h))

/-- Morphisms out of `X ⊗ (Y ⊗ Z)` agree when they agree on pure tensors. -/
theorem hom_ext₃' {X Y Z W : FGModuleCat.{u} k} {f g : X ⊗ (Y ⊗ Z) ⟶ W}
    (h : ∀ (x : X) (y : Y) (z : Z),
      f.hom.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = g.hom.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z))) : f = g := by
  rw [← cancel_epi (α_ X Y Z).hom]
  exact hom_ext₃ h

/-- The rational `2 × 2` matrices as an object. -/
abbrev mat : FGModuleCat.{0} ℚ := of ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The rational pairs as an object. -/
abbrev pairs : FGModuleCat.{0} ℚ := of ℚ (Fin 2 → ℚ)

attribute [local instance] matrixFrobenius

/-- The action of a matrix on columns. -/
def mulVecHom : mat ⊗ pairs ⟶ pairs :=
  ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift (Matrix.mulVecBilin ℚ ℚ)))

/-- The action of a matrix on rows. -/
def vecMulHom : pairs ⊗ mat ⟶ pairs :=
  ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift (Matrix.vecMulBilin ℚ ℚ)))

/-- The outer product of a column and a row. -/
def outerHom : (pairs ⊗ pairs : FGModuleCat ℚ) ⟶ mat :=
  ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ ℚ Matrix.vecMulVec
    (fun _ _ _ => Matrix.add_vecMulVec ..) (fun _ _ _ => Matrix.smul_vecMulVec ..)
    (fun _ _ _ => Matrix.vecMulVec_add ..) (fun _ _ _ => Matrix.vecMulVec_smul ..))))

theorem outerHom_tmul (x y : Fin 2 → ℚ) :
    outerHom.hom.hom (x ⊗ₜ[ℚ] y) = Matrix.vecMulVec x y :=
  rfl

/-- A matrix as the sum of its rows in their places. -/
def splitHom : mat ⟶ (pairs ⊗ pairs : FGModuleCat ℚ) :=
  ObjectProperty.homMk (ModuleCat.ofHom
    ({ toFun := fun E => ∑ i, (Pi.single i (1 : ℚ) : Fin 2 → ℚ) ⊗ₜ[ℚ]
          (show Matrix (Fin 2) (Fin 2) ℚ from E) i
       map_add' := fun E F => by
         simp only [show ∀ i, (E + F) i = E i + F i from fun _ => rfl, TensorProduct.tmul_add,
           Finset.sum_add_distrib]
       map_smul' := fun r E => by
         simp only [show ∀ i, (r • E) i = r • E i from fun _ => rfl, TensorProduct.tmul_smul,
           Finset.smul_sum, RingHom.id_apply] } :
      Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)))

/-- The dot product of a row and a column. -/
def dotHom : (pairs ⊗ pairs : FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) :=
  ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift (dotProductBilin ℚ ℚ)))

theorem dotHom_tmul (x y : Fin 2 → ℚ) : dotHom.hom.hom (x ⊗ₜ[ℚ] y) = dotProduct x y :=
  rfl

/-- The first basis row with the first basis column. -/
def secHom : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ (pairs ⊗ pairs : FGModuleCat ℚ) :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ
    (TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)) (Pi.single 0 1 ⊗ₜ Pi.single 0 1)))

/-- The columns, with the matrices acting from the left. -/
def columnBimodule : BimoduleStructure mat (𝟙_ (FGModuleCat.{0} ℚ)) pairs where
  actLeft := mulVecHom
  actRight := (ρ_ pairs).hom
  one_actLeft := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun r v => by
    change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) r).mulVec v = r • v
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]))
  mul_actLeft := hom_ext₃ fun a b v =>
    (Matrix.mulVec_mulVec v (show Matrix (Fin 2) (Fin 2) ℚ from a) b).symm
  actRight_one := by simp
  actRight_mul := by rw [MonObj.mul_def]; monoidal
  actLeft_actRight := hom_ext₃ fun a v r => by
    change (r : ℚ) • (show Matrix (Fin 2) (Fin 2) ℚ from a).mulVec v =
      (show Matrix (Fin 2) (Fin 2) ℚ from a).mulVec ((r : ℚ) • v)
    rw [Matrix.mulVec_smul]

/-- The rows, with the matrices acting from the right. -/
def rowBimodule : BimoduleStructure (𝟙_ (FGModuleCat.{0} ℚ)) mat pairs where
  actLeft := (λ_ pairs).hom
  actRight := vecMulHom
  one_actLeft := by simp
  mul_actLeft := by rw [MonObj.mul_def]; monoidal
  actRight_one := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun v r => by
    change Matrix.vecMul v (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) r) = r • v
    rw [Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one]))
  actRight_mul := hom_ext₃' fun v a b =>
    (Matrix.vecMul_vecMul v (show Matrix (Fin 2) (Fin 2) ℚ from a) b).symm
  actLeft_actRight := hom_ext₃ fun r v a => by
    change Matrix.vecMul ((r : ℚ) • v) (show Matrix (Fin 2) (Fin 2) ℚ from a) =
      (r : ℚ) • Matrix.vecMul v (show Matrix (Fin 2) (Fin 2) ℚ from a)
    rw [Matrix.smul_vecMul]

end FGModuleCat

import Canon.Lemmas.KazhdanWenzl.PointedExamples
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.VecFinrank
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# A category of graded lines and the category of vector spaces, as examples for braid closures

The pointed braided category `TensorCat.Pointed b` of a bicharacter `b` on an abelian group has
only scalars as morphisms.  The running example is the line of degree `1` for the bicharacter
`(m, n) ↦ 2 ^ (m * n)` on `ℤ` with values in `ℚ`, with the twist `n ↦ 2 ^ (n * n) * 3 ^ n`: its
twist is `6`, its dimension is `3`, the trace of its twist is `18`, the trace of the inverse of
its braiding with itself is `9 / 2`, and the trace of its double braiding with itself is `36`.
The generator of the braid group on two strands, acting on the second tensor power of the
direct sum of the family that consists of this line alone, has trace `18`, and its inverse has
trace `9 / 2`.

The category of finite-dimensional vector spaces over a field, with the trivial twist, is the
smallest modular category: it has one class of simple objects, that of the ground field, of
dimension one, and every braid acts trivially on the tensor powers of a line
(`ReshetikhinTuraev.rep_eq_one_of_braiding_eq_id`).
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.Pointed

section Line

/-- The unit `3` of `ℚ`. -/
def threeUnit : ℚˣ := Units.mk0 3 (by norm_num)

/-- The scalars `n ↦ 2 ^ (n * n) * 3 ^ n` of a twist of the pointed category of the
bicharacter `(m, n) ↦ 2 ^ (m * n)` on `ℤ`. -/
def lineTwistScalar (n : ℤ) : ℚˣ := TubaWenzl.twoUnit ^ (n * n) * threeUnit ^ n

/-- The scalars `lineTwistScalar` satisfy the equation of a twist. -/
theorem lineTwistScalar_add (m n : ℤ) :
    lineTwistScalar (m + n) = TubaWenzl.powBicharacter.toFun m n *
      TubaWenzl.powBicharacter.toFun n m * (lineTwistScalar m * lineTwistScalar n) := by
  simp only [lineTwistScalar, TubaWenzl.powBicharacter, zpow_add, add_mul, mul_add]
  rw [mul_comm n m]
  ac_rfl

/-- The twist with scalars `n ↦ 2 ^ (n * n) * 3 ^ n` of the pointed category of the
bicharacter `(m, n) ↦ 2 ^ (m * n)` on `ℤ`. -/
def lineTwist : 𝟭 (Pointed TubaWenzl.powBicharacter) ≅ 𝟭 (Pointed TubaWenzl.powBicharacter) :=
  autOfUnits lineTwistScalar

/-- The automorphism `lineTwist` is a twist. -/
theorem isTwist_lineTwist : IsTwist lineTwist :=
  (isTwist_autOfUnits_iff _).2 lineTwistScalar_add

/-- The family that consists of the line of degree `1` alone. -/
def lineFamily : Unit → Pointed TubaWenzl.powBicharacter := fun _ => TubaWenzl.line 1

/-- The twist of the line of degree `1` is `6`. -/
theorem twistScalar_lineTwist : twistScalar ℚ lineTwist (TubaWenzl.line 1) = 6 := by
  rw [lineTwist, twistScalar_autOfUnits]
  simp [lineTwistScalar, TubaWenzl.line, TubaWenzl.twoUnit, threeUnit]
  norm_num

/-- The dimension of the line of degree `1` is `3`. -/
theorem ribbonScalarDim_lineTwist : ribbonScalarDim ℚ lineTwist (TubaWenzl.line 1) = 3 := by
  rw [lineTwist, ribbonScalarDim_autOfUnits]
  simp [lineTwistScalar, TubaWenzl.line, TubaWenzl.twoUnit, threeUnit, TubaWenzl.powBicharacter]
  norm_num

/-- In the example, the trace of the double braiding of the line of degree `1` with itself
is `36`. -/
theorem endScalar_sPairing_lineTwist :
    endScalar ℚ (sPairing lineTwist (TubaWenzl.line 1) (TubaWenzl.line 1)) = 36 := by
  rw [endScalar_eq_scalar, scalar_sPairing, lineTwist, scalar_autOfUnits_hom_app, deg_tensorObj]
  simp [lineTwistScalar, TubaWenzl.line, TubaWenzl.twoUnit, threeUnit, TubaWenzl.powBicharacter]
  norm_num

/-- In the example, the trace of the twist of the line of degree `1` is `18 = 6 * 3`. -/
theorem endScalar_ribbonTrace_lineTwist :
    endScalar ℚ (ribbonTrace lineTwist (lineTwist.hom.app (TubaWenzl.line 1))) = 18 := by
  rw [endScalar_eq_scalar, scalar_ribbonTrace (x := TubaWenzl.line 1), lineTwist,
    scalar_autOfUnits_hom_app]
  simp [lineTwistScalar, TubaWenzl.line, TubaWenzl.twoUnit, threeUnit, TubaWenzl.powBicharacter]
  norm_num

/-- In the example, the trace of the inverse of the braiding of the line of degree `1` with
itself is `9 / 2`. -/
theorem endScalar_ribbonTrace_braiding_inv_line :
    endScalar ℚ (ribbonTrace lineTwist (β_ (TubaWenzl.line 1) (TubaWenzl.line 1)).inv) =
      9 / 2 := by
  rw [endScalar_eq_scalar, scalar_ribbonTrace, lineTwist, scalar_autOfUnits_hom_app,
    scalar_braiding_inv, deg_tensorObj]
  simp [lineTwistScalar, TubaWenzl.line, TubaWenzl.twoUnit, threeUnit, TubaWenzl.powBicharacter]
  norm_num

/-- In the example, the generator of the braid group on two strands, cut down to the line, has
trace `18`. -/
theorem endScalar_ribbonTrace_cut_rep_σ_line :
    endScalar ℚ (ribbonTrace lineTwist
      (((biproduct.π lineFamily () ≫ biproduct.ι lineFamily ()) ⊗ₘ
          ((biproduct.π lineFamily () ≫ biproduct.ι lineFamily ()) ⊗ₘ
            𝟙 (𝟙_ (Pointed TubaWenzl.powBicharacter)))) ≫
        (BraidRep.rep (⨁ lineFamily) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom)) = 18 := by
  rw [ribbonTrace_cut_rep_σ lineTwist lineFamily isTwist_lineTwist]
  exact endScalar_ribbonTrace_lineTwist

/-- In the example, the inverse of the generator of the braid group on two strands, cut down to
the line, has trace `9 / 2`. -/
theorem endScalar_ribbonTrace_cut_rep_σ_inv_line :
    endScalar ℚ (ribbonTrace lineTwist
      (((biproduct.π lineFamily () ≫ biproduct.ι lineFamily ()) ⊗ₘ
          ((biproduct.π lineFamily () ≫ biproduct.ι lineFamily ()) ⊗ₘ
            𝟙 (𝟙_ (Pointed TubaWenzl.powBicharacter)))) ≫
        (BraidRep.rep (⨁ lineFamily) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom)) =
      9 / 2 := by
  rw [ribbonTrace_cut_rep_σ_inv lineTwist lineFamily]
  exact endScalar_ribbonTrace_braiding_inv_line

/-- In the example, the inverse of the action of the generator of the braid group on two
strands, cut down to the line, has trace `9 / 2`. -/
theorem endScalar_ribbonTrace_cut_rep_σ_line_inv :
    endScalar ℚ (ribbonTrace lineTwist
      (((biproduct.π lineFamily () ≫ biproduct.ι lineFamily ()) ⊗ₘ
          ((biproduct.π lineFamily () ≫ biproduct.ι lineFamily ()) ⊗ₘ
            𝟙 (𝟙_ (Pointed TubaWenzl.powBicharacter)))) ≫
        (BraidRep.rep (⨁ lineFamily) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).inv)) =
      9 / 2 := by
  have h : (BraidRep.rep (⨁ lineFamily) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).inv =
      (BraidRep.rep (⨁ lineFamily) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom := by
    rw [map_inv]
    rfl
  rw [h]
  exact endScalar_ribbonTrace_cut_rep_σ_inv_line

end Line

end ReshetikhinTuraev

/-! ### Vector spaces -/

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat Module

section Trivial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If the braiding of `X` with itself is the identity, every generator of the braid group acts
as the identity on the tensor powers of `X`. -/
theorem gen_eq_one_of_braiding_eq_id {X : C} (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    ∀ (n : ℕ) (i : Fin n), BraidRep.gen X n i = 1
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      apply Iso.ext
      rw [BraidRep.gen_zero, BraidRep.braidFirst_hom, h]
      simp
      rfl
    | succ j =>
      rw [BraidRep.gen_succ, gen_eq_one_of_braiding_eq_id h n j]
      apply Iso.ext
      change X ◁ 𝟙 (BraidRep.tensorPow X (n + 1)) = 𝟙 (X ⊗ BraidRep.tensorPow X (n + 1))
      exact MonoidalCategory.whiskerLeft_id X _

/-- If the braiding of `X` with itself is the identity, every braid acts as the identity on the
tensor powers of `X`. -/
theorem rep_eq_one_of_braiding_eq_id {X : C} (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    ∀ (n : ℕ) (b : Braid.BraidGroup n), BraidRep.rep X n b = 1
  | 0, b => rfl
  | n + 1, b => by
    have : BraidRep.rep X (n + 1) = 1 := by
      apply Braid.BraidGroup.hom_ext
      intro i
      rw [BraidRep.rep_σ X n i, gen_eq_one_of_braiding_eq_id h n i]
      rfl
    rw [this]
    rfl

end Trivial

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces with the trivial twist form a modular category: a fusion
category with one class of simple objects and S-matrix `(1)`. -/
theorem isModular_fgModuleCat_refl : IsModular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) := by
  classical
  let _ := fgModuleCatSimpleClassUnique k
  refine ⟨⟨fgModuleCat_isFusion, isRibbon_refl_of_symmetric⟩, inferInstance, ?_⟩
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_unique, sMatrix,
    fgModuleCat_endScalar_sPairing_refl, fgModuleCat_finrank_simpleClass_out]
  simp

/-- The dimension of the category of finite-dimensional vector spaces with the trivial twist,
the sum of the squares of the dimensions of its simple objects, is `1`. -/
theorem premodularDim_fgModuleCat_refl :
    premodularDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  let _ := fgModuleCatSimpleClassUnique k
  rw [premodularDim, if_pos (isModular_fgModuleCat_refl k).1, premodularDimAux, finsum_unique,
    ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_finrank_simpleClass_out]
  simp

/-- The braiding of a one-dimensional vector space with itself is the identity. -/
theorem fgModuleCat_braiding_eq_id (X : FGModuleCat.{u} k) (h : finrank k X = 1) :
    (β_ X X).hom = 𝟙 (X ⊗ X) := by
  obtain ⟨e, he⟩ := finrank_eq_one_iff'.1 h
  have key : (TensorProduct.comm k X X).toLinearMap = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    obtain ⟨a, rfl⟩ := he.2 x
    obtain ⟨b, rfl⟩ := he.2 y
    simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  rw [fgModuleCat_braiding_hom_hom, key]
  rfl

/-- The dimension of a tensor power of a finite-dimensional vector space. -/
theorem fgModuleCat_finrank_tensorPow (X : FGModuleCat.{u} k) :
    ∀ n : ℕ, finrank k ↥(BraidRep.tensorPow X n) = finrank k X ^ n
  | 0 => by
    rw [pow_zero]
    exact fgModuleCat_finrank_tensorUnit
  | n + 1 => by
    change finrank k ↥(X ⊗ BraidRep.tensorPow X n) = _
    rw [fgModuleCat_finrank_tensorObj, fgModuleCat_finrank_tensorPow X n, pow_succ, mul_comm]

variable [HasBiproduct fun a : SimpleClass (FGModuleCat.{u} k) => a.out]

/-- The direct sum of the chosen simple finite-dimensional vector spaces, one for each class,
has dimension one: there is one class, that of the ground field. -/
theorem fgModuleCat_finrank_biproduct_simpleClass :
    finrank k ↥(⨁ fun a : SimpleClass (FGModuleCat.{u} k) => a.out) = 1 := by
  have := fgModuleCatSimpleClassUnique k
  rw [← fgModuleCat_finrank_simpleClass_out k default]
  exact (fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1
    ⟨biproductUniqueIso fun a : SimpleClass (FGModuleCat.{u} k) => a.out⟩

end Vec

end ReshetikhinTuraev

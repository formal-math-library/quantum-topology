/-
The modular data of a modular category: the T-matrix of the twists, the S-matrix with a dual in
its first index, and the homomorphism that they determine.
-/
import Canon.TensorCat.ModularRep
import Canon.Lemmas.ModularData.ProjectiveRep
import Canon.Lemmas.ModularGroup.ConjDiag
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularRelations

/-!
# The T-matrix of the twists and the S-matrix with a dual

`TensorCat.twistMatrix k θ` is the diagonal matrix of the twists and `TensorCat.dualSMatrix k θ`
the matrix `(s_{a^*, b})`.  This file proves their first properties and that, in a modular
category over an algebraically closed field, they satisfy the relations of the modular group up
to scalars, so that exactly one homomorphism from `SL(2, ℤ)` to the projective general linear
group sends `S` and `T` to their classes.

* `TensorCat.twistMatrix_pow_eq_one_iff`: the order of the T-matrix.
* `TensorCat.dualSMatrix_apply_eq_sMatrix`: the entry `(a, b)` of `dualSMatrix` is the entry
  `(a^*, b)` of the S-matrix.
* `TensorCat.IsRibbon.dualSMatrix_symm`, `TensorCat.dualSMatrix_unit_left`: symmetry, and the
  row of the unit class.
* `TensorCat.IsModular.dualSMatrix_mul_twistMatrix_pow_three`,
  `TensorCat.IsModular.dualSMatrix_pow_four`: the relations `(S' T)³ = τ⁺ S'²` and
  `S'⁴ = dim(C)²`.
* `TensorCat.IsModular.dualSMatrix_sq`: `S'² = dim(C) E` for the matrix `E` of the duality.
* `TensorCat.IsModular.existsUnique_projRep_dualSMatrix_twistMatrix`: existence and uniqueness
  of the homomorphism with `S ↦ [S']`, `T ↦ [T]`.
* `TensorCat.eq_comp_conjDiag_of_map_S_of_map_T`: the pair of EGNO gives the composite with
  conjugation by `!![1, 0; 0, -1]`.
* `TensorCat.IsPremodular.orderOf_mk_eq_orderOf_twistMatrix`: the class of the T-matrix has the
  order of the T-matrix.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-! ### The T-matrix of the twists -/

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] in
/-- The diagonal entry of the T-matrix at a class is the twist of its chosen representative. -/
theorem twistMatrix_apply_self (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) :
    twistMatrix k θ a a = twistScalar k θ a.out :=
  Matrix.diagonal_apply_eq _ _

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] in
/-- The entries of the T-matrix off the diagonal vanish. -/
theorem twistMatrix_apply_ne (θ : 𝟭 C ≅ 𝟭 C) {a b : SimpleClass C} (h : a ≠ b) :
    twistMatrix k θ a b = 0 :=
  Matrix.diagonal_apply_ne _ h

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The powers of the T-matrix are the diagonal matrices of the powers of the twists. -/
theorem twistMatrix_pow (θ : 𝟭 C ≅ 𝟭 C) (n : ℕ) :
    twistMatrix k θ ^ n = Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out ^ n :=
  Matrix.diagonal_pow _ n

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] in
/-- The T-matrix of EGNO, with the inverses of the twists on the diagonal, is the entrywise
inverse of the T-matrix of the twists. -/
theorem tMatrix_eq_map_twistMatrix (θ : 𝟭 C ≅ 𝟭 C) :
    tMatrix k θ = (twistMatrix k θ).map fun x => x⁻¹ := by
  rw [tMatrix, twistMatrix, Matrix.diagonal_map _root_.inv_zero]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- When no twist vanishes, the T-matrix of the twists and the T-matrix of EGNO are inverse to
each other. -/
theorem twistMatrix_mul_tMatrix (θ : 𝟭 C ≅ 𝟭 C)
    (hθ0 : ∀ a : SimpleClass C, twistScalar k θ a.out ≠ 0) :
    twistMatrix k θ * tMatrix k θ = 1 :=
  ModularData.diagonal_mul_diagonal_inv hθ0

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The order of the T-matrix of the twists is the least common multiple of the orders of the
twists: a power of it is the identity exactly when every twist has that power equal to `1`. -/
theorem twistMatrix_pow_eq_one_iff (θ : 𝟭 C ≅ 𝟭 C) (n : ℕ) :
    twistMatrix k θ ^ n = 1 ↔ ∀ a : SimpleClass C, twistScalar k θ a.out ^ n = 1 := by
  rw [twistMatrix_pow, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]

/-! ### The S-matrix with a dual in its first index -/

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- The entry of `dualSMatrix` at the classes of `a` and `b` is the scalar of the trace of the
double braiding of the right dual of the representative of `a` with the representative of
`b`. -/
theorem dualSMatrix_apply (θ : 𝟭 C ≅ 𝟭 C) (a b : SimpleClass C) :
    dualSMatrix k θ a b = endScalar k (sPairing θ (a.out)ᘁ b.out) :=
  rfl

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- The entry `s_{a^*, b}`, computed on the dual of the representative of `a`, is the entry of
the S-matrix at the dual class of `a` and `b`. -/
theorem endScalar_sPairing_rightDual_out [IsMultifusion k C] (θ : 𝟭 C ≅ 𝟭 C)
    (a b : SimpleClass C) :
    endScalar k (sPairing θ (a.out)ᘁ b.out) = sMatrix k θ (SimpleClass.dual k a) b := by
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k a ((a.out)ᘁ : C)
  unfold sMatrix
  rw [sPairing_congr θ e (Iso.refl b.out)]

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- In a multifusion category the entry of `dualSMatrix` at `(a, b)` is the entry of the
S-matrix at the dual class of `a` and `b`. -/
theorem dualSMatrix_apply_eq_sMatrix [IsMultifusion k C] (θ : 𝟭 C ≅ 𝟭 C)
    (a b : SimpleClass C) :
    dualSMatrix k θ a b = sMatrix k θ (SimpleClass.dual k a) b :=
  endScalar_sPairing_rightDual_out k θ a b

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- For a ribbon structure on a multifusion category the dual may be moved to the second
index: `s_{a^*, b} = s_{a, b^*}`. -/
theorem IsRibbon.dualSMatrix_apply_eq_sMatrix_dual_right [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) (a b : SimpleClass C) :
    dualSMatrix k θ a b = sMatrix k θ a (SimpleClass.dual k b) := by
  rw [dualSMatrix_apply_eq_sMatrix, ← h.sMatrix_dual_dual k a (SimpleClass.dual k b),
    SimpleClass.dual_dual k b]

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- For a ribbon structure on a multifusion category the matrix `(s_{a^*, b})` is symmetric. -/
theorem IsRibbon.dualSMatrix_symm [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (a b : SimpleClass C) : dualSMatrix k θ a b = dualSMatrix k θ b a := by
  rw [h.dualSMatrix_apply_eq_sMatrix_dual_right k a b, dualSMatrix_apply_eq_sMatrix, sMatrix_symm]

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- In a fusion category the row of the unit class of `(s_{a^*, b})` consists of the
dimensions. -/
theorem dualSMatrix_unit_left [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (b : SimpleClass C) :
    dualSMatrix k θ (SimpleClass.unit k C) b = ribbonScalarDim k θ b.out := by
  rw [dualSMatrix_apply_eq_sMatrix, SimpleClass.dual_unit, sMatrix_unit_left]

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- For a ribbon structure on a fusion category the column of the unit class of
`(s_{a^*, b})` consists of the dimensions. -/
theorem IsRibbon.dualSMatrix_unit_right [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (a : SimpleClass C) :
    dualSMatrix k θ a (SimpleClass.unit k C) = ribbonScalarDim k θ a.out := by
  rw [h.dualSMatrix_symm k, dualSMatrix_unit_left]

/-- In a multifusion category the matrix `(s_{a^*, b})` is the product of the matrix of the
duality of the classes with the S-matrix. -/
theorem dualSMatrix_eq_dualMatrix_mul [IsMultifusion k C] (θ : 𝟭 C ≅ 𝟭 C) :
    dualSMatrix k θ = ModularData.dualMatrix k (SimpleClass.dual k) * sMatrix k θ := by
  ext a b
  rw [ModularData.dualMatrix_mul_apply (SimpleClass.dual_involutive k),
    dualSMatrix_apply_eq_sMatrix]

/-- For a ribbon structure on a multifusion category the matrix `(s_{a^*, b})` is the product
of the S-matrix with the matrix of the duality of the classes. -/
theorem IsRibbon.dualSMatrix_eq_mul_dualMatrix [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) :
    dualSMatrix k θ = sMatrix k θ * ModularData.dualMatrix k (SimpleClass.dual k) := by
  ext a b
  rw [ModularData.mul_dualMatrix_apply, h.dualSMatrix_apply_eq_sMatrix_dual_right k]

/-- In a multifusion category the matrix `(s_{a^*, b})` is invertible exactly when the S-matrix
is: the two differ by the permutation matrix of the duality. -/
theorem isUnit_dualSMatrix_iff [IsMultifusion k C] (θ : 𝟭 C ≅ 𝟭 C) :
    IsUnit (dualSMatrix k θ) ↔ IsUnit (sMatrix k θ) := by
  have hE : IsUnit (ModularData.dualMatrix k (SimpleClass.dual k (C := C))) :=
    IsUnit.of_mul_eq_one _ (ModularData.dualMatrix_mul_self (SimpleClass.dual_involutive k))
  rw [dualSMatrix_eq_dualMatrix_mul]
  exact ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => hE.mul h⟩

section IsModular

variable [IsAlgClosed k]

/-- The first relation of the modular group for the pair of Rowell and Wang: in a modular
category over an algebraically closed field, `(S' T)³ = τ⁺ S'²`, where `S' = (s_{a^*, b})`, `T`
is the diagonal matrix of the twists and `τ⁺` the Gauss sum of the twists. -/
theorem IsModular.dualSMatrix_mul_twistMatrix_pow_three {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    (dualSMatrix k θ * twistMatrix k θ) ^ 3 = gaussSum k θ 1 • dualSMatrix k θ ^ 2 := by
  have := h.1.1
  have hr := h.1.2
  have hτ : gaussSum k θ 1 =
      ∑ a : SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out ^ 2 := by
    rw [IsPremodular.gaussSum_eq_sum k h.1]
    simp
  rw [hτ, hr.dualSMatrix_eq_mul_dualMatrix k, twistMatrix]
  exact ModularData.dualS_mul_twist_pow_three (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
    (hr.1.twistScalar_mul_twistScalar_mul_sMatrix k) (hr.twistScalar_dual_out k)
    (hr.1.twistScalar_unit_out k) (twistScalar_out_ne_zero k θ)

/-- The second relation of the modular group for the pair of Rowell and Wang: in a modular
category over an algebraically closed field, `S'⁴ = dim(C)²`, where `S' = (s_{a^*, b})` and
`dim(C)` is the sum of the squares of the dimensions of the simple objects. -/
theorem IsModular.dualSMatrix_pow_four {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    dualSMatrix k θ ^ 4 =
      premodularDim k θ ^ 2 • (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
  have := h.1.1
  have hr := h.1.2
  rw [IsPremodular.premodularDim_eq_sum k h.1, hr.dualSMatrix_eq_mul_dualMatrix k]
  exact ModularData.dualS_pow_four (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)

/-- In a modular category over an algebraically closed field the S-matrix times the matrix
`(s_{a^*, b})` is the scalar matrix of the dimension of the category. -/
theorem IsModular.sMatrix_mul_dualSMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    sMatrix k θ * dualSMatrix k θ =
      premodularDim k θ • (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
  have := h.1.1
  have hr := h.1.2
  have hEq : dualSMatrix k θ =
      Matrix.of fun a b : SimpleClass C => sMatrix k θ (SimpleClass.dual k a) b := by
    ext a b
    rw [Matrix.of_apply, dualSMatrix_apply_eq_sMatrix]
  rw [IsPremodular.premodularDim_eq_sum k h.1, hEq]
  exact ModularData.S_mul_dualS (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)

/-- In a modular category over an algebraically closed field the square of the matrix
`(s_{a^*, b})` is the matrix of the duality involution on the classes, the charge conjugation
matrix, times the dimension of the category. -/
theorem IsModular.dualSMatrix_sq [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    dualSMatrix k θ ^ 2 =
      premodularDim k θ • ModularData.dualMatrix k (SimpleClass.dual k (C := C)) := by
  calc dualSMatrix k θ ^ 2 = dualSMatrix k θ * dualSMatrix k θ := pow_two _
    _ = ModularData.dualMatrix k (SimpleClass.dual k) * sMatrix k θ * dualSMatrix k θ := by
      rw [← dualSMatrix_eq_dualMatrix_mul]
    _ = ModularData.dualMatrix k (SimpleClass.dual k) * (sMatrix k θ * dualSMatrix k θ) :=
      Matrix.mul_assoc _ _ _
    _ = _ := by rw [h.sMatrix_mul_dualSMatrix k, Matrix.mul_smul, Matrix.mul_one]

omit [IsAlgClosed k] in
/-- In a modular category the matrix `(s_{a^*, b})` is invertible. -/
theorem IsModular.isUnit_dualSMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    IsUnit (dualSMatrix k θ) := by
  have := h.1.1
  rw [isUnit_dualSMatrix_iff, Matrix.isUnit_iff_isUnit_det]
  exact h.isUnit_det_sMatrix k

/-- In a pre-modular category over an algebraically closed field the T-matrix of the twists is
invertible. -/
theorem IsPremodular.isUnit_twistMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    IsUnit (twistMatrix k θ) :=
  have := h.1
  IsUnit.of_mul_eq_one _ (twistMatrix_mul_tMatrix k θ (twistScalar_out_ne_zero k θ))

/-- In a modular category over an algebraically closed field the dimension of the category, the
sum of the squares of the dimensions of the simple objects, is invertible: its square is the
scalar of the fourth power of the invertible matrix `(s_{a^*, b})`. -/
theorem IsModular.isUnit_premodularDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    IsUnit (premodularDim k θ) := by
  have := h.1.1
  rw [isUnit_iff_ne_zero]
  intro h0
  have h4 := congrArg Matrix.det (h.dualSMatrix_pow_four k)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, h0, zero_pow two_ne_zero,
    zero_pow Fintype.card_ne_zero] at h4
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (h.isUnit_dualSMatrix k)).ne_zero
    (pow_eq_zero_iff (by norm_num) |>.mp h4)

/-- In a modular category over an algebraically closed field the Gauss sum of the twists is
invertible: its product with the Gauss sum of the inverse twists is the dimension of the
category. -/
theorem IsModular.isUnit_gaussSum_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    IsUnit (gaussSum k θ 1) := by
  rw [isUnit_iff_ne_zero]
  intro h0
  exact (h.isUnit_premodularDim k).ne_zero (by rw [← h.gaussSum_mul_gaussSum k, h0, zero_mul])

/-- **The projective representation of the modular group given by a modular category.**  In a
modular category over an algebraically closed field the matrix `S' = (s_{a^*, b})` and the
diagonal matrix `T` of the twists are invertible, and exactly one homomorphism from `SL(2, ℤ)`
to the projective general linear group sends `S = !![0, -1; 1, 0]` to the class of `S'` and
`T = !![1, 1; 0, 1]` to the class of `T`. -/
theorem IsModular.existsUnique_projRep_dualSMatrix_twistMatrix {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) :
    ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k, ∃ A B : GL (SimpleClass C) k,
      (A : Matrix (SimpleClass C) (SimpleClass C) k) = dualSMatrix k θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ ∧
      ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  have := h.1.1
  have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have hτ : gaussSum k θ 1 ≠ 0 := (h.isUnit_gaussSum_one k).ne_zero
  obtain ⟨A, B, hA, hB, ρ, ⟨hS, hT⟩, huniq⟩ := ModularGroup.exists_projLift_of_matrix
    (dualSMatrix k θ) (twistMatrix k θ) _ _ hτ (pow_ne_zero 2 hD) (h.1.isUnit_twistMatrix k)
    (h.dualSMatrix_mul_twistMatrix_pow_three k) (h.dualSMatrix_pow_four k)
  refine ⟨ρ, ⟨A, B, hA, hB, hS, hT⟩, ?_⟩
  rintro ρ' ⟨A', B', hA', hB', hS', hT'⟩
  have hAA : A' = A := Units.ext (hA'.trans hA.symm)
  have hBB : B' = B := Units.ext (hB'.trans hB.symm)
  exact huniq ρ' ⟨by rw [hS', hAA], by rw [hT', hBB]⟩

end IsModular

/-! ### Homomorphisms with the prescribed values on the generators -/

/-- **The pair of EGNO.**  If a homomorphism `ρ` sends `S` to the class of `(s_{a^*, b})` and
`T` to the class of the diagonal matrix of the twists, the S-matrix `(s_{a, b})` is inverse up
to a scalar to `(s_{a^*, b})` and no twist vanishes, then a homomorphism sending `S` to the
class of the S-matrix and `T` to the class of the diagonal matrix of the inverse twists is `ρ`
composed with conjugation by `!![1, 0; 0, -1]`. -/
theorem eq_comp_conjDiag_of_map_S_of_map_T (θ : 𝟭 C ≅ 𝟭 C)
    {ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k} {A B A' B' : GL (SimpleClass C) k}
    (hA : (A : Matrix (SimpleClass C) (SimpleClass C) k) = dualSMatrix k θ)
    (hB : (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ)
    (hS : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (hT : ρ ModularGroup.T = ProjGenLinGroup.mk B)
    (hA' : (A' : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ)
    (hB' : (B' : Matrix (SimpleClass C) (SimpleClass C) k) = tMatrix k θ) {c : k}
    (hAA : sMatrix k θ * dualSMatrix k θ =
      c • (1 : Matrix (SimpleClass C) (SimpleClass C) k))
    (hθ0 : ∀ x : SimpleClass C, twistScalar k θ x.out ≠ 0)
    {ρ' : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k}
    (hS' : ρ' ModularGroup.S = ProjGenLinGroup.mk A')
    (hT' : ρ' ModularGroup.T = ProjGenLinGroup.mk B') :
    ρ' = ρ.comp ModularGroup.conjDiag := by
  apply ModularGroup.monoidHom_ext
  · rw [hS', MonoidHom.comp_apply, ModularGroup.conjDiag_S, map_inv, hS]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    apply ModularData.mk_eq_one_of_coe_eq_smul_one (c := c)
    rw [Units.val_mul, hA', hA]
    exact hAA
  · rw [hT', MonoidHom.comp_apply, ModularGroup.conjDiag_T, map_inv, hT]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    apply ModularData.mk_eq_one_of_coe_eq_smul_one (c := 1)
    rw [Units.val_mul, hB', hB, tMatrix, one_smul]
    exact ModularData.diagonal_inv_mul_diagonal hθ0

/-- **The pair of EGNO defines a homomorphism.**  In a modular category over an algebraically
closed field exactly one homomorphism from `SL(2, ℤ)` to the projective general linear group
sends `S = !![0, -1; 1, 0]` to the class of the S-matrix `(s_{a, b})` and `T = !![1, 1; 0, 1]`
to the class of the diagonal matrix of the inverse twists: the homomorphism of the pair
`(s_{a^*, b})`, `diag (θ_a)` composed with conjugation by `!![1, 0; 0, -1]`. -/
theorem IsModular.existsUnique_projRep_sMatrix_tMatrix [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) :
    ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k, ∃ A B : GL (SimpleClass C) k,
      (A : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) k) = tMatrix k θ ∧
      ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  have := h.1.1
  obtain ⟨ρ, ⟨A, B, hA, hB, hS, hT⟩, -⟩ := h.existsUnique_projRep_dualSMatrix_twistMatrix k
  have hθ0 := twistScalar_out_ne_zero (C := C) k θ
  have hAA := h.sMatrix_mul_dualSMatrix k
  have hs : IsUnit (sMatrix k θ) := (Matrix.isUnit_iff_isUnit_det _).mpr (h.isUnit_det_sMatrix k)
  have hB' : ((B⁻¹ : GL (SimpleClass C) k) : Matrix (SimpleClass C) (SimpleClass C) k) =
      tMatrix k θ :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hB]; exact twistMatrix_mul_tMatrix k θ hθ0)
  have hS' : (ρ.comp ModularGroup.conjDiag) ModularGroup.S = ProjGenLinGroup.mk hs.unit := by
    rw [MonoidHom.comp_apply, ModularGroup.conjDiag_S, map_inv, hS]
    apply inv_eq_of_mul_eq_one_left
    rw [← map_mul]
    apply ModularData.mk_eq_one_of_coe_eq_smul_one (c := premodularDim k θ)
    rw [Units.val_mul, hs.unit_spec, hA]
    exact hAA
  have hT' : (ρ.comp ModularGroup.conjDiag) ModularGroup.T = ProjGenLinGroup.mk B⁻¹ := by
    rw [MonoidHom.comp_apply, ModularGroup.conjDiag_T, map_inv, hT, map_inv]
  refine ⟨ρ.comp ModularGroup.conjDiag, ⟨hs.unit, B⁻¹, hs.unit_spec, hB', hS', hT'⟩, ?_⟩
  rintro ρ' ⟨A', B', hA', hB'', hS'', hT''⟩
  exact eq_comp_conjDiag_of_map_S_of_map_T k θ hA hB hS hT hA' hB'' hAA hθ0 hS'' hT''

/-- **The pair without the dual and with the twists themselves.**  In a modular category over
an algebraically closed field, a homomorphism from `SL(2, ℤ)` to the projective general linear
group that sends `S` to the class of the S-matrix `(s_{a, b})` and `T` to the class of the
diagonal matrix of the twists exists only if every class of simple objects is its own dual:
`(s T)³` is a scalar matrix, while `s²` is a multiple of the matrix of the duality. -/
theorem IsModular.dual_eq_self_of_map_S_of_map_T [IsAlgClosed k] [IsMultifusion k C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k}
    {A B : GL (SimpleClass C) k}
    (hA : (A : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ)
    (hB : (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ)
    (hS : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (hT : ρ ModularGroup.T = ProjGenLinGroup.mk B) (a : SimpleClass C) :
    SimpleClass.dual k a = a := by
  have := h.1.1
  have hr := h.1.2
  obtain ⟨⟨c, hc⟩, -⟩ := ModularData.exists_smul_of_map_S_of_map_T ρ hS hT
  rw [hA, hB] at hc
  have hdual := SimpleClass.dual_involutive (C := C) k
  have hEE : ModularData.dualMatrix k (SimpleClass.dual k (C := C)) *
      ModularData.dualMatrix k (SimpleClass.dual k) = 1 := ModularData.dualMatrix_mul_self hdual
  have hsE : sMatrix k θ = dualSMatrix k θ * ModularData.dualMatrix k (SimpleClass.dual k) := by
    rw [hr.dualSMatrix_eq_mul_dualMatrix k, Matrix.mul_assoc, hEE, Matrix.mul_one]
  have hsE' : sMatrix k θ = ModularData.dualMatrix k (SimpleClass.dual k) * dualSMatrix k θ := by
    rw [dualSMatrix_eq_dualMatrix_mul, ← Matrix.mul_assoc, hEE, Matrix.one_mul]
  have hES : Commute (ModularData.dualMatrix k (SimpleClass.dual k (C := C)))
      (dualSMatrix k θ) := hsE'.symm.trans hsE
  have hET : Commute (ModularData.dualMatrix k (SimpleClass.dual k (C := C)))
      (twistMatrix k θ) :=
    ModularData.dualMatrix_comm_diagonal hdual (hr.twistScalar_dual_out k)
  have h3 : (sMatrix k θ * twistMatrix k θ) ^ 3 =
      (gaussSum k θ 1 * premodularDim k θ) •
        (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
    have hprod : sMatrix k θ * twistMatrix k θ =
        ModularData.dualMatrix k (SimpleClass.dual k) *
          (dualSMatrix k θ * twistMatrix k θ) := by
      rw [hsE', Matrix.mul_assoc]
    rw [hprod, (hES.mul_right hET).mul_pow, h.dualSMatrix_mul_twistMatrix_pow_three k,
      h.dualSMatrix_sq k, pow_succ, pow_two, hEE, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_smul, hEE, smul_smul]
  have h2 : sMatrix k θ ^ 2 =
      premodularDim k θ • ModularData.dualMatrix k (SimpleClass.dual k (C := C)) := by
    rw [hsE', hES.mul_pow, h.dualSMatrix_sq k, pow_two, hEE, Matrix.one_mul]
  rw [h3, h2, smul_smul] at hc
  have ha := congrFun (congrFun hc a) a
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, ModularData.dualMatrix_apply,
    smul_eq_mul, smul_eq_mul, mul_one] at ha
  by_contra hne
  rw [if_neg fun h' => hne h'.symm, mul_zero] at ha
  exact mul_ne_zero (h.isUnit_gaussSum_one k).ne_zero (h.isUnit_premodularDim k).ne_zero ha

/-- In a pre-modular category the class in the projective general linear group of an invertible
matrix equal to the T-matrix of the twists has the order of the T-matrix: a power of the
T-matrix is scalar only if it is the identity, the unit object having twist `1`. -/
theorem IsPremodular.orderOf_mk_eq_orderOf_twistMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    {B : GL (SimpleClass C) k}
    (hB : (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ) :
    orderOf (ProjGenLinGroup.mk B) = orderOf (twistMatrix k θ) := by
  have := h.1
  rw [orderOf_eq_orderOf_iff]
  intro m
  rw [← map_pow]
  constructor
  · intro hm
    obtain ⟨c, hc⟩ := ModularData.exists_coe_eq_smul_one_of_mk_eq_one hm
    rw [Units.val_pow_eq_pow_val, hB] at hc
    have hx : ∀ x : SimpleClass C, twistScalar k θ x.out ^ m = c := by
      intro x
      have := congrFun (congrFun hc x) x
      simpa [twistMatrix, Matrix.diagonal_pow] using this
    have hc1 : c = 1 := by
      rw [← hx (SimpleClass.unit k C), h.2.1.twistScalar_unit_out k, one_pow]
    rw [hc, hc1, one_smul]
  · intro hm
    apply ModularData.mk_eq_one_of_coe_eq_smul_one (c := 1)
    rw [Units.val_pow_eq_pow_val, hB, hm, one_smul]

end TensorCat

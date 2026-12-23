/-
A dominant family of tuples of matrices with affine characteristic polynomial of the relator.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.RankOneUpdate
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.WordValue
import Canon.Lemmas.Port.CharacterVariety.CharacterRigidity.Handles
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A family of tuples with affine characteristic polynomial of the relator

The pairs of the family are `X = L D L⁻¹` and `Y = U E T L⁻¹` with `L` lower and `U` upper
unitriangular, `D` and `T` diagonal and `E` the identity changed in the last column, and the other
matrices are free.  Every general tuple is conjugate to a member, and along the parameters of `E`
the characteristic polynomial of the product of the commutators is affine.

## Main results

* `LowDimensionalTopology.SUnKernel.coeff_charpoly_famRelator`: the affine formula.
* `LowDimensionalTopology.SUnKernel.isUnit_famMatrix`: its linear part is bijective at a cyclic parameter.
-/

open Matrix Polynomial Port.SurfaceWord Port.CharacterVariety.CharacterRigidity
open scoped commutatorElement

noncomputable section

namespace LowDimensionalTopology.SUnKernel

/-- The parameters of the family besides the last column of the upper triangular factor. -/
inductive FamilyVar (l p : ℕ) : Type
  | scale (i : Fin (l + 1))
  | torus (i : Fin (l + 1))
  | lower (i j : Fin (l + 1))
  | upper (i j : Fin (l + 1))
  | other (q : Fin p × Fin 2) (i j : Fin (l + 1))

variable {l p : ℕ} {R S : Type*} [CommRing R] [CommRing S] (v : FamilyVar l p → R)

/-- The lower unitriangular factor. -/
def lowerPart : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  Matrix.of fun i j => if i = j then 1 else if j < i then v (.lower i j) else 0

/-- The upper unitriangular factor, with last column that of the identity. -/
def upperPart : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  Matrix.of fun i j =>
    if i = j then 1 else if i < j ∧ j ≠ Fin.last l then v (.upper i j) else 0

/-- The last column, completed by a zero. -/
def lastCol (w : Fin l → R) : Fin (l + 1) → R :=
  Fin.snoc (α := fun _ => R) w 0

/-- The last unit vector. -/
def lastVec : Fin (l + 1) → R :=
  Pi.single (Fin.last l) 1

/-- The factor with the given last column. -/
def colPart (w : Fin l → R) : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  1 + vecMulVec (lastCol w) lastVec

/-- The matrix of the other handles. -/
def otherPart (q : Fin p × Fin 2) : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  Matrix.of fun i j => v (.other q i j)

/-- The first matrix of the family. -/
def famX : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  lowerPart v * diagonal (fun i => v (.scale i)) * (lowerPart v).adjugate

/-- The second matrix of the family. -/
def famY (w : Fin l → R) : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  upperPart v * colPart w * diagonal (fun i => v (.torus i)) * (lowerPart v).adjugate

/-- The member of the family at given parameters. -/
def familyTuple (w : Fin l → R) (q : Fin (p + 1) × Fin 2) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  Fin.cases (if q.2 = 0 then famX v else famY v w) (fun j => otherPart v (j, q.2)) q.1

/-- The matrix whose powers test cyclicity, as a polynomial in the parameters. -/
def cycBase : Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  upperPart v * (diagonal fun i => v (.scale i)).adjugate * (upperPart v).adjugate *
    (adjWord (otherPart v) (orientableWord p) * famX v)

/-- The determinant of the last rows of the powers of the test matrix. -/
def cycDet : R :=
  (Matrix.of fun (j : Fin (l + 1)) i => (cycBase v ^ (j : ℕ)) (Fin.last l) i).det

section Maps

variable (f : R →+* S)

/-- The lower factor commutes with maps of rings. -/
theorem map_lowerPart : (lowerPart v).map f = lowerPart (f ∘ v) := by
  ext i j; simp [lowerPart, apply_ite f]

/-- The upper factor commutes with maps of rings. -/
theorem map_upperPart : (upperPart v).map f = upperPart (f ∘ v) := by
  ext i j; simp [upperPart, apply_ite f]

/-- The last column commutes with maps of rings. -/
theorem map_lastCol (w : Fin l → R) : f ∘ lastCol w = lastCol (f ∘ w) := by
  funext i
  cases i using Fin.lastCases <;> simp [lastCol]

/-- The last unit vector commutes with maps of rings. -/
theorem map_lastVec : f ∘ (lastVec : Fin (l + 1) → R) = lastVec := by
  funext i
  simp [lastVec, Pi.single_apply, apply_ite f]

/-- The column factor commutes with maps of rings. -/
theorem map_colPart (w : Fin l → R) : (colPart w).map f = colPart (f ∘ w) := by
  rw [colPart, colPart, ← map_lastCol, ← map_lastVec f]
  ext i j
  simp [vecMulVec, Matrix.one_apply, apply_ite f]

/-- The first matrix commutes with maps of rings. -/
theorem map_famX : (famX v).map f = famX (f ∘ v) := by
  change f.mapMatrix _ = _
  simp only [famX, map_mul, RingHom.map_adjugate]
  simp [RingHom.mapMatrix_apply, map_lowerPart, diagonal_map]

/-- The second matrix commutes with maps of rings. -/
theorem map_famY (w : Fin l → R) : (famY v w).map f = famY (f ∘ v) (f ∘ w) := by
  change f.mapMatrix _ = _
  simp only [famY, map_mul, RingHom.map_adjugate]
  simp [RingHom.mapMatrix_apply, map_lowerPart, map_upperPart, map_colPart, diagonal_map]

/-- The family commutes with maps of rings. -/
theorem map_familyTuple (w : Fin l → R) (q : Fin (p + 1) × Fin 2) :
    (familyTuple v w q).map f = familyTuple (f ∘ v) (f ∘ w) q := by
  obtain ⟨i, b⟩ := q
  cases i using Fin.cases with
  | zero => fin_cases b <;> simp [familyTuple, map_famX, map_famY]
  | succ j => ext a c; simp [familyTuple, otherPart]

/-- The cyclicity determinant commutes with maps of rings. -/
theorem map_cycDet : f (cycDet v) = cycDet (f ∘ v) := by
  have hB : f.mapMatrix (cycBase v) = cycBase (f ∘ v) := by
    simp only [cycBase, map_mul, RingHom.map_adjugate]
    simp only [RingHom.mapMatrix_apply, map_upperPart, map_famX, map_adjWord,
      diagonal_map (map_zero f)]
    rfl
  rw [cycDet, cycDet, RingHom.map_det, ← hB]
  congr 1
  ext j i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact congrFun (congrFun (map_pow f.mapMatrix (cycBase v) j) (Fin.last l)) i

end Maps

/-- The lower factor has determinant one. -/
theorem det_lowerPart : (lowerPart v).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [lowerPart]
  · intro i j h
    simp only [OrderDual.toDual_lt_toDual] at h
    simp [lowerPart, h.ne, not_lt.2 h.le]

/-- The upper factor has determinant one. -/
theorem det_upperPart : (upperPart v).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [upperPart]
  · intro i j h
    simp only [id] at h
    simp [upperPart, h.ne', not_lt.2 h.le]

/-- The last column has last entry zero. -/
theorem lastVec_dotProduct_lastCol (w : Fin l → R) : lastVec ⬝ᵥ lastCol w = 0 := by
  simp [lastVec, lastCol, single_dotProduct]

/-- The column factor has determinant one. -/
theorem det_colPart (w : Fin l → R) : (colPart w).det = 1 := by
  rw [colPart, show vecMulVec (lastCol w) (lastVec : Fin (l + 1) → R) =
    replicateCol Unit (lastCol w) * replicateRow Unit lastVec from by
      ext i j; simp [vecMulVec, Matrix.mul_apply],
    det_one_add_replicateCol_mul_replicateRow, lastVec_dotProduct_lastCol, add_zero]

/-- The last row of the upper factor is that of the identity. -/
theorem lastVec_vecMul_upperPart : lastVec ᵥ* upperPart v = lastVec := by
  funext j
  simp [lastVec, upperPart, Pi.single_apply, eq_comm, (Fin.le_last j).not_gt]

/-- The last row of the inverse of the upper factor is that of the identity. -/
theorem lastVec_vecMul_adjugate_upperPart : lastVec ᵥ* (upperPart v).adjugate = lastVec := by
  conv_lhs => rw [← lastVec_vecMul_upperPart v]
  rw [vecMul_vecMul, mul_adjugate, det_upperPart, one_smul, vecMul_one]

section Field

variable {k : Type*} [Field k] (v : FamilyVar l p → k)

/-- The parameters at which the members of the family are invertible. -/
structure IsRegular : Prop where
  scale_ne : ∀ i, v (.scale i) ≠ 0
  torus_ne : ∀ i, v (.torus i) ≠ 0
  other_ne : ∀ q, (otherPart v q).det ≠ 0

variable {v}

/-- Regularity is kept by maps of fields. -/
theorem IsRegular.map {k' : Type*} [Field k'] (h : IsRegular v) (f : k →+* k') :
    IsRegular (f ∘ v) where
  scale_ne i := (map_ne_zero f).2 (h.scale_ne i)
  torus_ne i := (map_ne_zero f).2 (h.torus_ne i)
  other_ne q := by
    have : otherPart (f ∘ v) q = f.mapMatrix (otherPart v q) := by ext i j; simp [otherPart]
    rw [this, ← RingHom.map_det]
    exact (map_ne_zero f).2 (h.other_ne q)

/-- The members are invertible. -/
theorem IsRegular.det_familyTuple_ne_zero (h : IsRegular v) (w : Fin l → k)
    (q : Fin (p + 1) × Fin 2) : (familyTuple v w q).det ≠ 0 := by
  obtain ⟨i, b⟩ := q
  have hx : ∏ i, v (.scale i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h.scale_ne i
  have ht : ∏ i, v (.torus i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h.torus_ne i
  cases i using Fin.cases with
  | zero =>
    fin_cases b <;>
      simp [familyTuple, famX, famY, det_adjugate, det_lowerPart, det_upperPart, det_colPart, hx,
        ht]
  | succ j => simpa [familyTuple] using h.other_ne (j, b)

/-- The member of the family in the general linear group. -/
def famUnits (h : IsRegular v) (w : Fin l → k) (q : Fin (p + 1) × Fin 2) :
    GL (Fin (l + 1)) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (familyTuple v w q) (h.det_familyTuple_ne_zero w q)

/-- The matrices of the other handles in the general linear group. -/
def otherUnits (h : IsRegular v) (q : Fin p × Fin 2) : GL (Fin (l + 1)) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (otherPart v q) (h.other_ne q)

@[simp] theorem coe_famUnits (h : IsRegular v) (w : Fin l → k) (q : Fin (p + 1) × Fin 2) :
    (famUnits h w q : Matrix (Fin (l + 1)) (Fin (l + 1)) k) = familyTuple v w q := rfl

@[simp] theorem coe_otherUnits (h : IsRegular v) (q : Fin p × Fin 2) :
    (otherUnits h q : Matrix (Fin (l + 1)) (Fin (l + 1)) k) = otherPart v q := rfl

/-- The value of the relator of the handles at a member. -/
def famRelator (h : IsRegular v) (w : Fin l → k) : Matrix (Fin (l + 1)) (Fin (l + 1)) k :=
  (FreeGroup.lift (famUnits h w) (orientableWord (p + 1))).1

/-- The right factor `R X`, `R` the commutators of the other handles. -/
def famRight (h : IsRegular v) : Matrix (Fin (l + 1)) (Fin (l + 1)) k :=
  (FreeGroup.lift (otherUnits h) (orientableWord p)).1 * famX v

/-- The value of `U R X` at the column zero. -/
def famZero (h : IsRegular v) : Matrix (Fin (l + 1)) (Fin (l + 1)) k :=
  upperPart v * diagonal (fun i => (v (.scale i))⁻¹) * (upperPart v).adjugate * famRight h

variable (v) in
/-- The column of the rank one change. -/
def famShift (w : Fin l → k) : Fin (l + 1) → k :=
  upperPart v *ᵥ fun i =>
    ((v (.scale (Fin.last l)))⁻¹ - (v (.scale i))⁻¹) * lastCol w i

/-- The row of the rank one change. -/
def famRow (h : IsRegular v) : Fin (l + 1) → k :=
  lastVec ᵥ* famRight h

/-- The linear part of the middle coefficients of the characteristic polynomial. -/
def famMatrix (h : IsRegular v) : Matrix (Fin l) (Fin l) k :=
  Matrix.of fun j i =>
    (updateTerm (famZero h) (famRow h) (famShift v (Pi.single i 1))).coeff ((j : ℕ) + 1)

/-- The constant part of the middle coefficients of the characteristic polynomial. -/
def famConst (h : IsRegular v) : Fin l → k :=
  fun j => (famZero h).charpoly.coeff ((j : ℕ) + 1)

/-- Regular parameters have invertible scales: the inverse of the first matrix. -/
theorem famX_mul_inv (h : IsRegular v) :
    famX v * (lowerPart v * diagonal (fun i => (v (.scale i))⁻¹) * (lowerPart v).adjugate) =
      1 := by
  have h1 : (lowerPart v).adjugate * lowerPart v = 1 := by
    rw [adjugate_mul, det_lowerPart, one_smul]
  have h2 : lowerPart v * (lowerPart v).adjugate = 1 := by
    rw [mul_adjugate, det_lowerPart, one_smul]
  simp only [famX, mul_assoc]
  rw [← mul_assoc _ (lowerPart v), h1, one_mul, ← mul_assoc (diagonal fun i => v (.scale i)),
    diagonal_mul_diagonal]
  simp only [fun i => mul_inv_cancel₀ (h.scale_ne i), diagonal_one, one_mul, h2]

/-- The relator at a member has the characteristic polynomial of a rank one change. -/
theorem charpoly_famRelator (h : IsRegular v) (w : Fin l → k) :
    (famRelator h w).charpoly =
      (famZero h + vecMulVec (famShift v w) (famRow h)).charpoly := by
  set X := famUnits h w (0, 0)
  set Y := famUnits h w (0, 1)
  set Rr := FreeGroup.lift (otherUnits h) (orientableWord p)
  have hrel : FreeGroup.lift (famUnits h w) (orientableWord (p + 1)) =
      X * (Y * X⁻¹ * Y⁻¹) * Rr := by
    rw [orientableWord_succ, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [handleCommutator, map_commutatorElement, map_commutatorElement]
      simp only [FreeGroup.map.of, FreeGroup.lift_apply_of, commutatorElement_def, mul_assoc, X, Y]
    · refine DFunLike.congr_fun (f := (FreeGroup.lift (famUnits h w)).comp
        (FreeGroup.map (Prod.map Fin.succ id))) (g := FreeGroup.lift (otherUnits h))
        (FreeGroup.ext_hom _ _ fun q => ?_) _
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
      exact Units.ext (by ext a b; simp [familyTuple, otherPart])
  have h1 : (lowerPart v).adjugate * lowerPart v = 1 := by
    rw [adjugate_mul, det_lowerPart, one_smul]
  have h2 : (upperPart v).adjugate * upperPart v = 1 := by
    rw [adjugate_mul, det_upperPart, one_smul]
  have hXinv : ((X⁻¹ : GL (Fin (l + 1)) k) : Matrix (Fin (l + 1)) (Fin (l + 1)) k) =
      lowerPart v * diagonal (fun i => (v (.scale i))⁻¹) * (lowerPart v).adjugate := by
    have := congrArg (fun N => ((X⁻¹ : GL (Fin (l + 1)) k) :
      Matrix (Fin (l + 1)) (Fin (l + 1)) k) * N) (famX_mul_inv h)
    simp only [mul_one, ← mul_assoc] at this
    rw [show famX v = (X : Matrix (Fin (l + 1)) (Fin (l + 1)) k) from rfl, Units.inv_mul,
      one_mul] at this
    exact this.symm
  set δ : Fin (l + 1) → k :=
    fun i => ((v (.scale (Fin.last l)))⁻¹ - (v (.scale i))⁻¹) * lastCol w i
  set U := upperPart v * (diagonal (fun i => (v (.scale i))⁻¹) + vecMulVec δ lastVec) *
    (upperPart v).adjugate
  have hδ : lastVec ⬝ᵥ lastCol w = (0 : k) := lastVec_dotProduct_lastCol w
  have hU : ((Y * X⁻¹ * Y⁻¹ : GL (Fin (l + 1)) k) : Matrix (Fin (l + 1)) (Fin (l + 1)) k) = U := by
    have hmid : colPart w * diagonal (fun i => (v (.scale i))⁻¹) =
        (diagonal (fun i => (v (.scale i))⁻¹) + vecMulVec δ lastVec) * colPart w := by
      rw [colPart, add_mul, one_mul, mul_add, mul_one, add_mul, vecMulVec_mul_vecMulVec, hδ,
        zero_smul, vecMulVec_zero, add_zero, add_assoc]
      congr 1
      ext i j
      simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, vecMulVec_apply, δ, lastVec,
        Pi.single_apply]
      split_ifs with hj
      · subst hj; ring
      · ring
    have hYX : (Y : Matrix (Fin (l + 1)) (Fin (l + 1)) k) *
        ((X⁻¹ : GL (Fin (l + 1)) k) : Matrix (Fin (l + 1)) (Fin (l + 1)) k) =
          U * (Y : Matrix (Fin (l + 1)) (Fin (l + 1)) k) := by
      rw [hXinv, show (Y : Matrix (Fin (l + 1)) (Fin (l + 1)) k) = famY v w from rfl]
      simp only [famY, U, mul_assoc]
      rw [← mul_assoc _ (lowerPart v), h1, one_mul, ← mul_assoc _ (upperPart v), h2, one_mul,
        ← mul_assoc (_ + _) (colPart w), ← hmid, mul_assoc (colPart w),
        ← mul_assoc (diagonal fun i => v (.torus i)), diagonal_mul_diagonal,
        ← mul_assoc (diagonal fun i => (v (.scale i))⁻¹), diagonal_mul_diagonal]
      simp only [mul_comm (v (.torus _))]
    rw [Units.val_mul, Units.val_mul, hYX, mul_assoc, Units.mul_inv, mul_one]
  have hrel' : famRelator h w =
      (X : Matrix (Fin (l + 1)) (Fin (l + 1)) k) *
        (U * (Rr : Matrix (Fin (l + 1)) (Fin (l + 1)) k)) := by
    rw [famRelator, hrel, Units.val_mul, Units.val_mul, hU, mul_assoc]
  have hX : (X : Matrix (Fin (l + 1)) (Fin (l + 1)) k) = famX v := by
    simp only [X, coe_famUnits]
    simp [familyTuple]
  have hright : U * (Rr : Matrix (Fin (l + 1)) (Fin (l + 1)) k) * famX v = U * famRight h := by
    rw [famRight, mul_assoc]
  rw [hrel', charpoly_mul_comm, hX, hright]
  refine congrArg Matrix.charpoly ?_
  simp only [U, famZero, mul_add, add_mul]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, lastVec_vecMul_adjugate_upperPart,
    Matrix.vecMulVec_mul]
  rfl

/-- The middle coefficients of the characteristic polynomial of the relator are affine in the
last column. -/
theorem coeff_charpoly_famRelator (h : IsRegular v) (w : Fin l → k) (j : Fin l) :
    (famRelator h w).charpoly.coeff ((j : ℕ) + 1) = famConst h j - (famMatrix h *ᵥ w) j := by
  rw [charpoly_famRelator, charpoly_add_vecMulVec, coeff_sub, famConst]
  congr 1
  let L : (Fin l → k) →ₗ[k] k :=
    { toFun := fun w => (updateTerm (famZero h) (famRow h) (famShift v w)).coeff ((j : ℕ) + 1)
      map_add' := fun a b => by
        rw [← coeff_add, ← updateTerm_add]
        congr 2
        rw [famShift, famShift, famShift, ← mulVec_add]
        congr 1
        funext i
        cases i using Fin.lastCases <;> simp [lastCol, mul_add]
      map_smul' := fun a b => by
        rw [RingHom.id_apply, smul_eq_mul, ← coeff_C_mul, ← updateTerm_smul]
        congr 2
        rw [famShift, famShift, ← mulVec_smul]
        congr 1
        funext i
        cases i using Fin.lastCases <;> simp [lastCol]; ring }
  change L w = _
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  simp only [map_smul, mulVec, dotProduct, famMatrix, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The determinant of the relator at a member is one. -/
theorem det_famRelator (h : IsRegular v) (w : Fin l → k) : (famRelator h w).det = 1 := by
  have : ((Matrix.GeneralLinearGroup.det : GL (Fin (l + 1)) k →* kˣ).comp
      (FreeGroup.lift (famUnits h w))) (orientableWord (p + 1)) = 1 := by
    rw [orientableWord, map_list_prod]
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  exact congrArg Units.val this

/-- At a parameter where the test matrix is cyclic the linear part is invertible. -/
theorem isUnit_famMatrix (h : IsRegular v) (hcyc : cycDet v ≠ 0)
    (hd : ∀ i, i ≠ Fin.last l → v (.scale i) ≠ v (.scale (Fin.last l))) :
    IsUnit (famMatrix h).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hc : ∀ w : Fin l → k, (famRelator h w).charpoly.coeff 0 = (-1) ^ (l + 1) := fun w => by
    have := Matrix.det_eq_sign_charpoly_coeff (famRelator h w)
    rw [det_famRelator, Fintype.card_fin] at this
    have hsq : ((-1 : k) ^ (l + 1)) * (-1) ^ (l + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (famRelator h w).charpoly.coeff 0
        = ((-1 : k) ^ (l + 1) * (-1) ^ (l + 1)) * (famRelator h w).charpoly.coeff 0 := by
          rw [hsq, one_mul]
      _ = (-1) ^ (l + 1) := by rw [mul_assoc, ← this, mul_one]
  have hzero : famShift v (0 : Fin l → k) = 0 := by
    rw [famShift, ← mulVec_zero (upperPart v)]
    congr 1
    funext i
    cases i using Fin.lastCases <;> simp [lastCol]
  have hterm : updateTerm (famZero h) (famRow h) (famShift v w) = 0 := by
    have e := charpoly_famRelator h w
    rw [charpoly_add_vecMulVec] at e
    have e0 := charpoly_famRelator h 0
    rw [hzero, vecMulVec, show (Matrix.of fun i j => (0 : Fin (l + 1) → k) i * famRow h j) = 0 from
      by ext i j; simp, add_zero] at e0
    have hq : updateTerm (famZero h) (famRow h) (famShift v w) =
        (famRelator h 0).charpoly - (famRelator h w).charpoly := by
      rw [e0, e]; ring
    ext j
    rw [hq, coeff_sub, coeff_zero]
    rcases j with _ | j
    · rw [hc, hc, sub_self]
    rcases lt_or_ge j l with hj | hj
    · rw [coeff_charpoly_famRelator h 0 ⟨j, hj⟩, coeff_charpoly_famRelator h w ⟨j, hj⟩, hw,
        mulVec_zero, sub_self]
    · have hh : ∀ w, (famRelator h w).charpoly.coeff (j + 1) =
          if j = l then 1 else 0 := fun w => by
        have hdeg : (famRelator h w).charpoly.natDegree = l + 1 := by
          rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
        split_ifs with hjl
        · rw [show j + 1 = (famRelator h w).charpoly.natDegree by omega]
          exact (charpoly_monic _).coeff_natDegree
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hh, hh, sub_self]
  have hx := h.scale_ne
  set xl := v (.scale (Fin.last l))
  have hlastU : lastVec ᵥ* famZero h = xl⁻¹ • famRow h := by
    rw [famZero, famRow, ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul,
      lastVec_vecMul_upperPart, ← smul_vecMul]
    congr 1
    have : lastVec ᵥ* diagonal (fun i => (v (.scale i))⁻¹) =
        xl⁻¹ • (lastVec : Fin (l + 1) → k) := by
      funext i
      simp only [vecMul_diagonal, lastVec, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hi
      · subst hi; ring
      · ring
    rw [this, smul_vecMul, lastVec_vecMul_adjugate_upperPart]
  have hkry : ∀ j : ℕ, lastVec ⬝ᵥ ((famZero h) ^ j *ᵥ famShift v w) = 0 := by
    intro j
    rcases j with _ | j
    · rw [pow_zero, one_mulVec, famShift, dotProduct_mulVec, lastVec_vecMul_upperPart]
      simp [lastVec, single_dotProduct]
    · rw [pow_succ', ← mulVec_mulVec, dotProduct_mulVec, hlastU, smul_dotProduct,
        dotProduct_pow_mulVec_eq_zero hterm j, smul_zero]
  obtain ⟨c, hc0, hcB⟩ : ∃ c : k, c ≠ 0 ∧ cycBase v = c • famZero h := by
    obtain ⟨a, ha, e⟩ := exists_adjWord_eq_smul_units (otherUnits h) (orientableWord p)
    refine ⟨(∏ i, v (.scale i)) * a,
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hx i) ha, ?_⟩
    have hadj : (diagonal fun i => v (.scale i)).adjugate =
        (∏ i, v (.scale i)) • diagonal (fun i => (v (.scale i))⁻¹) := by
      rw [adjugate_diagonal, ← diagonal_smul]
      congr 1
      funext i
      rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        mul_assoc, mul_inv_cancel₀ (hx i), mul_one]
    simp only [coe_otherUnits] at e
    rw [cycBase, famZero, famRight, hadj, e]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm a]
  have hK : (Matrix.of fun (j : Fin (l + 1)) i => (cycBase v ^ (j : ℕ)) (Fin.last l) i) *ᵥ
      famShift v w = 0 := by
    funext j
    have hsel : ((cycBase v ^ (j : ℕ)) *ᵥ famShift v w) (Fin.last l) =
        lastVec ⬝ᵥ ((cycBase v ^ (j : ℕ)) *ᵥ famShift v w) := by
      simp [lastVec, single_dotProduct]
    refine Eq.trans ?_ (Eq.trans hsel ?_)
    · rfl
    · rw [hcB, smul_pow, smul_mulVec, dotProduct_smul, hkry, smul_zero]
      rfl
  have hs : famShift v w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hcyc hK
  have hd0 : (fun i => (xl⁻¹ - (v (.scale i))⁻¹) * lastCol w i) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := upperPart v) ?_ hs
    rw [det_upperPart]; exact one_ne_zero
  refine hw0 (funext fun i => ?_)
  have := congrFun hd0 i.castSucc
  simp only [lastCol, Fin.snoc_castSucc, Pi.zero_apply, mul_eq_zero, sub_eq_zero,
      _root_.inv_inj] at this
  exact this.resolve_left fun e => hd i.castSucc (Fin.castSucc_lt_last i).ne e.symm

/-- Maps of fields carry the relator of a member to that of the image member. -/
theorem map_famRelator {k' : Type*} [Field k'] (h : IsRegular v) (f : k →+* k') (w : Fin l → k) :
    (famRelator h w).map f = famRelator (h.map f) (f ∘ w) := by
  have : (Matrix.GeneralLinearGroup.map f).comp (FreeGroup.lift (famUnits h w)) =
      FreeGroup.lift (famUnits (h.map f) (f ∘ w)) :=
    FreeGroup.ext_hom _ _ fun q => Units.ext <| by
      simpa using map_familyTuple v f w q
  exact congrArg Units.val (DFunLike.congr_fun this (orientableWord (p + 1)))

/-- Maps of fields carry the linear part to that of the image parameter. -/
theorem map_famMatrix {k' : Type*} [Field k'] (h : IsRegular v) (f : k →+* k') :
    (famMatrix h).map f = famMatrix (h.map f) ∧ f ∘ famConst h = famConst (h.map f) := by
  have hR : (famRight h).map f = famRight (h.map f) := by
    have : (Matrix.GeneralLinearGroup.map f).comp (FreeGroup.lift (otherUnits h)) =
        FreeGroup.lift (otherUnits (h.map f)) :=
      FreeGroup.ext_hom _ _ fun q => Units.ext <| by ext a b; simp [otherPart]
    have h' := congrArg Units.val (DFunLike.congr_fun this (orientableWord p))
    rw [famRight, famRight, Matrix.map_mul, map_famX]
    congr 1
  have hZ : (famZero h).map f = famZero (h.map f) := by
    rw [famZero, famZero, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hR, map_upperPart,
      show ((upperPart v).adjugate).map f = (upperPart (f ∘ v)).adjugate from by
        rw [← map_upperPart]; exact RingHom.map_adjugate f (upperPart v)]
    simp [diagonal_map, Function.comp_def]
  have hrow : f ∘ famRow h = famRow (h.map f) := by
    funext i
    rw [Function.comp_apply, famRow, RingHom.map_vecMul, hR, map_lastVec]
    rfl
  have hsh : ∀ w, f ∘ famShift v w = famShift (f ∘ v) (f ∘ w) := fun w => by
    funext i
    rw [Function.comp_apply, famShift, RingHom.map_mulVec, map_upperPart, famShift]
    congr 2
    funext a
    simp [← map_lastCol f w]
  refine ⟨?_, funext fun j => ?_⟩
  · ext j i
    have e : f ∘ (Pi.single i 1 : Fin l → k) = Pi.single i 1 := by
      funext a; simp [Pi.single_apply, apply_ite f]
    simp only [Matrix.map_apply, famMatrix, Matrix.of_apply]
    rw [← coeff_map, map_updateTerm, hZ, hrow, hsh, e]
  · simp only [Function.comp_apply, famConst]
    rw [← coeff_map, ← charpoly_map, hZ]

end Field

end LowDimensionalTopology.SUnKernel

/-
The torsion of a complex of matrices in a basis adapted to the differential.
-/
import Canon.Lemmas.Algebra.Homology.ContractionTorsion
import Canon.Lemmas.Torsion.RaySinger
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The torsion of a complex in an adapted basis

A complex `D` of coordinate spaces with cocycles `Z` has an adapted basis `[D W | W | Z]` when
these columns form a basis.  It gives a contraction onto the span of `Z`, whose squared torsion
is the quotient of the Gram determinants of the basis in the even and in the odd degrees.  As the
torsion does not depend on the contraction, the Ray-Singer product of the corrected Laplacians
is the alternating product of these Gram determinants
(`Matrix.prod_det_laplacian_mul_prod_gram`).

* `Matrix.IsGradedContraction`: the equations of a contraction by matrices.
* `Matrix.IsGradedContraction.det_torsionMatrix_eq`: independence of the contraction.
* `Matrix.det_torsionMatrix_of_adapted`: the torsion in an adapted basis.
-/

noncomputable section

namespace Matrix

variable {R : Type*} [CommRing R] {ι κ μ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

section Degree

variable {deg : ι → ℕ} {deg' : μ → ℕ} {deg'' : ν → ℕ} {k l : ℕ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] [Fintype ν] [DecidableEq ν] in
/-- Degrees add under products. -/
theorem RaisesDeg.mul {A : Matrix ι μ R} {B : Matrix μ ν R} (hA : RaisesDeg deg deg' k A)
    (hB : RaisesDeg deg' deg'' l B) : RaisesDeg deg deg'' (k + l) (A * B) := by
  intro i j h
  rw [mul_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hA i a (left_ne_zero_of_mul ha)
  have h2 := hB a j (right_ne_zero_of_mul ha)
  omega

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- The transpose of a matrix of degree zero has degree zero. -/
theorem RaisesDeg.transpose_zero {A : Matrix ι μ R} (hA : RaisesDeg deg deg' 0 A) :
    RaisesDeg deg' deg 0 Aᵀ := fun j i h => (hA i j h).symm

/-- A graded matrix has degree zero. -/
theorem IsGraded.raisesDeg {A : Matrix ι ι R} (hA : IsGraded deg A) : RaisesDeg deg deg 0 A := by
  intro i j h
  have h' := congrFun (congrFun (hA (deg i)) i) j
  rw [indProj_mul_apply, mul_indProj_apply, if_pos rfl] at h'
  split_ifs at h' with h''
  · exact h''.symm
  · exact absurd h' h

/-- The inverse of a matrix of degree zero has degree zero. -/
theorem RaisesDeg.inverse {A : Matrix ι μ R} (hA : RaisesDeg deg deg' 0 A) {B : Matrix μ ι R}
    (hBA : B * A = 1) (hAB : A * B = 1) : RaisesDeg deg' deg 0 B := by
  intro j i h
  have h₁ : indProj R (fun x => deg x = deg i) * A = A * indProj R fun y => deg' y + 0 = deg i :=
    hA.indProj_mul (· = deg i)
  have h₂ : B * indProj R (fun x => deg x = deg i) =
      indProj R (fun y => deg' y + 0 = deg i) * B := by
    have := congrArg (fun M => B * M * B) h₁
    simp only [Matrix.mul_assoc, hAB, Matrix.mul_one] at this
    rw [this, ← Matrix.mul_assoc B A, hBA, Matrix.one_mul]
  have h' := congrFun (congrFun h₂ j) i
  rw [indProj, indProj, mul_diagonal, diagonal_mul, if_pos rfl, mul_one] at h'
  split_ifs at h' with h''
  · exact h''
  · exact absurd (h'.trans (zero_mul _)) h

omit [DecidableEq ι] in
/-- The Gram determinant is multiplicative when the right factor is square up to a bijection of
the indices. -/
theorem det_transpose_mul_self_mul (e : ν ≃ μ) (A : Matrix ι μ R) (B : Matrix μ ν R) :
    ((A * B)ᵀ * (A * B)).det = (Aᵀ * A).det * (Bᵀ * B).det := by
  have h : A * B = A.submatrix id e * B.submatrix e id := by
    rw [submatrix_mul_equiv, submatrix_id_id]
  have h' : Bᵀ * B = (B.submatrix e id)ᵀ * B.submatrix e id := by
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  rw [h, h', transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A.submatrix id e)ᵀ, det_mul,
    det_mul, det_mul, transpose_submatrix A, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    det_submatrix_equiv_self]
  ring

end Degree

section Contraction

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- Every block of the zero matrix is zero. -/
theorem toBlock_zero' (P : ι → Prop) (Q : μ → Prop) : (0 : Matrix ι μ R).toBlock P Q = 0 := rfl

variable {deg : ι → ℕ} {deg' : κ → ℕ}

/-- The equations of a special contraction by matrices of a graded complex `D` onto cocycles
`Z`. -/
structure IsGradedContraction (deg : ι → ℕ) (deg' : κ → ℕ) (D : Matrix ι ι R) (Z : Matrix ι κ R)
    (p : Matrix κ ι R) (h : Matrix ι ι R) : Prop where
  /-- The differential raises the degree by one. -/
  deg_diff : RaisesDeg deg deg 1 D
  /-- The inclusion keeps the degree. -/
  deg_incl : RaisesDeg deg deg' 0 Z
  /-- The projection keeps the degree. -/
  deg_proj : RaisesDeg deg' deg 0 p
  /-- The homotopy lowers the degree by one. -/
  deg_htpy : RaisesDeg deg deg 1 hᵀ
  /-- The differential squares to zero. -/
  diff_diff : D * D = 0
  /-- The inclusion goes to cocycles. -/
  diff_incl : D * Z = 0
  /-- The projection kills coboundaries. -/
  proj_diff : p * D = 0
  /-- The projection splits the inclusion. -/
  proj_incl : p * Z = 1
  /-- The homotopy. -/
  homotopy : D * h + h * D = 1 - Z * p
  /-- The homotopy vanishes on the cocycles of the small complex. -/
  htpy_incl : h * Z = 0
  /-- The image of the homotopy projects to zero. -/
  proj_htpy : p * h = 0
  /-- The homotopy squares to zero. -/
  htpy_htpy : h * h = 0

/-- The matrix of the torsion of a contraction, from the odd to the even part of the cone. -/
def torsionMatrix (deg : ι → ℕ) (deg' : κ → ℕ) (D h : Matrix ι ι R) (Z : Matrix ι κ R)
    (p : Matrix κ ι R) :
    Matrix ({i // Even (deg i)} ⊕ {j // ¬ Even (deg' j)})
      ({i // ¬ Even (deg i)} ⊕ {j // Even (deg' j)}) R :=
  fromBlocks ((D + h).toBlock _ _) (Z.toBlock _ _) (p.toBlock _ _) 0

/-- The vectors that vanish on the indices of degree at least `q`, among the indices with the
property `P`. -/
def degreeBelow (deg : ι → ℕ) (P : ι → Prop) (q : ℕ) : Submodule R ({i // P i} → R) where
  carrier := {x | ∀ i, q ≤ deg i.1 → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun c x hx i hi => by simp [hx i hi]

omit [DecidableEq ι] in
/-- The steps by degree form a degree filtration. -/
theorem isDegreeFiltration_degreeBelow (deg : ι → ℕ) (P : ι → Prop) :
    LinearMap.IsDegreeFiltration (degreeBelow (R := R) deg P) where
  mono _ _ hab _ hx i hi := hx i (hab.trans hi)
  bot := eq_bot_iff.2 fun x hx => funext fun i => hx i (Nat.zero_le _)
  top := ⟨Finset.univ.sup deg + 1, eq_top_iff.2 fun x _ i hi => by
    have := Finset.le_sup (f := deg) (Finset.mem_univ i.1)
    omega⟩

variable {deg'' : μ → ℕ}

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- A matrix that shifts degrees moves the steps of the filtration. -/
theorem toBlock_mulVec_mem_degreeBelow {A : Matrix μ ι R} {P : ι → Prop} [DecidablePred P]
    {Q : μ → Prop} (a b : ℕ) (hA : ∀ i j, A i j ≠ 0 → deg'' i + a = deg j + b) {q r : ℕ}
    (hqr : q + b ≤ r + a) {x : {j // P j} → R} (hx : x ∈ degreeBelow (R := R) deg P q) :
    (A.toBlock Q P).mulVecLin x ∈ degreeBelow (R := R) deg'' Q r := by
  intro i hi
  rw [mulVecLin_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : A i.1 j.1 = 0
  · simp [toBlock_apply, h]
  · rw [hx j (by have := hA _ _ h; omega), mul_zero]

namespace IsGradedContraction

variable {D h : Matrix ι ι R} {Z : Matrix ι κ R} {p : Matrix κ ι R}

/-- A contraction by matrices gives a contraction of the folded complex, at either parity. -/
theorem isContractionPart (H : IsGradedContraction deg deg' D Z p h) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ q, Q (q + 1) ↔ P q) (hQP : ∀ q, P (q + 1) ↔ Q q)
    (hne : ∀ q, Q q ↔ ¬ P q) :
    LinearMap.IsContractionPart
      (D.toBlock (fun i => Q (deg i)) fun i => P (deg i)).mulVecLin
      (D.toBlock (fun i => P (deg i)) fun i => Q (deg i)).mulVecLin 0 0
      (Z.toBlock (fun i => P (deg i)) fun j => P (deg' j)).mulVecLin
      (Z.toBlock (fun i => Q (deg i)) fun j => Q (deg' j)).mulVecLin
      (p.toBlock (fun j => P (deg' j)) fun i => P (deg i)).mulVecLin
      (p.toBlock (fun j => Q (deg' j)) fun i => Q (deg i)).mulVecLin
      (h.toBlock (fun i => Q (deg i)) fun i => P (deg i)).mulVecLin
      (h.toBlock (fun i => P (deg i)) fun i => Q (deg i)).mulVecLin := by
  have hP : ∀ q, P q ↔ ¬ Q q := fun q => by rw [hne, not_not]
  have hh : ∀ i j, h i j ≠ 0 → deg j = deg i + 1 := fun i j h' => H.deg_htpy j i h'
  have dPQ : ∀ i j, D i j ≠ 0 → P (deg i) → Q (deg j) := fun i j h' hi => by
    rw [H.deg_diff i j h', hQP] at hi; exact hi
  have dQP : ∀ i j, D i j ≠ 0 → Q (deg i) → P (deg j) := fun i j h' hi => by
    rw [H.deg_diff i j h', hPQ] at hi; exact hi
  have hPQ' : ∀ i j, h i j ≠ 0 → P (deg i) → Q (deg j) := fun i j h' hi => by
    rw [hh i j h', hPQ]; exact hi
  have hQP' : ∀ i j, h i j ≠ 0 → Q (deg i) → P (deg j) := fun i j h' hi => by
    rw [hh i j h', hQP]; exact hi
  have z : ∀ i j, Z i j ≠ 0 → (P (deg i) ↔ P (deg' j)) := fun i j h' => by
    rw [H.deg_incl i j h', add_zero]
  have z' : ∀ j i, p j i ≠ 0 → (P (deg' j) ↔ P (deg i)) := fun j i h' => by
    rw [H.deg_proj j i h', add_zero]
  constructor
  · intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, toBlock_mul_toBlock _ _ dPQ, H.diff_diff,
      toBlock_zero', zero_mulVec]
  · intro x
    simp
  · intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, toBlock_mul_toBlock _ _ dQP, H.diff_incl,
      LinearMap.zero_apply, map_zero]
    exact funext fun _ => by simp [mulVec, dotProduct, toBlock_apply]
  · intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      toBlock_mul_toBlock _ _ fun j i h' hi => by
        rw [hne] at hi ⊢; exact fun hi' => hi ((z' j i h').2 hi'),
      H.proj_diff, LinearMap.zero_apply]
    exact funext fun _ => by simp [mulVec, dotProduct, toBlock_apply]
  · intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      toBlock_mul_toBlock _ _ fun j i h' hi => (z' j i h').1 hi, H.proj_incl,
      toBlock_one_self, one_mulVec]
  · intro x
    simp only [mulVecLin_apply, mulVec_mulVec]
    rw [toBlock_mul_toBlock _ _ dPQ, toBlock_mul_toBlock _ _ hPQ',
      toBlock_mul_toBlock _ _ fun i j h' hi => (z i j h').1 hi, eq_sub_iff_add_eq, ← add_mulVec,
      ← add_mulVec]
    have e : D * h + h * D + Z * p = 1 := by rw [H.homotopy, sub_add_cancel]
    conv_rhs => rw [← one_mulVec x, ← toBlock_one_self (fun i => P (deg i)), ← e]
    rfl
  · intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, toBlock_mul_toBlock _ _ hQP', H.htpy_incl,
      toBlock_zero', zero_mulVec]
  · intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      toBlock_mul_toBlock _ _ fun j i h' hi => by
        rw [hne] at hi ⊢; exact fun hi' => hi ((z' j i h').2 hi'),
      H.proj_htpy, toBlock_zero', zero_mulVec]
  · intro x
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, toBlock_mul_toBlock _ _ hPQ', H.htpy_htpy,
      toBlock_zero', zero_mulVec]

variable (deg deg') in
/-- The torsion matrix is the matrix of the torsion map of the folded contraction. -/
theorem sqDet_torsionMap_eq (D h : Matrix ι ι R) (Z : Matrix ι κ R) (p : Matrix κ ι R) :
    LinearMap.sqDet ((Pi.basisFun R {i // ¬ Even (deg i)}).prod (Pi.basisFun R {j // Even (deg' j)}))
      ((Pi.basisFun R {i // Even (deg i)}).prod (Pi.basisFun R {j // ¬ Even (deg' j)}))
      (LinearMap.torsionMap (D.toBlock (fun i => Even (deg i)) fun i => ¬ Even (deg i)).mulVecLin
        (h.toBlock (fun i => Even (deg i)) fun i => ¬ Even (deg i)).mulVecLin
        (p.toBlock (fun j => ¬ Even (deg' j)) fun i => ¬ Even (deg i)).mulVecLin
        (Z.toBlock (fun i => Even (deg i)) fun j => Even (deg' j)).mulVecLin 0) =
      ((torsionMatrix deg deg' D h Z p)ᵀ * torsionMatrix deg deg' D h Z p).det := by
  rw [LinearMap.sqDet]
  congr 2 <;> ext (a | a) (b | b) <;>
    simp [LinearMap.toMatrix_apply, torsionMatrix, Module.Basis.prod_apply, toBlock_apply]

variable {h' : Matrix ι ι R} {Z' : Matrix ι κ R} {p' : Matrix κ ι R}

/-- **Independence of the contraction.**  Two contractions of a complex whose projections agree
on the cocycles of one of them have the same torsion. -/
theorem det_torsionMatrix_eq [IsDomain R] (H : IsGradedContraction deg deg' D Z p h)
    (K : IsGradedContraction deg deg' D Z' p' h') (hp : p' * Z = 1) :
    ((torsionMatrix deg deg' D h' Z' p')ᵀ * torsionMatrix deg deg' D h' Z' p').det =
      ((torsionMatrix deg deg' D h Z p)ᵀ * torsionMatrix deg deg' D h Z p).det := by
  rw [← sqDet_torsionMap_eq deg deg' D h Z p, ← sqDet_torsionMap_eq deg deg' D h' Z' p']
  have hE : ∀ q, ¬ Even (q + 1) ↔ Even q := fun q => by rw [Nat.even_add_one, not_not]
  have hO : ∀ q, Even (q + 1) ↔ ¬ Even q := fun q => Nat.even_add_one
  have hd : ∀ i j, D i j ≠ 0 → deg i + 0 = deg j + 1 := fun i j e => by
    rw [H.deg_diff i j e, add_zero]
  have hh : ∀ i j, h i j ≠ 0 → deg i + 1 = deg j + 0 := fun i j e => by
    rw [add_zero]; exact (H.deg_htpy j i e).symm
  have hh' : ∀ i j, h' i j ≠ 0 → deg i + 1 = deg j + 0 := fun i j e => by
    rw [add_zero]; exact (K.deg_htpy j i e).symm
  refine LinearMap.IsContractionPart.sqTorsion_eq_of_cocycles _ _ _ _
    (H.isContractionPart Even (fun q => ¬ Even q) hE hO fun _ => Iff.rfl)
    (H.isContractionPart (fun q => ¬ Even q) Even hO hE fun _ => not_not.symm)
    (K.isContractionPart Even (fun q => ¬ Even q) hE hO fun _ => Iff.rfl)
    (K.isContractionPart (fun q => ¬ Even q) Even hO hE fun _ => not_not.symm) ?_ ?_
    (isDegreeFiltration_degreeBelow deg _) (isDegreeFiltration_degreeBelow deg _)
    (isDegreeFiltration_degreeBelow deg' _) (isDegreeFiltration_degreeBelow deg' _)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 1 hd le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 1 hd le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 0 H.deg_proj le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 0 H.deg_proj le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 0 H.deg_incl le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 0 H.deg_incl le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 1 0 hh le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 1 0 hh le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 0 K.deg_incl le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 1 0 hh' le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 0 K.deg_proj le_rfl hx)
    (fun q x hx => toBlock_mulVec_mem_degreeBelow 0 0 K.deg_proj le_rfl hx)
  all_goals
    intro x hx
    simp only [mulVecLin_apply] at hx ⊢
    have hH := H.isContractionPart Even (fun q => ¬ Even q) hE hO fun _ => Iff.rfl
    have hK := K.isContractionPart Even (fun q => ¬ Even q) hE hO fun _ => Iff.rfl
    have hH' := H.isContractionPart (fun q => ¬ Even q) Even hO hE fun _ => not_not.symm
    have hK' := K.isContractionPart (fun q => ¬ Even q) Even hO hE fun _ => not_not.symm
  · have e := congrArg (p'.toBlock (fun j => Even (deg' j)) fun i => Even (deg i)).mulVecLin
      (hH.homotopy x)
    simp only [map_sub, mulVecLin_apply, hx, mulVec_zero, add_zero] at e
    have e₁ := hK'.map_proj ((h.toBlock (fun i => ¬ Even (deg i)) fun i => Even (deg i)).mulVec x)
    simp only [mulVecLin_apply, LinearMap.zero_apply] at e₁
    rw [e₁, mulVec_mulVec, toBlock_mul_toBlock _ _
      (fun j i ne hi => by rw [K.deg_proj j i ne, add_zero] at hi; exact hi), hp,
      toBlock_one_self, one_mulVec, eq_comm, sub_eq_zero] at e
    exact e
  · have e := congrArg (p'.toBlock (fun j => ¬ Even (deg' j)) fun i => ¬ Even (deg i)).mulVecLin
      (hH'.homotopy x)
    simp only [map_sub, mulVecLin_apply, hx, mulVec_zero, add_zero] at e
    have e₁ := hK.map_proj ((h.toBlock (fun i => Even (deg i)) fun i => ¬ Even (deg i)).mulVec x)
    simp only [mulVecLin_apply, LinearMap.zero_apply] at e₁
    rw [e₁, mulVec_mulVec, toBlock_mul_toBlock _ _
      (fun j i ne hi => by rw [K.deg_proj j i ne, add_zero] at hi; exact hi), hp,
      toBlock_one_self, one_mulVec, eq_comm, sub_eq_zero] at e
    exact e

end IsGradedContraction

end Contraction

section Adapted

variable {β : Type*} [Fintype β] [DecidableEq β] {deg : ι → ℕ} {deg' : κ → ℕ}

/-- The degrees of the vectors of an adapted basis `[D W | W | Z]`. -/
def adaptedDegree (degW : β → ℕ) (deg' : κ → ℕ) : (β ⊕ β) ⊕ κ → ℕ :=
  Sum.elim (Sum.elim (fun b => degW b + 1) degW) deg'

/-- The matrix `[D W | W | Z]` of an adapted basis. -/
def adaptedMatrix (D : Matrix ι ι R) (W : Matrix ι β R) (Z : Matrix ι κ R) :
    Matrix ι ((β ⊕ β) ⊕ κ) R :=
  fromCols (fromCols (D * W) W) Z

variable {D : Matrix ι ι R} {W : Matrix ι β R} {Z : Matrix ι κ R}
  {Q : Matrix ((β ⊕ β) ⊕ κ) ι R} {degW : β → ℕ}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] in
/-- An adapted basis has degree zero for the adapted degrees. -/
theorem raisesDeg_adaptedMatrix (hD : RaisesDeg deg deg 1 D) (hW : RaisesDeg deg degW 0 W)
    (hZ : RaisesDeg deg deg' 0 Z) :
    RaisesDeg deg (adaptedDegree degW deg') 0 (adaptedMatrix D W Z) := by
  rintro i ((b | b) | j) h
  · simpa [adaptedDegree, add_comm] using hD.mul hW i b h
  · exact hW i b h
  · exact hZ i j h

/-- An adapted basis gives a contraction. -/
theorem isGradedContraction_of_adapted (hD : RaisesDeg deg deg 1 D)
    (hW : RaisesDeg deg degW 0 W) (hZ : RaisesDeg deg deg' 0 Z) (hDD : D * D = 0)
    (hDZ : D * Z = 0) (hQ : Q * adaptedMatrix D W Z = 1) (hQ' : adaptedMatrix D W Z * Q = 1) :
    IsGradedContraction deg deg' D Z Q.toRows₂ (W * Q.toRows₁.toRows₁) := by
  set a := Q.toRows₁.toRows₁
  set b := Q.toRows₁.toRows₂
  set c := Q.toRows₂
  have hdeg := (raisesDeg_adaptedMatrix hD hW hZ).inverse hQ hQ'
  have hsum : D * W * a + W * b + Z * c = 1 := by
    rw [← hQ', adaptedMatrix]
    conv_rhs => rw [← fromRows_toRows Q, ← fromRows_toRows Q.toRows₁, fromCols_mul_fromRows,
      fromCols_mul_fromRows]
  have e : ∀ x y, (Q * adaptedMatrix D W Z) x y = (1 : Matrix _ _ R) x y := fun x y => by rw [hQ]
  have haDW : a * (D * W) = 1 := Matrix.ext fun x y => by
    simpa [mul_apply, a, adaptedMatrix, one_apply] using e (.inl (.inl x)) (.inl (.inl y))
  have haW : a * W = 0 := Matrix.ext fun x y => by
    simpa [mul_apply, a, adaptedMatrix, one_apply] using e (.inl (.inl x)) (.inl (.inr y))
  have haZ : a * Z = 0 := Matrix.ext fun x y => by
    simpa [mul_apply, a, adaptedMatrix, one_apply] using e (.inl (.inl x)) (.inr y)
  have hcDW : c * (D * W) = 0 := Matrix.ext fun x y => by
    simpa [mul_apply, c, adaptedMatrix, one_apply] using e (.inr x) (.inl (.inl y))
  have hcW : c * W = 0 := Matrix.ext fun x y => by
    simpa [mul_apply, c, adaptedMatrix, one_apply] using e (.inr x) (.inl (.inr y))
  have hcZ : c * Z = 1 := Matrix.ext fun x y => by
    simpa [mul_apply, c, adaptedMatrix, one_apply] using e (.inr x) (.inr y)
  have hDsum : D = D * W * b := by
    conv_lhs => rw [← Matrix.mul_one D, ← hsum]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hDD, hDZ, Matrix.zero_mul, add_zero, zero_add]
  have haD : a * D = b := by
    rw [hDsum, ← Matrix.mul_assoc, haDW, Matrix.one_mul]
  refine ⟨hD, hZ, fun x i h => hdeg (.inr x) i h, ?_, hDD, hDZ, ?_, hcZ, ?_, ?_, ?_, ?_⟩
  · intro j i h
    rw [transpose_apply, mul_apply] at h
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := hW i x (left_ne_zero_of_mul hx)
    have h2 := hdeg (.inl (.inl x)) j (right_ne_zero_of_mul hx)
    simp only [adaptedDegree, Sum.elim_inl] at h2
    omega
  · rw [hDsum, ← Matrix.mul_assoc, hcDW, Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc W a D, haD, eq_sub_iff_add_eq, hsum]
  · rw [Matrix.mul_assoc, haZ, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, hcW, Matrix.zero_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, haW, Matrix.zero_mul, Matrix.mul_zero]

/-- **The torsion in an adapted basis.**  Its square times the Gram determinant of the basis in
the odd degrees is the Gram determinant in the even degrees. -/
theorem det_torsionMatrix_of_adapted [Nontrivial R] (hD : RaisesDeg deg deg 1 D)
    (hW : RaisesDeg deg degW 0 W) (hZ : RaisesDeg deg deg' 0 Z) (hDD : D * D = 0)
    (hDZ : D * Z = 0) (hQ : Q * adaptedMatrix D W Z = 1) (hQ' : adaptedMatrix D W Z * Q = 1) :
    ((torsionMatrix deg deg' D (W * Q.toRows₁.toRows₁) Z Q.toRows₂)ᵀ *
        torsionMatrix deg deg' D (W * Q.toRows₁.toRows₁) Z Q.toRows₂).det *
      degDet (fun x => ¬ Even (adaptedDegree degW deg' x))
        ((adaptedMatrix D W Z)ᵀ * adaptedMatrix D W Z) =
      degDet (fun x => Even (adaptedDegree degW deg' x))
        ((adaptedMatrix D W Z)ᵀ * adaptedMatrix D W Z) := by
  have H := isGradedContraction_of_adapted hD hW hZ hDD hDZ hQ hQ'
  set P := adaptedMatrix D W Z with hPdef
  set e := adaptedDegree degW deg'
  set Φ := torsionMatrix deg deg' D (W * Q.toRows₁.toRows₁) Z Q.toRows₂
  have hP : RaisesDeg deg e 0 P := raisesDeg_adaptedMatrix hD hW hZ
  have hQd := hP.inverse hQ hQ'
  let S := fromBlocks (P.toBlock (fun i => ¬ Even (deg i)) fun x => ¬ Even (e x)) 0 0
    (1 : Matrix {j // Even (deg' j)} {j // Even (deg' j)} R)
  let T := fromBlocks (P.toBlock (fun i => Even (deg i)) fun x => Even (e x)) 0 0
    (1 : Matrix {j // ¬ Even (deg' j)} {j // ¬ Even (deg' j)} R)
  -- exchanging the parts of a boundary and of its primitive
  let σ : {x // ¬ Even (e x)} ⊕ {j // Even (deg' j)} ≃
      {x // Even (e x)} ⊕ {j // ¬ Even (deg' j)} :=
    { toFun := fun x => match x with
        | .inl ⟨.inl (.inl b), hb⟩ => .inl ⟨.inl (.inr b), by
            simpa [e, adaptedDegree, Nat.even_add_one] using hb⟩
        | .inl ⟨.inl (.inr b), hb⟩ => .inl ⟨.inl (.inl b), by
            simpa [e, adaptedDegree, Nat.even_add_one] using hb⟩
        | .inl ⟨.inr j, hj⟩ => .inr ⟨j, hj⟩
        | .inr j => .inl ⟨.inr j.1, j.2⟩
      invFun := fun x => match x with
        | .inl ⟨.inl (.inl b), hb⟩ => .inl ⟨.inl (.inr b), by
            simpa [e, adaptedDegree, Nat.even_add_one] using hb⟩
        | .inl ⟨.inl (.inr b), hb⟩ => .inl ⟨.inl (.inl b), by
            simpa [e, adaptedDegree, Nat.even_add_one] using hb⟩
        | .inl ⟨.inr j, hj⟩ => .inr ⟨j, hj⟩
        | .inr j => .inl ⟨.inr j.1, j.2⟩
      left_inv := by rintro (⟨(b | b) | j, hb⟩ | j) <;> rfl
      right_inv := by rintro (⟨(b | b) | j, hb⟩ | j) <;> rfl }
  have hpar : ∀ i x, P i x ≠ 0 → (Even (deg i) ↔ Even (e x)) := fun i x h => by
    rw [hP i x h, add_zero]
  have hblock : ∀ (p : ℕ → Prop) [DecidablePred p] (M : Matrix ι ι R),
      RaisesDeg deg deg 0 M → ∀ i, p (deg i) → ∀ x, (M * P) i x ≠ 0 → p (e x) :=
    fun p _ M hM i hi x hx => by
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [mul_apply] at hx)
      rwa [← add_zero (e x), ← hP a x (right_ne_zero_of_mul ha), ← add_zero (deg a),
        ← hM i a (left_ne_zero_of_mul ha)]
  have key : Φ * S = T.submatrix id σ := by
    have hpi : ∀ i x, x ∈ ({x | ¬ Even (e x)} : Set _) → Even (deg i) → P i x = 0 :=
      fun i x hx hi => by by_contra h; exact hx ((hpar i x h).1 hi)
    rw [show Φ = fromBlocks _ _ _ _ from rfl, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    have hDh : ∀ i j, (D + W * Q.toRows₁.toRows₁) i j ≠ 0 → Even (deg i) → ¬ Even (deg j) := by
      intro i j h hi
      by_cases h' : D i j = 0
      · have : (W * Q.toRows₁.toRows₁)ᵀ j i ≠ 0 := by simpa [h'] using h
        rw [H.deg_htpy j i this, Nat.even_add_one, not_not]
        exact hi
      · rw [H.deg_diff i j h', Nat.even_add_one] at hi
        exact hi
    have hc : ∀ x i, Q.toRows₂ x i ≠ 0 → ¬ Even (deg' x) → ¬ Even (deg i) := fun x i h hx => by
      rw [H.deg_proj x i h, add_zero] at hx
      exact hx
    rw [toBlock_mul_toBlock _ _ hDh, toBlock_mul_toBlock _ _ hc]
    have e1 : (D + W * Q.toRows₁.toRows₁) * P =
        fromCols (fromCols W (D * W)) (0 : Matrix ι κ R) := by
      have e0 : Q.toRows₁.toRows₁ * P =
          fromCols (fromCols (1 : Matrix β β R) 0) (0 : Matrix β κ R) := by
        ext x y
        have h := congrFun (congrFun hQ (.inl (.inl x))) y
        rcases y with (y | y) | y <;> simpa [mul_apply, one_apply] using h
      rw [Matrix.add_mul, Matrix.mul_assoc W, e0, hPdef, adaptedMatrix, mul_fromCols,
        mul_fromCols, mul_fromCols, mul_fromCols, ← Matrix.mul_assoc D D, hDD, hDZ]
      ext i ((y | y) | y) <;> simp
    have e2 : Q.toRows₂ * P = fromCols (0 : Matrix κ (β ⊕ β) R) 1 := by
      ext x y
      have h := congrFun (congrFun hQ (.inr x)) y
      rcases y with (y | y) | y <;> simpa [mul_apply, one_apply] using h
    rw [e1, e2]
    ext (a | a) (⟨(b | b) | j, hb⟩ | j) <;>
      simp [σ, T, hPdef, adaptedMatrix, toBlock_apply, one_apply, Subtype.ext_iff]
  have hST : ∀ (p : ℕ → Prop) [DecidablePred p],
      (P.toBlock (fun i => p (deg i)) fun x => p (e x))ᵀ *
        P.toBlock (fun i => p (deg i)) (fun x => p (e x)) =
      (Pᵀ * P).toBlock (fun x => p (e x)) fun x => p (e x) := fun p _ =>
    toBlock_mul_toBlock (A := Pᵀ) (B := P) fun x i h hx => by
      rw [transpose_apply] at h
      rwa [hP i x h, add_zero]
  have hS : (Sᵀ * S).det = degDet (fun x => ¬ Even (e x)) (Pᵀ * P) := by
    simp only [S, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, transpose_one, Matrix.one_mul]
    rw [det_fromBlocks_zero₂₁, det_one, mul_one, hST fun q => ¬ Even q, degDet_eq_det_toBlock]
  have hT : (Tᵀ * T).det = degDet (fun x => Even (e x)) (Pᵀ * P) := by
    simp only [T, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, transpose_one, Matrix.one_mul]
    rw [det_fromBlocks_zero₂₁, det_one, mul_one, hST Even, degDet_eq_det_toBlock]
  obtain ⟨ε⟩ : Nonempty ({x // ¬ Even (e x)} ≃ {i // ¬ Even (deg i)}) := by
    refine ⟨indexEquivOfInv (M := (Q.toBlock (fun x => ¬ Even (e x)) fun i => ¬ Even (deg i)))
      (M' := P.toBlock (fun i => ¬ Even (deg i)) fun x => ¬ Even (e x)) ?_ ?_⟩
    · rw [toBlock_mul_toBlock _ _ fun x i h hx => by rwa [hQd x i h, add_zero] at hx, hQ,
        toBlock_one_self]
    · rw [toBlock_mul_toBlock _ _ fun i x h hi => mt (hpar i x h).2 hi, hQ',
        toBlock_one_self]
  rw [← hS, ← det_transpose_mul_self_mul (Equiv.sumCongr ε (Equiv.refl _)) Φ S, key,
    transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, det_submatrix_equiv_self,
    hT]

end Adapted

section RaySinger

variable {β : Type*} [Fintype β] [DecidableEq β] {deg : ι → ℕ} {deg' : κ → ℕ} {degW : β → ℕ}
  {D : Matrix ι ι ℝ} {W : Matrix ι β ℝ} {Z Z₀ : Matrix ι κ ℝ}
  {Q : Matrix ((β ⊕ β) ⊕ κ) ι ℝ}

/-- The squared torsion of an adapted basis is the alternating product of its Gram
determinants. -/
theorem det_torsionMatrix_eq_prod_gram {D : Matrix ι ι ℝ} {W : Matrix ι β ℝ} {Z : Matrix ι κ ℝ}
    {Q : Matrix ((β ⊕ β) ⊕ κ) ι ℝ} (hD : RaisesDeg deg deg 1 D) (hW : RaisesDeg deg degW 0 W)
    (hZ : RaisesDeg deg deg' 0 Z) (hDD : D * D = 0) (hDZ : D * Z = 0)
    (hQ : Q * adaptedMatrix D W Z = 1) (hQ' : adaptedMatrix D W Z * Q = 1) {N : ℕ}
    (hN : ∀ x, adaptedDegree degW deg' x < N) :
    ((torsionMatrix deg deg' D (W * Q.toRows₁.toRows₁) Z Q.toRows₂)ᵀ *
        torsionMatrix deg deg' D (W * Q.toRows₁.toRows₁) Z Q.toRows₂).det =
      ∏ q ∈ Finset.range N, degDet (fun x => adaptedDegree degW deg' x = q)
        ((adaptedMatrix D W Z)ᵀ * adaptedMatrix D W Z) ^ ((-1 : ℤ) ^ q) := by
  set e := adaptedDegree degW deg'
  set A := (adaptedMatrix D W Z)ᵀ * adaptedMatrix D W Z
  have hA : IsGraded e A := (raisesDeg_adaptedMatrix hD hW hZ).isGraded_transpose_mul
  have hAi : A * (Q * Qᵀ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adaptedMatrix D W Z) Q, hQ', Matrix.one_mul,
      ← transpose_mul, hQ, transpose_one]
  have h₂ := det_torsionMatrix_of_adapted hD hW hZ hDD hDZ hQ hQ'
  rw [degDet_eq_prod_of_lt hA hN Even, degDet_eq_prod_of_lt hA hN fun q => ¬ Even q] at h₂
  have hne : ∀ q, degDet (fun x => e x = q) A ≠ 0 := fun q => degDet_ne_zero (hA q) hAi
  refine mul_right_cancel₀ (b := ∏ q ∈ Finset.range N,
    if ¬ Even q then degDet (fun x => e x = q) A else 1) ?_ ?_
  · exact Finset.prod_ne_zero_iff.2 fun q _ => by split_ifs <;> simp [hne]
  · rw [h₂, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rcases Nat.even_or_odd q with hq | hq
    · simp [hq, hq.neg_one_pow]
    · simp [Nat.not_even_iff_odd.2 hq, hq.neg_one_pow, hne]

/-- The harmonic contraction is a graded contraction. -/
theorem isGradedContraction_harmonic (hD : RaisesDeg deg deg 1 D) (hZ : RaisesDeg deg deg' 0 Z)
    (hDD : D * D = 0) (hDZ : D * Z = 0) (hZD : Zᵀ * D = 0)
    (hdet : (D * Dᵀ + Dᵀ * D + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0) :
    IsGradedContraction deg deg' D Z ((Zᵀ * Z)⁻¹ * Zᵀ) (Dᵀ * harmonicGreen D Z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := harmonic_contraction hDD hDZ hZD hdet hγ
  have gγ := (hZ.isGraded_transpose_mul.inv (isUnit_iff_ne_zero.2 hγ)).raisesDeg
  have gG := (((hD.isGraded_mul_transpose).add hD.isGraded_transpose_mul).add
    hZ.isGraded_mul_transpose).inv (isUnit_iff_ne_zero.2 hdet)
  refine ⟨hD, hZ, ?_, ?_, hDD, hDZ, h2, h1, h3, h4, h5, h6⟩
  · simpa using gγ.mul hZ.transpose_zero
  · rw [transpose_mul, transpose_transpose]
    simpa [harmonicGreen] using gG.raisesDeg.transpose_zero.mul hD

/-- **The Ray-Singer product is the alternating product of the Gram determinants of an adapted
basis**, for any cocycles `Z₀` which represent the same classes as the harmonic `Z`. -/
theorem prod_det_laplacian_mul_prod_gram (hD : RaisesDeg deg deg 1 D)
    (hW : RaisesDeg deg degW 0 W) (hZ : RaisesDeg deg deg' 0 Z) (hZ₀ : RaisesDeg deg deg' 0 Z₀)
    (hDD : D * D = 0) (hDZ : D * Z = 0) (hZD : Zᵀ * D = 0) (hDZ₀ : D * Z₀ = 0)
    (hdet : (D * Dᵀ + Dᵀ * D + Z * Zᵀ).det ≠ 0) (hγ : (Zᵀ * Z).det ≠ 0)
    (hQ : Q * adaptedMatrix D W Z₀ = 1) (hQ' : adaptedMatrix D W Z₀ * Q = 1)
    (hclass : (Zᵀ * Z)⁻¹ * Zᵀ * Z₀ = 1) {N : ℕ} (hN : ∀ i, deg i < N) (hN' : ∀ j, deg' j < N)
    (hNW : ∀ b, degW b + 1 < N) :
    (∏ q ∈ Finset.range N,
        degDet (fun i => deg i = q) (D * Dᵀ + Dᵀ * D + Z * Zᵀ) ^ ((-1 : ℤ) ^ (q + 1) * q) *
          degDet (fun j => deg' j = q) (Zᵀ * Z) ^
            ((-1 : ℤ) ^ (q + 1) - (-1 : ℤ) ^ (q + 1) * q)) *
      ∏ q ∈ Finset.range N,
        degDet (fun x => adaptedDegree degW deg' x = q)
          ((adaptedMatrix D W Z₀)ᵀ * adaptedMatrix D W Z₀) ^ ((-1 : ℤ) ^ q) = 1 := by
  have h₁ := sq_torsion_mul_prod_det hDD hDZ hZD hdet hγ hD hZ hN hN'
  have he : ∀ x, adaptedDegree degW deg' x < N := by
    rintro ((b | b) | j)
    · exact hNW b
    · exact (Nat.lt_succ_self _).trans (hNW b)
    · exact hN' j
  have h₃ := IsGradedContraction.det_torsionMatrix_eq
    (isGradedContraction_of_adapted hD hW hZ₀ hDD hDZ₀ hQ hQ')
    (isGradedContraction_harmonic hD hZ hDD hDZ hZD hdet hγ) hclass
  rw [det_torsionMatrix_eq_prod_gram hD hW hZ₀ hDD hDZ₀ hQ hQ' he] at h₃
  rw [← h₃, mul_comm]
  exact h₁

end RaySinger

end Matrix

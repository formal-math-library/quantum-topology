/-
The operator matrices of the blocks of the R-matrix on the quantum plane.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PlaneDerivation
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.GaugePairs
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BlockTranspose
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BlockOperators
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.LinearCombination

/-!
# The operators `Ψ` on the quantum plane

The generators of the plane transform by an exchanged matrix of blocks into another plane.  For
the blocks of `R` and `R₂₁⁻¹` this gives the operator matrices `Ψ⁺`, `Ψ⁻`, with
`Ψ₁ z₂ = z₂ K Ψ₁`, which are invertible and exchanged.

* `QuantumGroup.QuiverFrobenius.IsPlane.gauge`: a plane times an exchanged matrix is a plane.
* `QuantumGroup.QuiverFrobenius.planePsi`, `planePsiInv`: the operators.
* `QuantumGroup.QuiverFrobenius.sum_gen_mul_planePsi`: `z Ψ` is a right multiplication.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Kronecker

namespace QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ) {N : ℕ}

/-- A column of `R` has at most two entries. -/
theorem sum_glRMatrix_col {B : Type*} [Ring B] [Algebra k B] (y : Fin N × Fin N)
    (f : Fin N × Fin N → B) :
    ∑ x, glRMatrix q N x y • f x =
      glRDiag q y.1 y.2 • f y + glROff q y.2 y.1 • f y.swap := by
  simp only [glRMatrix_apply_eq, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
  congr 1
  · simp
  · rw [Finset.sum_eq_single y.swap (fun b _ hb => if_neg fun h => hb (by simp [h])) (by simp)]
    simp

namespace QuiverFrobenius

variable {B : Type*} [Ring B] [Algebra k B]

/-- The R-matrix that moves the sign `σ` across a plane: `R₂₁` for `false`, `R⁻¹` for `true`. -/
def crossR (N : ℕ) : Bool → Matrix (Fin N × Fin N) (Fin N × Fin N) k
  | false => glR21 q N
  | true => glRMatrix q⁻¹ N

/-- The block matrix at the inverse parameter is that of the crossed R-matrix. -/
theorem glBlock_inv_eq_toBlock (σ : Bool) : glBlock q⁻¹ N σ = toBlock (crossR q N σ) := by
  cases σ
  · rw [glBlock_false, inv_inv]; rfl
  · rfl

variable {q}

/-- The contraction of a plane with `crossR`: a power of `q` times the reversed product. -/
theorem IsPlane.sum_crossR {z : Matrix (Fin 1) (Fin N) B} (h : IsPlane q z) (σ : Bool)
    (e l : Fin N) : ∑ i, ∑ n, crossR q N σ (i, n) (e, l) • (z 0 i * z 0 n) =
      (if σ then (↑q⁻¹ : k) else (q : k)) • (z 0 l * z 0 e) := by
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  cases σ
  · show ∑ i, ∑ n, glRMatrix q N (n, i) (l, e) • (z 0 i * z 0 n) = _
    rw [Finset.sum_comm, ← Fintype.sum_prod_type'
      (f := fun n i => glRMatrix q N (n, i) (l, e) • (z 0 i * z 0 n)),
      sum_glRMatrix_col q (l, e) fun x => z 0 x.2 * z 0 x.1]
    rcases lt_trichotomy l e with hle | rfl | hle
    · simp only [glRDiag, glROff, if_pos hle, if_neg hle.ne, Prod.swap, Bool.false_eq_true,
        if_false, h _ _ hle, smul_smul, ← add_smul]
      congr 1
      linear_combination -hq
    · simp [glRDiag, glROff]
    · simp [glRDiag, glROff, hle.not_gt, hle.ne', h _ _ hle]
  · show ∑ i, ∑ n, glRMatrix q⁻¹ N (i, n) (e, l) • (z 0 i * z 0 n) = _
    rw [← Fintype.sum_prod_type'
      (f := fun i n => glRMatrix q⁻¹ N (i, n) (e, l) • (z 0 i * z 0 n)),
      sum_glRMatrix_col q⁻¹ (e, l) fun x => z 0 x.1 * z 0 x.2]
    rcases lt_trichotomy e l with hle | rfl | hle
    · simp only [glRDiag, glROff, if_pos hle, if_neg hle.ne, Prod.swap, if_true, h _ _ hle,
        inv_inv, smul_smul, ← add_smul]
      congr 1
      ring
    · simp [glRDiag, glROff]
    · simp [glRDiag, glROff, hle.not_gt, hle.ne', h _ _ hle, smul_smul]

/-- In size one the R-matrix is a scalar. -/
theorem rMat_one_eq (p : kˣ) :
    (rMat p 1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) B) = (p : k) • 1 := by
  ext ⟨i, j⟩ ⟨a, b⟩
  obtain rfl := Fin.eq_zero i
  obtain rfl := Fin.eq_zero j
  obtain rfl := Fin.eq_zero a
  obtain rfl := Fin.eq_zero b
  simp [glRMatrix_apply_eq, glRDiag, glROff, Algebra.algebraMap_eq_smul_one]

/-- The relations of a plane as an exchange of matrices. -/
theorem isPlane_iff_exchange {z : Matrix (Fin 1) (Fin N) B} :
    IsPlane q z ↔ rMat q 1 * legTwo 1 z * legOne z N =
      legOne z 1 * legTwo N z * rMat21 q N := by
  have hL : ∀ e l : Fin N,
      (rMat q 1 * legTwo 1 z * legOne z N : Matrix _ _ B) ((0 : Fin 1), (0 : Fin 1)) (e, l) =
      (q : k) • (z 0 l * z 0 e) := fun e l => by
    rw [rMat_one_eq, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      legTwo_mul_legOne_apply]
  have hR : ∀ e l : Fin N,
      (legOne z 1 * legTwo N z * rMat21 q N : Matrix _ _ B) ((0 : Fin 1), (0 : Fin 1)) (e, l) =
      ∑ i, ∑ n, crossR q N false (i, n) (e, l) • (z 0 i * z 0 n) := fun e l => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
    rw [legOne_mul_legTwo_apply, Algebra.smul_def, Algebra.commutes]
    rfl
  constructor
  · intro h
    ext ⟨a, b⟩ ⟨e, l⟩
    obtain rfl := Fin.eq_zero a
    obtain rfl := Fin.eq_zero b
    rw [hL, hR, h.sum_crossR false]
    rfl
  · intro h j l hjl
    have e := congrFun (congrFun h ((0 : Fin 1), (0 : Fin 1))) (j, l)
    rw [hL, hR] at e
    simp only [crossR, glR21, Matrix.submatrix_apply, Prod.swap] at e
    rw [Finset.sum_comm, ← Fintype.sum_prod_type'
      (f := fun n i => glRMatrix q N (n, i) (l, j) • (z 0 i * z 0 n)),
      sum_glRMatrix_col q (l, j) fun x => z 0 x.2 * z 0 x.1] at e
    simpa [glRDiag, glROff, hjl.not_gt, hjl.ne', eq_comm] using e

/-- A plane times an exchanged matrix with commuting entries is a plane. -/
theorem IsPlane.gauge {z : Matrix (Fin 1) (Fin N) B} (h : IsPlane q z)
    {T T' : Matrix (Fin N) (Fin N) B} (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T')
    (hzT : ∀ i j a b, Commute (z i j) (T a b)) : IsPlane q (z * T') := by
  have h1 : Exch (rMat q 1) (rMat q⁻¹ 1) (1 : Matrix (Fin 1) (Fin 1) B) 1 1 1 :=
    ⟨by simp, rMat_mul_inv q 1, rMat_inv_mul q 1, one_mul 1, one_mul 1,
      one_mul 1, one_mul 1⟩
  rw [isPlane_iff_exchange]
  have e := exchange_gauge (isPlane_iff_exchange.1 h) h1 hT
    (fun i j a b => by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [Matrix.one_apply_ne hij])
    (fun i j a b => by
      rcases eq_or_ne a b with rfl | hab
      · simp
      · simp [Matrix.one_apply_ne hab])
    hzT
  simpa only [Matrix.one_mul] using e

/-- Mutually inverse matrices of blocks stay inverse after scalar extension. -/
theorem blockMap_mul_blockMap {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix (Fin N) (Fin N) (Matrix n n k)} (h : X * Y = 1) :
    scalarBlocks B X * scalarBlocks B Y = 1 := by
  rw [← Matrix.map_mul, h, map_one_matrix]

/-- Scalar extension preserves the exchange relations of blocks. -/
theorem exch_scalarBlocks {n : Type*} [Fintype n] [DecidableEq n]
    {T T' S S' : Matrix (Fin N) (Fin N) (Matrix n n k)}
    (h : Exch (rMat q N) (rMat q⁻¹ N) T T' S S') :
    Exch (rMat q N) (rMat q⁻¹ N) (scalarBlocks B T) (scalarBlocks B T') (scalarBlocks B S)
      (scalarBlocks B S') := by
  refine ⟨?_, rMat_mul_inv q N, rMat_inv_mul q N, blockMap_mul_blockMap h.t_mul,
    blockMap_mul_blockMap h.t'_mul, blockMap_mul_blockMap h.s_mul, blockMap_mul_blockMap h.s'_mul⟩
  have e := congrArg (fun M => M.map (Algebra.ofId k B).mapMatrix) h.exch
  simpa only [Matrix.map_mul, map_kronecker, map_one_matrix, map_scalar] using e

section Hom

variable {n : Type*} [Fintype n] [DecidableEq n] {T T' : Matrix (Fin N) (Fin N) (Matrix n n k)}

/-- The plane row moved by blocks with the exchange relation is again a plane row. -/
theorem isPlane_blocks (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T') :
    IsPlane q ((planeGen q N).map (Matrix.scalarAlgHom n k) *
      scalarBlocks (PlaneAlgebra q N) T') :=
  ((isPlane_planeGen q).map q (Matrix.scalarAlgHom (α := PlaneAlgebra q N) n k)).gauge
    (exch_scalarBlocks hT) fun i j a b => scalarAlgHom_comm (T a b) (planeGen q N i j)

/-- The homomorphism `z ↦ z T'` into matrices over the plane. -/
def planeBlockHom (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T') :
    PlaneAlgebra q N →ₐ[k] Matrix n n (PlaneAlgebra q N) :=
  planeLift _ (isPlane_blocks hT)

/-- The homomorphism given by blocks is gauged by those blocks. -/
theorem isGauged_planeBlockHom (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T') :
    IsGauged (planeBlockHom hT) (1 : Matrix (Fin 1) (Fin 1) (Matrix n n k)) T' (planeGen q N) := by
  rw [IsGauged, scalarBlocks, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  ext i j : 1
  obtain rfl := Fin.eq_zero i
  exact planeLift_gen _ _ j

/-- The entries of the image of a generator under the block homomorphism. -/
theorem planeBlockHom_gen_apply (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T') (l : Fin N)
    (a b : n) :
    planeBlockHom hT (planeGen q N 0 l) a b = ∑ i, T' i l a b • planeGen q N 0 i := by
  rw [(isGauged_planeBlockHom hT).apply]
  simp

end Hom

section Psi

variable {k : Type*} [Field k]

/-- The blocks of the R-matrix satisfy the exchange relations. -/
theorem exch_glBlock (q : kˣ) {N : ℕ} (σ σ' : Bool) (h : σ' = σ ∨ σ' = true) :
    Exch (rMat q N) (rMat q⁻¹ N) (glBlock q N σ) (glBlock q⁻¹ N σ) (glBlock q N σ')
      (glBlock q⁻¹ N σ') := by
  refine ⟨?_, rMat_mul_inv q _, rMat_inv_mul q _, glBlock_mul_inv q _ σ, glBlock_inv_mul q _ σ,
    glBlock_mul_inv q _ σ', glBlock_inv_mul q _ σ'⟩
  rcases h with rfl | rfl
  · cases σ'
    exacts [glBlock_exchange_false q _, glBlock_exchange_true q _]
  · cases σ
    exacts [glBlock_exchange_mixed q _, glBlock_exchange_true q _]

variable (q : kˣ) (N : ℕ)

/-- The homomorphism `Λ^σ` on the plane. -/
def planeLambda (σ : Bool) :
    PlaneAlgebra q N →ₐ[k] Matrix (Fin N) (Fin N) (PlaneAlgebra q N) :=
  planeBlockHom (exch_glBlock q σ σ (Or.inl rfl))

/-- The homomorphism of the dual blocks on the plane. -/
def planeLambdaDual (σ : Bool) :
    PlaneAlgebra q N →ₐ[k] Matrix (Fin N) (Fin N) (PlaneAlgebra q N) :=
  planeBlockHom (exch_dualBlock σ σ (Or.inl rfl))

/-- The operators `Ψ^σ` on the plane. -/
def planePsi (σ : Bool) : Matrix (Fin N) (Fin N) (Module.End k (PlaneAlgebra q N)) :=
  entryOp (planeLambda q N σ)

/-- The inverse of `planePsi`. -/
def planePsiInv (σ : Bool) : Matrix (Fin N) (Fin N) (Module.End k (PlaneAlgebra q N)) :=
  entryOpT (planeLambdaDual q N σ)

variable {q N}

/-- The twisting operators act on one as the identity matrix. -/
theorem planePsi_one (σ : Bool) (a b : Fin N) :
    planePsi q N σ a b 1 = (1 : Matrix (Fin N) (Fin N) (PlaneAlgebra q N)) a b :=
  entryOp_apply_one _ a b

/-- The inverse twisting operators act on one as the identity matrix. -/
theorem planePsiInv_one (σ : Bool) (a b : Fin N) :
    planePsiInv q N σ a b 1 = (1 : Matrix (Fin N) (Fin N) (PlaneAlgebra q N)) a b :=
  entryOpT_apply_one _ a b

/-- The twisting homomorphism on a generator, through the crossed R-matrix. -/
theorem planeLambda_gen (σ : Bool) (l a b : Fin N) :
    planeLambda q N σ (planeGen q N 0 l) a b =
      ∑ i, crossR q N σ (a, i) (b, l) • planeGen q N 0 i := by
  rw [planeLambda, planeBlockHom_gen_apply, glBlock_inv_eq_toBlock]
  rfl

/-- The twisting homomorphism and its dual contract on the whole plane. -/
theorem contraction_planeLambda (σ : Bool) :
    contractionSubalgebra (planeLambda q N σ) (planeLambdaDual q N σ) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun f => ?_
  refine plane_induction (p := Subalgebra.toSubmodule
    (contractionSubalgebra (planeLambda q N σ) (planeLambdaDual q N σ)))
    (Subalgebra.one_mem _) (fun j g hg => Subalgebra.mul_mem _ ?_ hg) f
  exact (isGauged_planeBlockHom _).mem_contractionSubalgebra (isGauged_planeBlockHom _)
    (by rw [Matrix.map_one _ Matrix.transpose_zero Matrix.transpose_one, one_mul])
    (by rw [Matrix.map_one _ Matrix.transpose_zero Matrix.transpose_one, one_mul])
    (T := glBlock q N σ) rfl (glBlock_mul_inv q N σ) (glBlock_inv_mul q N σ) 0 j

/-- The twisting operators times their inverse give the identity. -/
theorem planePsi_mul_inv (σ : Bool) : planePsi q N σ * planePsiInv q N σ = 1 :=
  entryOp_mul_entryOpT (contraction_planeLambda σ)

/-- The inverse twisting operators times the twisting operators give the identity. -/
theorem planePsiInv_mul (σ : Bool) : planePsiInv q N σ * planePsi q N σ = 1 :=
  entryOpT_mul_entryOp (contraction_planeLambda σ)

/-- The left leg of a pair of scalar matrices is a Kronecker product with one. -/
theorem pairLeft_eq (Z : Matrix (Fin N) (Fin N) k) :
    pairLeft (k := k) (Fin N) (Fin N) k Z = Z ⊗ₖ (1 : Matrix (Fin N) (Fin N) k) := by
  ext a b
  simp [pairLeft_apply, kroneckerMap_apply, Matrix.one_apply]

/-- The right leg of a pair of scalar matrices is a Kronecker product with one. -/
theorem pairRight_eq (Z : Matrix (Fin N) (Fin N) k) :
    pairRight (k := k) (Fin N) (Fin N) k Z = (1 : Matrix (Fin N) (Fin N) k) ⊗ₖ Z := by
  ext a b
  simp [pairRight_apply, kroneckerMap_apply, Matrix.one_apply]

/-- The inverse blocks are intertwined in the opposite order. -/
theorem glBlock_pair_exchange_inv (σ₁ σ₂ : Bool) (h : σ₁ = σ₂ ∨ σ₁ = true) (i j : Fin N) :
    glRMatrix q N * ((glBlock q⁻¹ N σ₂).map (pairRight (k := k) (Fin N) (Fin N) k) *
        (glBlock q⁻¹ N σ₁).map (pairLeft (k := k) (Fin N) (Fin N) k)) i j =
      ((glBlock q⁻¹ N σ₁).map (pairLeft (k := k) (Fin N) (Fin N) k) *
        (glBlock q⁻¹ N σ₂).map (pairRight (k := k) (Fin N) (Fin N) k)) i j *
        glRMatrix q N := by
  set L := fun p => (glBlock p N σ₁).map (pairLeft (k := k) (Fin N) (Fin N) k)
  set R := fun p => (glBlock p N σ₂).map (pairRight (k := k) (Fin N) (Fin N) k)
  let M : Matrix (Fin N) (Fin N) (Matrix (Fin N × Fin N) (Fin N × Fin N) k) :=
    Matrix.diagonal fun _ => glRMatrix q N
  have e : M * (L q * R q) = R q * L q * M := Matrix.ext fun a b => by
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    simpa only [L, R, funext pairLeft_eq, funext pairRight_eq]
      using glBlock_pair_exchange q σ₁ σ₂ h a b
  have hL : L q * L q⁻¹ = 1 ∧ L q⁻¹ * L q = 1 :=
    ⟨by rw [← Matrix.map_mul, glBlock_mul_inv, map_one_matrix],
      by rw [← Matrix.map_mul, glBlock_inv_mul, map_one_matrix]⟩
  have hR : R q * R q⁻¹ = 1 ∧ R q⁻¹ * R q = 1 :=
    ⟨by rw [← Matrix.map_mul, glBlock_mul_inv, map_one_matrix],
      by rw [← Matrix.map_mul, glBlock_inv_mul, map_one_matrix]⟩
  have e' : M * (R q⁻¹ * L q⁻¹) = L q⁻¹ * R q⁻¹ * M :=
    calc M * (R q⁻¹ * L q⁻¹)
        = L q⁻¹ * R q⁻¹ * (R q * L q * M) * (R q⁻¹ * L q⁻¹) := by
          simp only [← mul_assoc]
          rw [mul_assoc (L q⁻¹) (R q⁻¹) (R q), hR.2, mul_one, hL.2, one_mul]
      _ = L q⁻¹ * R q⁻¹ * M := by
          rw [← e]
          simp only [mul_assoc]
          rw [← mul_assoc (R q), hR.1, one_mul, hL.1, mul_one]
  have := congrFun (congrFun e' i) j
  rwa [Matrix.diagonal_mul, Matrix.mul_diagonal] at this

/-- `R Ψ₂ Ψ₁ = Ψ₁ Ψ₂ R` for two signs, the first equal to the second or positive. -/
theorem exch_planePsi (σ₁ σ₂ : Bool) (h : σ₁ = σ₂ ∨ σ₁ = true) :
    Exch (rMat q N) (rMat q⁻¹ N) (planePsi q N σ₁) (planePsiInv q N σ₁) (planePsi q N σ₂)
      (planePsiInv q N σ₂) := by
  refine ⟨?_, rMat_mul_inv q N, rMat_inv_mul q N, planePsi_mul_inv σ₁, planePsiInv_mul σ₁,
    planePsi_mul_inv σ₂, planePsiInv_mul σ₂⟩
  refine entryOp_exchange (Algebra.eq_top_iff.2 fun f => ?_)
  refine plane_induction (p := Subalgebra.toSubmodule (intertwineSubalgebra (glRMatrix q N)
    (doubleHom (planeLambda q N σ₁) (planeLambda q N σ₂))
    ((Matrix.reindexAlgEquiv k _ (Equiv.prodComm (Fin N) (Fin N))).toAlgHom.comp
      (doubleHom (planeLambda q N σ₂) (planeLambda q N σ₁)))))
    (Subalgebra.one_mem _) (fun j g hg => Subalgebra.mul_mem _ ?_ hg) f
  refine (isGauged_planeBlockHom _).mem_intertwineSubalgebra (isGauged_planeBlockHom _) _
    (fun a b => ?_) (glBlock_pair_exchange_inv σ₁ σ₂ h) 0 j
  simp only [map_one_matrix, Matrix.one_mul]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

/-- `z Ψ^σ` is `q ^ (± n)` times right multiplication by `z`, in degree `n`. -/
theorem sum_gen_mul_planePsi (σ : Bool) {n : ℕ} {p : PlaneAlgebra q N}
    (hp : p ∈ planeDeg q n) (m : Fin N) :
    ∑ i, planeGen q N 0 i * planePsi q N σ i m p =
      (if σ then (↑q⁻¹ : k) else (q : k)) ^ n • (p * planeGen q N 0 m) := by
  set c : k := if σ then (↑q⁻¹ : k) else (q : k)
  have key := planeDeg_induction q (P := fun n => ⨅ m : Fin N, LinearMap.eqLocus
    (∑ i, LinearMap.mulLeft k (planeGen q N 0 i) ∘ₗ planePsi q N σ i m)
    (c ^ n • LinearMap.mulRight k (planeGen q N 0 m))) ?_ (fun n l f hf => ?_) n hp
  · simpa using (Submodule.mem_iInf _).1 key m
  · simp [planePsi_one, Matrix.one_apply]
  simp only [Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
    LinearMap.mulRight_apply] at hf ⊢
  intro m
  have hstep : ∀ i, planePsi q N σ i m (planeGen q N 0 l * f) =
      ∑ e, ∑ a, crossR q N σ (i, a) (e, l) • (planeGen q N 0 a * planePsi q N σ e m f) :=
    fun i => by
      simp only [planePsi, entryOp_apply, map_mul, Matrix.mul_apply, planeLambda_gen,
        Finset.sum_mul, smul_mul_assoc]
  simp only [hstep]
  calc ∑ i, planeGen q N 0 i *
        ∑ e, ∑ a, crossR q N σ (i, a) (e, l) • (planeGen q N 0 a * planePsi q N σ e m f)
      = ∑ e, (∑ i, ∑ a, crossR q N σ (i, a) (e, l) • (planeGen q N 0 i * planeGen q N 0 a)) *
          planePsi q N σ e m f := by
        simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        exact Finset.sum_comm
    _ = c • (planeGen q N 0 l * ∑ e, planeGen q N 0 e * planePsi q N σ e m f) := by
        simp only [(isPlane_planeGen q).sum_crossR, smul_mul_assoc, Finset.mul_sum,
          Finset.smul_sum, mul_assoc, c]
    _ = _ := by rw [hf m, mul_smul_comm, smul_smul, ← pow_succ', mul_assoc]

end Psi

end QuiverFrobenius

end QuantumGroup

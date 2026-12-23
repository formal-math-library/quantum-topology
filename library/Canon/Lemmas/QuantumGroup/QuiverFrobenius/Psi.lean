/-
The operator matrices of the block homomorphisms on the algebra of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BlockTranspose
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BlockOperators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Twist

/-!
# The operators `Ψ` of `D_q(Mat(Q, d))°`

An exchanged family of scalar blocks gives a homomorphism `D_q(Mat(Q, d))° → Matrix n n` of it.
For the block forms of the R-matrix at one vertex its operator matrix is invertible, and the
operator matrices of all vertices form an exchanged family.

* `QuantumGroup.QuiverFrobenius.gaugeHom`: the homomorphism of an exchanged family of blocks.
* `QuantumGroup.QuiverFrobenius.lambdaHom`: that of a block form at a vertex.
* `QuantumGroup.QuiverFrobenius.psi`, `psiInv`: the operator matrices.
* `QuantumGroup.QuiverFrobenius.isExchangeFamily_psi`: they form an exchanged family.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {n : Type*} [Fintype n] [DecidableEq n]

section GaugeHom

variable {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) (Matrix n n k)}

theorem isLocalizedFamily_blocks (hS : IsExchangeFamily d q S S') :
    IsLocalizedFamily q
      (gaugeFamily (fun w => scalarBlocks (LocalizedQuantumQuiverAlgebra q Q d) (S w))
        (fun w => scalarBlocks (LocalizedQuantumQuiverAlgebra q Q d) (S' w))
        fun x => (LocalizedQuantumQuiverAlgebra.gen q Q d x).map (Matrix.scalarAlgHom n k))
      (fun e => scalarBlocks _ (S (Q.s e)) *
        (genSourceInv q Q d e).map (Matrix.scalarAlgHom n k) * scalarBlocks _ (S' (Q.s e)))
      (fun e => scalarBlocks _ (S (Q.t e)) *
        (genTargetInv q Q d e).map (Matrix.scalarAlgHom n k) * scalarBlocks _ (S' (Q.t e))) :=
  IsLocalizedFamily.gauge
    (S := fun w => scalarBlocks (LocalizedQuantumQuiverAlgebra q Q d) (S w))
    (S' := fun w => scalarBlocks (LocalizedQuantumQuiverAlgebra q Q d) (S' w))
    ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).map
      (Matrix.scalarAlgHom (α := LocalizedQuantumQuiverAlgebra q Q d) n k))
    (hS.map (Algebra.ofId k (LocalizedQuantumQuiverAlgebra q Q d)).mapMatrix)
    fun x w i j a b => scalarAlgHom_comm (S w a b) (LocalizedQuantumQuiverAlgebra.gen q Q d x i j)

/-- The homomorphism into matrices of an exchanged family of scalar blocks. -/
def gaugeHom (hS : IsExchangeFamily d q S S') :
    LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] Matrix n n (LocalizedQuantumQuiverAlgebra q Q d) :=
  localizedLift _ _ _ (isLocalizedFamily_blocks (Q := Q) hS)

variable (hS : IsExchangeFamily d q S S')

theorem isGauged_gaugeHom_gen (x : Q.I₁ ⊕ Q.I₁) :
    IsGauged (gaugeHom hS) (S (Q.doubledSource x)) (S' (Q.doubledTarget x))
      (LocalizedQuantumQuiverAlgebra.gen q Q d x) :=
  Matrix.ext fun i j => localizedLift_gen _ _ x i j

theorem isGauged_gaugeHom_sourceInv (e : Q.I₁) :
    IsGauged (gaugeHom hS) (S (Q.s e)) (S' (Q.s e)) (genSourceInv q Q d e) :=
  Matrix.ext fun i j => localizedLift_genSourceInv _ _ e i j

theorem isGauged_gaugeHom_targetInv (e : Q.I₁) :
    IsGauged (gaugeHom hS) (S (Q.t e)) (S' (Q.t e)) (genTargetInv q Q d e) :=
  Matrix.ext fun i j => localizedLift_genTargetInv _ _ e i j

/-- Exchanged families related by transposition and inversion contract. -/
theorem contraction_gaugeHom {U U' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) (Matrix n n k)}
    (hU : IsExchangeFamily d q U U') (hT : ∀ w, (S w).map Matrix.transpose = U' w) :
    contractionSubalgebra (gaugeHom hS) (gaugeHom hU) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun a => ?_
  induction a using localizedInduction with
  | scalar r => exact Subalgebra.algebraMap_mem _ r
  | gen x i j =>
    exact (isGauged_gaugeHom_gen hS x).mem_contractionSubalgebra (isGauged_gaugeHom_gen hU x)
      (hT _ ▸ hU.inv_mul _) (hT _ ▸ hU.mul_inv _) (hT _) (hS.mul_inv _) (hS.inv_mul _) i j
  | sourceInv e i j =>
    exact (isGauged_gaugeHom_sourceInv hS e).mem_contractionSubalgebra
      (isGauged_gaugeHom_sourceInv hU e)
      (hT _ ▸ hU.inv_mul _) (hT _ ▸ hU.mul_inv _) (hT _) (hS.mul_inv _) (hS.inv_mul _) i j
  | targetInv e i j =>
    exact (isGauged_gaugeHom_targetInv hS e).mem_contractionSubalgebra
      (isGauged_gaugeHom_targetInv hU e)
      (hT _ ▸ hU.inv_mul _) (hT _ ▸ hU.mul_inv _) (hT _) (hS.mul_inv _) (hS.inv_mul _) i j
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb => exact mul_mem ha hb

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Blocks intertwined at every vertex give intertwined homomorphisms. -/
theorem intertwine_gaugeHom {T T' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) (Matrix m m k)}
    (hT : IsExchangeFamily d q T T') (M : Matrix (n × m) (n × m) k)
    (hM : ∀ x i j, M * ((S x).map (pairLeft (k := k) n m k) *
        (T x).map (pairRight (k := k) n m k)) i j =
      ((T x).map (pairRight (k := k) n m k) * (S x).map (pairLeft (k := k) n m k)) i j * M) :
    intertwineSubalgebra M (doubleHom (gaugeHom hS) (gaugeHom hT))
      ((Matrix.reindexAlgEquiv k _ (Equiv.prodComm m n)).toAlgHom.comp
        (doubleHom (gaugeHom hT) (gaugeHom hS))) = ⊤ := by
  have hM' : ∀ x i j, M * ((T' x).map (pairRight (k := k) n m k) *
        (S' x).map (pairLeft (k := k) n m k)) i j =
      ((S' x).map (pairLeft (k := k) n m k) * (T' x).map (pairRight (k := k) n m k)) i j * M := by
    intro x i j
    have e : Matrix.diagonal (fun _ => M) * ((S x).map (pairLeft (k := k) n m k) *
          (T x).map (pairRight (k := k) n m k)) =
        (T x).map (pairRight (k := k) n m k) * (S x).map (pairLeft (k := k) n m k) *
          Matrix.diagonal fun _ => M :=
      Matrix.ext fun a b => by rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; exact hM x a b
    have key : ∀ {X Y X' Y' D : Matrix (Fin (d x)) (Fin (d x)) (Matrix (n × m) (n × m) k)},
        D * X = Y * D → X * X' = 1 → Y' * Y = 1 → D * X' = Y' * D := fun {X Y X' Y' D} h h1 h2 => by
      calc D * X' = Y' * Y * D * X' := by rw [h2, one_mul]
        _ = Y' * D := by rw [mul_assoc Y', ← h, mul_assoc Y', mul_assoc D, h1, mul_one]
    have e' := key (X' := (T' x).map (pairRight (k := k) n m k) *
        (S' x).map (pairLeft (k := k) n m k))
      (Y' := (S' x).map (pairLeft (k := k) n m k) * (T' x).map (pairRight (k := k) n m k)) e
      (by rw [mul_assoc, ← mul_assoc ((T x).map _), ← Matrix.map_mul, hT.mul_inv, map_one_matrix,
        one_mul, ← Matrix.map_mul, hS.mul_inv, map_one_matrix])
      (by rw [mul_assoc, ← mul_assoc ((T' x).map _), ← Matrix.map_mul, hT.inv_mul, map_one_matrix,
        one_mul, ← Matrix.map_mul, hS.inv_mul, map_one_matrix])
    have := congrFun (congrFun e' i) j
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
  refine Algebra.eq_top_iff.2 fun a => ?_
  induction a using localizedInduction with
  | scalar r => exact Subalgebra.algebraMap_mem _ r
  | gen x i j =>
    exact (isGauged_gaugeHom_gen hS x).mem_intertwineSubalgebra (isGauged_gaugeHom_gen hT x) M
      (hM _) (hM' _) i j
  | sourceInv e i j =>
    exact (isGauged_gaugeHom_sourceInv hS e).mem_intertwineSubalgebra
      (isGauged_gaugeHom_sourceInv hT e) M (hM _) (hM' _) i j
  | targetInv e i j =>
    exact (isGauged_gaugeHom_targetInv hS e).mem_intertwineSubalgebra
      (isGauged_gaugeHom_targetInv hT e) M (hM _) (hM' _) i j
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb => exact mul_mem ha hb

end GaugeHom

section Psi

variable {k : Type*} [Field k] {q : kˣ} {V : Type*} [DecidableEq V] (d : V → ℕ)

theorem isExchangeFamily_glBlock (v : V) (σ : Bool) :
    IsExchangeFamily d q (vertexFamily d v (glBlock q (d v) σ))
      (vertexFamily d v (glBlock q⁻¹ (d v) σ)) := by
  refine isExchangeFamily_vertexFamily d v ⟨?_, rMat_mul_inv q _, rMat_inv_mul q _,
    glBlock_mul_inv q _ σ, glBlock_inv_mul q _ σ, glBlock_mul_inv q _ σ, glBlock_inv_mul q _ σ⟩
  cases σ
  exacts [glBlock_exchange_false q _, glBlock_exchange_true q _]

theorem isExchangeFamily_dualBlock (v : V) (σ : Bool) :
    IsExchangeFamily d q (vertexFamily d v (dualBlock q (d v) σ))
      (vertexFamily d v (transposedBlock q (d v) σ)) :=
  isExchangeFamily_vertexFamily d v (exch_dualBlock σ σ (Or.inl rfl))

theorem map_transpose_vertexFamily (v w : V) (σ : Bool) :
    (vertexFamily d v (glBlock q (d v) σ) w).map Matrix.transpose =
      vertexFamily d v (transposedBlock q (d v) σ) w := by
  by_cases h : w = v
  · subst h; simp [transposedBlock]
  · rw [vertexFamily_ne d v _ h, vertexFamily_ne d v _ h]
    exact Matrix.map_one _ Matrix.transpose_zero Matrix.transpose_one

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]

variable (q Q) in
/-- The homomorphism `Λ^σ_v` of the block form `σ` at the vertex `v`. -/
def lambdaHom (d : Q.I₀ → ℕ) (v : Q.I₀) (σ : Bool) : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
    Matrix (Fin (d v)) (Fin (d v)) (LocalizedQuantumQuiverAlgebra q Q d) :=
  gaugeHom (isExchangeFamily_glBlock d v σ)

variable (q Q) in
/-- The homomorphism of the dual blocks at the vertex `v`. -/
def lambdaDualHom (d : Q.I₀ → ℕ) (v : Q.I₀) (σ : Bool) : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
    Matrix (Fin (d v)) (Fin (d v)) (LocalizedQuantumQuiverAlgebra q Q d) :=
  gaugeHom (isExchangeFamily_dualBlock d v σ)

set_option backward.isDefEq.respectTransparency false

variable (q Q) in
/-- The operators `f ↦ (Λ^σ_w f)_ab`. -/
def psi (d : Q.I₀ → ℕ) (σ : Bool) (w : Q.I₀) :
    Matrix (Fin (d w)) (Fin (d w)) (Module.End k (LocalizedQuantumQuiverAlgebra q Q d)) :=
  entryOp (lambdaHom q Q d w σ)

variable (q Q) in
/-- The inverse of `psi`. -/
def psiInv (d : Q.I₀ → ℕ) (σ : Bool) (w : Q.I₀) :
    Matrix (Fin (d w)) (Fin (d w)) (Module.End k (LocalizedQuantumQuiverAlgebra q Q d)) :=
  entryOpT (lambdaDualHom q Q d w σ)

variable (d : Q.I₀ → ℕ)

theorem contraction_lambdaHom (v : Q.I₀) (σ : Bool) :
    contractionSubalgebra (lambdaHom q Q d v σ) (lambdaDualHom q Q d v σ) = ⊤ :=
  contraction_gaugeHom _ _ fun w => map_transpose_vertexFamily d v w σ

theorem psi_mul_psiInv (σ : Bool) (w : Q.I₀) : psi q Q d σ w * psiInv q Q d σ w = 1 :=
  entryOp_mul_entryOpT (contraction_lambdaHom d w σ)

theorem psiInv_mul_psi (σ : Bool) (w : Q.I₀) : psiInv q Q d σ w * psi q Q d σ w = 1 :=
  entryOpT_mul_entryOp (contraction_lambdaHom d w σ)

theorem psi_apply_one (σ : Bool) (w : Q.I₀) (a b : Fin (d w)) :
    psi q Q d σ w a b 1 = if a = b then 1 else 0 := by
  rw [psi, entryOp_apply_one, Matrix.one_apply]

theorem psiInv_apply_one (σ : Bool) (w : Q.I₀) (a b : Fin (d w)) :
    psiInv q Q d σ w a b 1 = if a = b then 1 else 0 := by
  rw [psiInv, entryOpT_apply_one, Matrix.one_apply]

/-- `R Ψ₂ Ψ₁ = Ψ₁ Ψ₂ R` for two signs at two vertices, the first equal to the second or positive
at a common vertex. -/
theorem psi_exchange (σ₁ σ₂ : Bool) (v w : Q.I₀) (h : σ₁ = σ₂ ∨ σ₁ = true) :
    vertexRMatrix q d v w * legTwo (d v) (psi q Q d σ₂ w) * legOne (psi q Q d σ₁ v) (d w) =
      legOne (psi q Q d σ₁ v) (d w) * legTwo (d v) (psi q Q d σ₂ w) * vertexRMatrix q d v w := by
  have hR : (vertexRMatrix q d v w : Matrix _ _ (Module.End k (LocalizedQuantumQuiverAlgebra q Q d)))
      = (vertexRMatrix q d v w : Matrix _ _ k).map (algebraMap k _) :=
    (map_vertexRMatrix (Algebra.ofId k _) d v w).symm
  rw [hR]
  refine entryOp_exchange (intertwine_gaugeHom _ _ _ fun x i j => ?_)
  by_cases hvw : v = w
  · subst hvw
    rw [vertexRMatrix_self]
    by_cases hxv : x = v
    · subst hxv
      have e := glBlock_pair_exchange q σ₁ σ₂ h i j
      have h1 : ∀ Z : Matrix (Fin (d x)) (Fin (d x)) k,
          pairLeft (k := k) (Fin (d x)) (Fin (d x)) k Z = Z ⊗ₖ (1 : Matrix _ _ k) := fun Z => by
        ext a b; simp [pairLeft_apply, kroneckerMap_apply, Matrix.one_apply]
      have h2 : ∀ Z : Matrix (Fin (d x)) (Fin (d x)) k,
          pairRight (k := k) (Fin (d x)) (Fin (d x)) k Z = (1 : Matrix _ _ k) ⊗ₖ Z := fun Z => by
        ext a b; simp [pairRight_apply, kroneckerMap_apply, Matrix.one_apply]
      simpa only [vertexFamily_self, show rMat q (d x) = glRMatrix q (d x) from Matrix.ext fun _ _ => rfl,
        funext h1, funext h2] using e
    · simp only [vertexFamily_ne d _ _ hxv, map_one_matrix, Matrix.one_mul]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · rw [vertexRMatrix_ne q d hvw, Matrix.one_mul, Matrix.mul_one]
    by_cases hxv : x = v
    · subst hxv
      simp [vertexFamily_ne d _ _ hvw, Matrix.map_one]
    · simp [vertexFamily_ne d _ _ hxv, Matrix.map_one]

/-- The operators of one sign form an exchanged family. -/
theorem isExchangeFamily_psi (σ : Bool) :
    IsExchangeFamily d q (psi q Q d σ) (psiInv q Q d σ) :=
  ⟨psi_mul_psiInv d σ, psiInv_mul_psi d σ, fun v w => psi_exchange d σ σ v w (Or.inl rfl)⟩

end Psi

end QuantumGroup.QuiverFrobenius

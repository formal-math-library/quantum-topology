/-
The matrix `C` is central and commutes with the partner of a loop.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance

/-!
# Centrality of `C`

If a matrix `X` intertwines two block gauge transforms of a reflection matrix, then it does so on
the whole algebra, and as both transforms fix `C` its entries commute with those of `C`.  The
reflection equation gives this for the matrix itself, the mixed loop relation for the partner of
a loop.

* `QuantumGroup.QuiverFrobenius.blockPairLift`, `blockLift`: the block gauge transforms.
* `QuantumGroup.QuiverFrobenius.commute_reflectionCoeff`: the criterion.
* `QuantumGroup.QuiverFrobenius.reflectionCoeff_mem_center`: `C` is central.
* `QuantumGroup.QuiverFrobenius.IsLoopPair.commute_reflectionCoeff_left`,
  `IsLoopPair.commute_reflectionCoeff_right`: the two matrices of a loop.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

section Unblock

variable (k N B) in
/-- A matrix of blocks as a matrix on pairs, the inner index first. -/
def unblock : Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) B) →ₐ[k]
    Matrix (Fin N × Fin N) (Fin N × Fin N) B :=
  (Matrix.reindexAlgEquiv k B (Equiv.prodComm (Fin N) (Fin N))).toAlgHom.comp
    (Matrix.compAlgEquiv (Fin N) (Fin N) B k).toAlgHom

/-- The entries of the unblocked matrix. -/
theorem unblock_apply (Z : Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) B))
    (x y : Fin N × Fin N) : unblock k N B Z x y = Z x.2 y.2 x.1 y.1 := rfl

/-- Forgetting the block structure of a matrix is injective. -/
theorem unblock_injective : Function.Injective (unblock k N B) := fun _ _ h =>
  Matrix.ext fun i j => Matrix.ext fun a b => congrFun (congrFun h (a, i)) (b, j)

/-- Unblocked scalar blocks. -/
theorem unblock_scalarBlocks (p : kˣ) (σ : Bool) :
    unblock k N B (scalarBlocks B (glBlock p⁻¹ N σ)) = (crossR p N σ).map (algebraMap k B) := by
  rw [glBlock_inv_eq_toBlock]
  rfl

/-- Unblocked scalar entries. -/
theorem unblock_map_scalar (A : Matrix (Fin N) (Fin N) B) :
    unblock k N B (A.map (Matrix.scalarAlgHom (Fin N) k)) = legTwo N A := by
  ext x y
  rw [unblock_apply]
  show (Matrix.diagonal fun _ : Fin N => A x.2 y.2) x.1 y.1 = _
  simp [Matrix.diagonal_apply, Matrix.one_apply, ite_mul]

/-- An unblocked diagonal. -/
theorem unblock_diagonal (A : Matrix (Fin N) (Fin N) B) :
    unblock k N B (Matrix.diagonal fun _ => A) = legOne A N := by
  ext x y
  rw [unblock_apply]
  by_cases h : x.2 = y.2 <;> simp [h, Matrix.one_apply]

end Unblock

section BlockLift

section Pair

variable (f : ReflectionAlgebra q N →ₐ[k] B) {n : Type*} [Fintype n] [DecidableEq n]
  {S S' T T' : Matrix (Fin N) (Fin N) (Matrix n n k)}
  (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S') (hT : Exch (rMat q N) (rMat q⁻¹ N) T T' T T')
  (hm : Exch (rMat q N) (rMat q⁻¹ N) T T' S S')

/-- The homomorphism `A ↦ S A T'` of two exchanged matrices of scalar blocks. -/
def blockPairLift : ReflectionAlgebra q N →ₐ[k] Matrix n n B :=
  reflectionLift
    (scalarBlocks B S * ((reflGen q N).map f).map (Matrix.scalarAlgHom n k) * scalarBlocks B T')
    (scalarBlocks B T * ((reflInv q N).map f).map (Matrix.scalarAlgHom n k) * scalarBlocks B S')
    (reflection_gauge (((isReflection_reflGen q).1.map q f).map q (Matrix.scalarAlgHom n k))
      (exch_scalarBlocks hS) (exch_scalarBlocks hm) (exch_scalarBlocks hT).inv
      (fun _ _ _ _ => scalarAlgHom_comm _ _) (fun _ _ _ _ => scalarAlgHom_comm _ _)
      (fun _ _ _ _ => scalarAlgHom_comm _ _) (fun _ _ _ _ => scalarAlgHom_comm _ _))
    (by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (scalarBlocks B T'), blockMap_mul_blockMap hT.t'_mul,
        Matrix.one_mul, ← Matrix.mul_assoc (((reflGen q N).map f).map _), ← Matrix.map_mul,
        (reflGen_map_mul f).1, map_one_matrix, Matrix.one_mul, blockMap_mul_blockMap hS.t_mul])
    (by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (scalarBlocks B S'), blockMap_mul_blockMap hS.t'_mul,
        Matrix.one_mul, ← Matrix.mul_assoc (((reflInv q N).map f).map _), ← Matrix.map_mul,
        (reflGen_map_mul f).2, map_one_matrix, Matrix.one_mul, blockMap_mul_blockMap hT.t_mul])

/-- A block pair transforms the generating matrix by `S`, `T'`. -/
theorem blockPairLift_map_gen :
    (reflGen q N).map (blockPairLift f hS hT hm) =
      scalarBlocks B S * ((reflGen q N).map f).map (Matrix.scalarAlgHom n k) * scalarBlocks B T' :=
  Matrix.ext fun i j => reflectionLift_gen _ _ _ i j

/-- A block pair transforms the inverse matrix by `T`, `S'`. -/
theorem blockPairLift_map_inv :
    (reflInv q N).map (blockPairLift f hS hT hm) =
      scalarBlocks B T * ((reflInv q N).map f).map (Matrix.scalarAlgHom n k) * scalarBlocks B S' :=
  Matrix.ext fun i j => reflectionLift_inv _ _ _ i j

end Pair

variable (f : ReflectionAlgebra q N →ₐ[k] B) (σ τ : Bool) (h : σ = τ ∨ σ = true)

/-- The homomorphism `A ↦ S^σ A S^τ⁻¹` into matrices. -/
def blockLift : ReflectionAlgebra q N →ₐ[k] Matrix (Fin N) (Fin N) B :=
  blockPairLift f (exch_glBlock q σ σ (Or.inl rfl)) (exch_glBlock q τ τ (Or.inl rfl))
    (exch_glBlock q τ σ h)

/-- The value of a block transform on the generating matrix. -/
theorem blockLift_map_gen :
    (reflGen q N).map (blockLift f σ τ h) = scalarBlocks B (glBlock q N σ) *
      ((reflGen q N).map f).map (Matrix.scalarAlgHom (Fin N) k) *
        scalarBlocks B (glBlock q⁻¹ N τ) :=
  blockPairLift_map_gen _ _ _ _

/-- The block transforms fix `C`. -/
theorem blockLift_reflectionCoeff (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (i j : Fin N) : blockLift f σ τ h (reflectionCoeff q N ℓ i j) =
      Matrix.scalarAlgHom (Fin N) k (f (reflectionCoeff q N ℓ i j)) :=
  map_reflectionCoeff_blocks hq hℓ hℓ1 f _ h (blockLift_map_gen f σ τ h) i j

/-- The unblocked value of a block transform. -/
theorem unblock_blockLift_gen :
    unblock k N B ((reflGen q N).map (blockLift f σ τ h)) =
      (crossR q⁻¹ N σ).map (algebraMap k B) * legTwo N ((reflGen q N).map f) *
        (crossR q N τ).map (algebraMap k B) := by
  rw [blockLift_map_gen, map_mul, map_mul, unblock_map_scalar, unblock_scalarBlocks]
  congr 2
  rw [← unblock_scalarBlocks, inv_inv]

end BlockLift

/-- **The criterion**: if `X` intertwines two block transforms on the generating matrix, its
entries commute with those of `C`. -/
theorem commute_reflectionCoeff (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f : ReflectionAlgebra q N →ₐ[k] B) (X : Matrix (Fin N) (Fin N) B) {σ₁ τ₁ σ₂ τ₂ : Bool}
    (h₁ : σ₁ = τ₁ ∨ σ₁ = true) (h₂ : σ₂ = τ₂ ∨ σ₂ = true)
    (hX : legOne X N * ((crossR q⁻¹ N σ₁).map (algebraMap k B) * legTwo N ((reflGen q N).map f) *
        (crossR q N τ₁).map (algebraMap k B)) =
      (crossR q⁻¹ N σ₂).map (algebraMap k B) * legTwo N ((reflGen q N).map f) *
        (crossR q N τ₂).map (algebraMap k B) * legOne X N) (i j a b : Fin N) :
    Commute (f (reflectionCoeff q N ℓ i j)) (X a b) := by
  set D := Matrix.diagonal fun _ : Fin N => X
  set g₁ := blockLift f σ₁ τ₁ h₁
  set g₂ := blockLift f σ₂ τ₂ h₂
  have e : D * (reflGen q N).map g₁ = (reflGen q N).map g₂ * D := unblock_injective (k := k) (by
    rw [map_mul, map_mul, unblock_diagonal, unblock_blockLift_gen, unblock_blockLift_gen, hX])
  have e' : D * (reflInv q N).map g₁ = (reflInv q N).map g₂ * D :=
    calc D * (reflInv q N).map g₁
        = (reflInv q N).map g₂ * ((reflGen q N).map g₂ * D) * (reflInv q N).map g₁ := by
          rw [← Matrix.mul_assoc ((reflInv q N).map g₂), (reflGen_map_mul g₂).2, Matrix.one_mul]
      _ = _ := by rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, (reflGen_map_mul g₁).1,
                    Matrix.mul_one]
  have key : ∀ r, X * g₁ r = g₂ r * X := reflection_induction (S :=
    { carrier := {r | X * g₁ r = g₂ r * X}
      mul_mem' := fun {r s} (hr : _ = _) (hs : _ = _) => by
        show X * g₁ (r * s) = g₂ (r * s) * X
        rw [map_mul, map_mul, ← mul_assoc, hr, mul_assoc, hs, mul_assoc]
      add_mem' := fun {r s} (hr : _ = _) (hs : _ = _) => by
        show X * g₁ (r + s) = g₂ (r + s) * X
        rw [map_add, map_add, mul_add, hr, hs, add_mul]
      algebraMap_mem' := fun t => by
        show X * g₁ (algebraMap k _ t) = g₂ (algebraMap k _ t) * X
        rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes] })
    (fun i j => by simpa [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      using congrFun (congrFun e i) j)
    (fun i j => by simpa [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      using congrFun (congrFun e' i) j)
  have hC := key (reflectionCoeff q N ℓ i j)
  rw [blockLift_reflectionCoeff f σ₁ τ₁ h₁ hq hℓ hℓ1,
    blockLift_reflectionCoeff f σ₂ τ₂ h₂ hq hℓ hℓ1] at hC
  have hab := congrFun (congrFun hC a) b
  simpa [Matrix.scalarAlgHom, Matrix.diagonal_mul, Matrix.mul_diagonal, commute_iff_eq]
    using hab.symm

/-- `C` commutes with the entries of the matrix. -/
theorem commute_reflectionCoeff_self (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (f : ReflectionAlgebra q N →ₐ[k] B) (i j a b : Fin N) :
    Commute (f (reflectionCoeff q N ℓ i j)) (f (reflGen q N a b)) := by
  set A := (reflGen q N).map f
  refine commute_reflectionCoeff hq hℓ hℓ1 f A (σ₁ := true) (τ₁ := true) (σ₂ := false)
    (τ₂ := false) (Or.inl rfl) (Or.inl rfl) ?_ i j a b
  have h : rMat21 q N * legOne A N * rMat q N * legTwo N A =
      legTwo N A * rMat21 q N * legOne A N * rMat q N := (isReflection_reflGen q).1.map q f
  simp only [crossR, inv_inv]
  show legOne A N * ((rMat q N : Matrix _ _ B) * legTwo N A * (rMat q⁻¹ N : Matrix _ _ B)) =
    (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N A * (rMat21 q N : Matrix _ _ B) * legOne A N
  calc _ = (rMat21 q⁻¹ N : Matrix _ _ B) *
        (rMat21 q N * legOne A N * rMat q N * legTwo N A) * rMat q⁻¹ N := by
        simp only [← Matrix.mul_assoc, rMat21_inv_mul, Matrix.one_mul]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc, rMat_mul_inv, Matrix.mul_one]

/-- **`C` is central.** -/
theorem reflectionCoeff_mem_center (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (i j : Fin N) :
    reflectionCoeff q N ℓ i j ∈ Subalgebra.center k (ReflectionAlgebra q N) := by
  have hg : ∀ a b, Commute (reflectionCoeff q N ℓ i j) (reflGen q N a b) :=
    commute_reflectionCoeff_self hq hℓ hℓ1 (AlgHom.id k _) i j
  obtain ⟨-, h₁, h₂⟩ := isReflection_reflGen (N := N) q
  have hall : ∀ x, x ∈ Subalgebra.centralizer k
      ({reflectionCoeff q N ℓ i j} : Set (ReflectionAlgebra q N)) :=
    reflection_induction (fun a b => by simpa [Subalgebra.mem_centralizer_iff] using (hg a b).eq)
      fun a b => by
        simpa [Subalgebra.mem_centralizer_iff] using (commute_inverse_entry h₁ h₂ hg a b).eq
  rw [Subalgebra.mem_center_iff]
  intro x
  exact (((Subalgebra.mem_centralizer_iff k).1 (hall x)) _ rfl).symm

variable {A D : Matrix (Fin N) (Fin N) B}

/-- In a loop `C (A)` commutes with `D`. -/
theorem IsLoopPair.commute_reflectionCoeff_left (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) (h : IsLoopPair q A D) (f : ReflectionAlgebra q N →ₐ[k] B)
    (hf : (reflGen q N).map f = A) (i j a b : Fin N) :
    Commute (f (reflectionCoeff q N ℓ i j)) (D a b) := by
  refine commute_reflectionCoeff hq hℓ hℓ1 f D (σ₁ := true) (τ₁ := false) (σ₂ := false)
    (τ₂ := false) (Or.inr rfl) (Or.inl rfl) ?_ i j a b
  simp only [crossR, inv_inv, hf]
  show legOne D N * ((rMat q N : Matrix _ _ B) * legTwo N A * (rMat21 q N : Matrix _ _ B)) =
    (rMat21 q⁻¹ N : Matrix _ _ B) * legTwo N A * (rMat21 q N : Matrix _ _ B) * legOne D N
  calc _ = (rMat21 q⁻¹ N : Matrix _ _ B) *
        (rMat21 q N * legOne D N * rMat q N * legTwo N A) * rMat21 q N := by
        simp only [← Matrix.mul_assoc, rMat21_inv_mul, Matrix.one_mul]
    _ = _ := by rw [h.da]; simp only [Matrix.mul_assoc, rMat21_inv_mul, Matrix.mul_one]

/-- In a loop `C (D)` commutes with `A`. -/
theorem IsLoopPair.commute_reflectionCoeff_right (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) (h : IsLoopPair q A D) (f : ReflectionAlgebra q N →ₐ[k] B)
    (hf : (reflGen q N).map f = D) (i j a b : Fin N) :
    Commute (f (reflectionCoeff q N ℓ i j)) (A a b) := by
  refine commute_reflectionCoeff hq hℓ hℓ1 f A (σ₁ := true) (τ₁ := true) (σ₂ := true)
    (τ₂ := false) (Or.inl rfl) (Or.inr rfl) ?_ i j a b
  simp only [crossR, inv_inv, hf]
  have e := congrArg (fun X => X.submatrix Prod.swap Prod.swap) h.da
  simp only [← Equiv.coe_prodComm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm _ _) _] at e
  simp only [Equiv.coe_prodComm, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
    Matrix.submatrix_submatrix, Prod.swap_swap_eq, Matrix.submatrix_id_id] at e
  show legOne A N * ((rMat q N : Matrix _ _ B) * legTwo N D * (rMat q⁻¹ N : Matrix _ _ B)) =
    (rMat q N : Matrix _ _ B) * legTwo N D * (rMat21 q N : Matrix _ _ B) * legOne A N
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact e.symm

end QuantumGroup.QuiverFrobenius

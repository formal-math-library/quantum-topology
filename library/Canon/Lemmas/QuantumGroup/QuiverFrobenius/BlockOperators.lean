/-
Operator matrices of homomorphisms given on matrices by blocks of scalars.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OperatorMatrix

/-!
# Homomorphisms transforming a matrix by scalar blocks

A homomorphism `Λ : A → Matrix n n A` transforms a matrix `W` over `A` by blocks `S`, `S'` of
scalar `n × n` matrices if `Λ` sends `W` entrywise to `S W S'`.  For such matrices the contraction
and exchange of operator matrices are identities between blocks.

* `QuantumGroup.QuiverFrobenius.IsGauged`: `Λ` transforms `W` by `S`, `S'`.
* `QuantumGroup.QuiverFrobenius.IsGauged.mem_contractionSubalgebra`,
  `IsGauged.mem_intertwineSubalgebra`: the identities on the entries of `W`.
-/

noncomputable section

open Matrix

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {n m r c : Type*}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [Fintype c]
  [DecidableEq c]

variable (A) in
/-- Blocks of scalars as blocks over `A`. -/
abbrev scalarBlocks {r c : Type*} (S : Matrix r c (Matrix n n k)) : Matrix r c (Matrix n n A) :=
  S.map (Algebra.ofId k A).mapMatrix

/-- `Λ` sends the matrix `W` entrywise to `S W S'`. -/
def IsGauged (Λ : A →ₐ[k] Matrix n n A) (S : Matrix r r (Matrix n n k))
    (S' : Matrix c c (Matrix n n k)) (W : Matrix r c A) : Prop :=
  W.map Λ = scalarBlocks A S * W.map (Matrix.scalarAlgHom n k) * scalarBlocks A S'

theorem scalarAlgHom_comm (Z : Matrix n n k) (z : A) :
    Commute (Matrix.scalarAlgHom n k z) ((Algebra.ofId k A).mapMatrix Z) := by
  ext a b
  simp [Matrix.scalarAlgHom, Matrix.diagonal_mul, Matrix.mul_diagonal, Algebra.commutes]

omit [DecidableEq r] [DecidableEq c] in
theorem IsGauged.apply {Λ : A →ₐ[k] Matrix n n A} {S : Matrix r r (Matrix n n k)}
    {S' : Matrix c c (Matrix n n k)} {W : Matrix r c A} (h : IsGauged Λ S S' W) (i : r) (j : c)
    (a b : n) : Λ (W i j) a b = ∑ u, ∑ w, (S i u * S' w j) a b • W u w := by
  have e := congrFun (congrFun (congrFun (congrFun h i) j) a) b
  rw [Matrix.map_apply] at e
  rw [e, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_apply (M := scalarBlocks A S), Finset.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [scalarBlocks, Matrix.map_apply]
  rw [← (scalarAlgHom_comm (S i u) (W u w)).eq, mul_assoc, ← map_mul]
  rw [show Matrix.scalarAlgHom n k (W u w) = Matrix.diagonal fun _ => W u w from rfl,
    Matrix.diagonal_mul, AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.ofId_apply,
    Algebra.smul_def, Algebra.commutes]

omit [DecidableEq n] [DecidableEq r] [DecidableEq c] in
theorem sum_smul_sum {B : Type*} [AddCommGroup B] [Module k B] (P : n → r → c → k)
    (Q : n → r → c → r → c → k) (W : r → c → B) :
    ∑ x, ∑ y, ∑ z, P x y z • ∑ u, ∑ w, Q x y z u w • W u w =
      ∑ u, ∑ w, (∑ y, ∑ z, ∑ x, P x y z * Q x y z u w) • W u w := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.1, p.2.2.2.2, p.2.1, p.2.2.1, p.1),
      fun p => (p.2.2.2.2, p.2.2.1, p.2.2.2.1, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

variable {Λ Λ' : A →ₐ[k] Matrix n n A} {S U : Matrix r r (Matrix n n k)}
  {S' T U' : Matrix c c (Matrix n n k)} {W : Matrix r c A}

/-- Homomorphisms transforming `W` by `(S, T⁻¹)` and by the inverse transposed blocks
`((Sᵗ)⁻¹, Tᵗ)` contract on the entries of `W`. -/
theorem IsGauged.mem_contractionSubalgebra (h : IsGauged Λ S S' W) (h' : IsGauged Λ' U U' W)
    (hUS : S.map Matrix.transpose * U = 1) (hSU : U * S.map Matrix.transpose = 1)
    (hT : T.map Matrix.transpose = U') (hTS : T * S' = 1) (hST : S' * T = 1) (i : r) (j : c) :
    W i j ∈ contractionSubalgebra Λ Λ' := by
  subst hT
  have e₁ : ∀ u, ∑ y, (U y u)ᵀ * S i y = (1 : Matrix r r (Matrix n n k)) i u := fun u => by
    have := congrArg Matrix.transpose (congrFun (congrFun hUS i) u)
    rw [Matrix.mul_apply, Matrix.transpose_sum] at this
    refine Eq.trans ?_ (this.trans ?_)
    · simp [Matrix.transpose_mul]
    · simp [Matrix.one_apply, apply_ite Matrix.transpose]
  have e₂ : ∀ u, ∑ y, S y u * (U i y)ᵀ = (1 : Matrix r r (Matrix n n k)) i u := fun u => by
    have := congrArg Matrix.transpose (congrFun (congrFun hSU i) u)
    rw [Matrix.mul_apply, Matrix.transpose_sum] at this
    refine Eq.trans ?_ (this.trans ?_)
    · simp [Matrix.transpose_mul]
    · simp [Matrix.one_apply, apply_ite Matrix.transpose]
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · calc ∑ x, Λ' (Λ (W i j) x b) x a
        = ∑ x, ∑ y, ∑ z, (S i y * S' z j) x b • ∑ u, ∑ w,
            (U y u * T.map Matrix.transpose w z) x a • W u w := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [h.apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, h'.apply]
      _ = ∑ u, ∑ w, (∑ z, T w z * (∑ y, (U y u)ᵀ * S i y) * S' z j) a b • W u w := by
          refine (sum_smul_sum _ _ _).trans ?_
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
          congr 1
          simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [show T w z * ((U y u)ᵀ * S i y) * S' z j =
            (U y u * T.map Matrix.transpose w z)ᵀ * (S i y * S' z j) by
              simp [Matrix.transpose_mul, mul_assoc], Matrix.mul_apply]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = if a = b then W i j else 0 := by
          simp only [e₁, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_irrel, Finset.sum_const_zero, apply_ite (fun Z : Matrix n n k => Z a b)]
          rw [Finset.sum_eq_single i (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
          simp only [if_true, ← Matrix.mul_apply, hTS, Matrix.one_apply,
            apply_ite (fun Z : Matrix n n k => Z a b), Matrix.zero_apply, ite_smul, zero_smul,
            one_smul]
          simp
  · calc ∑ x, Λ (Λ' (W i j) b x) a x
        = ∑ x, ∑ y, ∑ z, (U i y * T.map Matrix.transpose z j) b x • ∑ u, ∑ w,
            (S y u * S' w z) a x • W u w := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [h'.apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, h.apply]
      _ = ∑ u, ∑ w, (∑ y, S y u * (∑ z, S' w z * T z j) * (U i y)ᵀ) a b • W u w := by
          refine (sum_smul_sum _ _ _).trans ?_
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
          congr 1
          simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          rw [show S y u * (S' w z * T z j) * (U i y)ᵀ =
            (S y u * S' w z) * (U i y * T.map Matrix.transpose z j)ᵀ by
              simp [Matrix.transpose_mul, mul_assoc], Matrix.mul_apply]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = if a = b then W i j else 0 := by
          simp only [← Matrix.mul_apply, hST, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, e₂,
            apply_ite (fun Z : Matrix n n k => Z a b), Matrix.zero_apply, ite_smul, zero_smul,
            one_smul]
          simp

section Exchange

/-- A matrix on the first of two legs of pairs. -/
def pairLeft (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (R : Type*)
    [Ring R] [Algebra k R] : Matrix n n R →ₐ[k] Matrix (n × m) (n × m) R :=
  (Matrix.compAlgEquiv n m R k).toAlgHom.comp (Matrix.scalarAlgHom m k).mapMatrix

/-- A matrix on the second of two legs of pairs. -/
def pairRight (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (R : Type*)
    [Ring R] [Algebra k R] : Matrix m m R →ₐ[k] Matrix (n × m) (n × m) R :=
  (Matrix.compAlgEquiv n m R k).toAlgHom.comp (Matrix.scalarAlgHom n k)

theorem pairLeft_apply {R : Type*} [Ring R] [Algebra k R] (Z : Matrix n n R) (x y : n × m) :
    pairLeft (k := k) n m R Z x y = if x.2 = y.2 then Z x.1 y.1 else 0 := by
  show (Matrix.diagonal fun _ : m => Z x.1 y.1) x.2 y.2 = _
  rw [Matrix.diagonal_apply]

theorem pairRight_apply {R : Type*} [Ring R] [Algebra k R] (Z : Matrix m m R) (x y : n × m) :
    pairRight (k := k) n m R Z x y = if x.1 = y.1 then Z x.2 y.2 else 0 := by
  show (Matrix.diagonal fun _ : n => Z) x.1 y.1 x.2 y.2 = _
  rw [Matrix.diagonal_apply]
  split_ifs <;> rfl

theorem scalarBlocks_map_double {i j : Type*} (Λ : A →ₐ[k] Matrix m m A)
    (Z : Matrix i j (Matrix n n k)) :
    (scalarBlocks A Z).map ((Matrix.compAlgEquiv n m A k).toAlgHom.comp Λ.mapMatrix) =
      scalarBlocks A (Z.map (pairLeft (k := k) n m k)) := by
  refine Matrix.ext fun a b => Matrix.ext fun x y => ?_
  show Λ (algebraMap k A (Z a b x.1 y.1)) x.2 y.2 =
    algebraMap k A (pairLeft (k := k) n m k (Z a b) x y)
  rw [pairLeft_apply, AlgHom.commutes, Matrix.algebraMap_matrix_apply,
    apply_ite (algebraMap k A), map_zero]

theorem scalarBlocks_map_pairRight {i j : Type*} (Z : Matrix i j (Matrix m m k)) :
    (scalarBlocks A Z).map (pairRight (k := k) n m A) =
      scalarBlocks A (Z.map (pairRight (k := k) n m k)) := by
  refine Matrix.ext fun a b => Matrix.ext fun x y => ?_
  show pairRight (k := k) n m A ((Z a b).map (algebraMap k A)) x y =
    algebraMap k A (pairRight (k := k) n m k (Z a b) x y)
  rw [pairRight_apply, pairRight_apply, apply_ite (algebraMap k A), map_zero, Matrix.map_apply]

theorem scalarBlocks_map_reindex {a b : Type*} (Z : Matrix a b (Matrix (m × n) (m × n) k)) :
    (scalarBlocks A Z).map (Matrix.reindexAlgEquiv k A (Equiv.prodComm m n)).toAlgHom =
      scalarBlocks A (Z.map (Matrix.reindexAlgEquiv k k (Equiv.prodComm m n)).toAlgHom) :=
  rfl

theorem map_pairLeft_reindex {a b : Type*} (Z : Matrix a b (Matrix m m k)) :
    (Z.map (pairLeft (k := k) m n k)).map
        (Matrix.reindexAlgEquiv k k (Equiv.prodComm m n)).toAlgHom =
      Z.map (pairRight (k := k) n m k) := by
  ext x y u v
  simp [pairLeft_apply, pairRight_apply]

theorem map_pairRight_reindex {a b : Type*} (Z : Matrix a b (Matrix n n k)) :
    (Z.map (pairRight (k := k) m n k)).map
        (Matrix.reindexAlgEquiv k k (Equiv.prodComm m n)).toAlgHom =
      Z.map (pairLeft (k := k) n m k) := by
  ext x y u v
  simp [pairLeft_apply, pairRight_apply]

theorem diagonal_mul_scalarBlocks {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix n n k}
    {X Y : Matrix ι ι (Matrix n n k)} (h : ∀ a b, M * X a b = Y a b * M) :
    Matrix.diagonal (fun _ : ι => (Algebra.ofId k A).mapMatrix M) * scalarBlocks A X =
      scalarBlocks A Y * Matrix.diagonal fun _ => (Algebra.ofId k A).mapMatrix M := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, scalarBlocks, Matrix.map_apply]
  rw [← map_mul, ← map_mul, h]

variable {Λ₁ : A →ₐ[k] Matrix n n A} {Λ₂ : A →ₐ[k] Matrix m m A}
  {S₁ : Matrix r r (Matrix n n k)} {T₁ : Matrix c c (Matrix n n k)}
  {S₂ : Matrix r r (Matrix m m k)} {T₂ : Matrix c c (Matrix m m k)}

omit [DecidableEq r] [DecidableEq c] in
theorem IsGauged.map_doubleHom {W : Matrix r c A} (h₁ : IsGauged Λ₁ S₁ T₁ W)
    (h₂ : IsGauged Λ₂ S₂ T₂ W) :
    W.map (doubleHom Λ₁ Λ₂) =
      scalarBlocks A (S₁.map (pairLeft (k := k) n m k) * S₂.map (pairRight (k := k) n m k)) *
        W.map (Matrix.scalarAlgHom (n × m) k) *
        scalarBlocks A (T₂.map (pairRight (k := k) n m k) * T₁.map (pairLeft (k := k) n m k)) := by
  let g := (Matrix.compAlgEquiv n m A k).toAlgHom.comp Λ₂.mapMatrix
  have hW : (W.map (Matrix.scalarAlgHom n k)).map g =
      (W.map Λ₂).map (pairRight (k := k) n m A) := by
    ext a b x y
    show Λ₂ ((Matrix.diagonal fun _ : n => W a b) x.1 y.1) x.2 y.2 =
      pairRight (k := k) n m A (Λ₂ (W a b)) x y
    rw [pairRight_apply, Matrix.diagonal_apply, apply_ite Λ₂, map_zero]
    split_ifs <;> rfl
  have hW' : (W.map (Matrix.scalarAlgHom m k)).map (pairRight (k := k) n m A) =
      W.map (Matrix.scalarAlgHom (n × m) k) := by
    ext a b ⟨x, y⟩ ⟨x', y'⟩
    by_cases h : x = x' <;> by_cases h' : y = y' <;>
      simp [pairRight_apply, Matrix.scalarAlgHom, h, h']
  calc W.map (doubleHom Λ₁ Λ₂) = (W.map Λ₁).map g := rfl
    _ = scalarBlocks A (S₁.map (pairLeft (k := k) n m k)) *
          (W.map Λ₂).map (pairRight (k := k) n m A) *
          scalarBlocks A (T₁.map (pairLeft (k := k) n m k)) := by
        rw [show W.map Λ₁ = _ from h₁, Matrix.map_mul, Matrix.map_mul, scalarBlocks_map_double,
          scalarBlocks_map_double, hW]
    _ = _ := by
        rw [show W.map Λ₂ = _ from h₂, Matrix.map_mul, Matrix.map_mul, scalarBlocks_map_pairRight,
          scalarBlocks_map_pairRight, hW']
        simp only [scalarBlocks, Matrix.map_mul, Matrix.mul_assoc]

/-- Two homomorphisms transforming `W` are intertwined on its entries by a matrix intertwining
the two orders of their blocks. -/
theorem IsGauged.mem_intertwineSubalgebra {W : Matrix r c A} (h₁ : IsGauged Λ₁ S₁ T₁ W)
    (h₂ : IsGauged Λ₂ S₂ T₂ W) (M : Matrix (n × m) (n × m) k)
    (hS : ∀ i j, M * (S₁.map (pairLeft (k := k) n m k) *
        S₂.map (pairRight (k := k) n m k)) i j =
      (S₂.map (pairRight (k := k) n m k) * S₁.map (pairLeft (k := k) n m k)) i j * M)
    (hT : ∀ i j, M * (T₂.map (pairRight (k := k) n m k) *
        T₁.map (pairLeft (k := k) n m k)) i j =
      (T₁.map (pairLeft (k := k) n m k) * T₂.map (pairRight (k := k) n m k)) i j * M)
    (i : r) (j : c) : W i j ∈ intertwineSubalgebra M (doubleHom Λ₁ Λ₂)
      ((Matrix.reindexAlgEquiv k A (Equiv.prodComm m n)).toAlgHom.comp (doubleHom Λ₂ Λ₁)) := by
  let sw := (Matrix.reindexAlgEquiv k A (Equiv.prodComm m n)).toAlgHom
  let swk := (Matrix.reindexAlgEquiv k k (Equiv.prodComm m n)).toAlgHom
  have hF : W.map (sw.comp (doubleHom Λ₂ Λ₁)) =
      scalarBlocks A (S₂.map (pairRight (k := k) n m k) * S₁.map (pairLeft (k := k) n m k)) *
        W.map (Matrix.scalarAlgHom (n × m) k) *
        scalarBlocks A (T₁.map (pairLeft (k := k) n m k) * T₂.map (pairRight (k := k) n m k)) := by
    have e₂ : (W.map (Matrix.scalarAlgHom (m × n) k)).map sw =
        W.map (Matrix.scalarAlgHom (n × m) k) := by
      ext x y ⟨u, v⟩ ⟨u', v'⟩
      simp [sw, Matrix.scalarAlgHom, Matrix.diagonal_apply, and_comm]
    calc W.map (sw.comp (doubleHom Λ₂ Λ₁)) = (W.map (doubleHom Λ₂ Λ₁)).map sw := rfl
      _ = _ := by
        rw [IsGauged.map_doubleHom h₂ h₁]
        simp only [Matrix.map_mul, sw, scalarBlocks_map_reindex, map_pairLeft_reindex,
          map_pairRight_reindex, e₂]
  have hE := IsGauged.map_doubleHom h₁ h₂
  have hW : Matrix.diagonal (fun _ : r => (Algebra.ofId k A).mapMatrix M) *
      W.map (Matrix.scalarAlgHom (n × m) k) =
      W.map (Matrix.scalarAlgHom (n × m) k) *
        Matrix.diagonal fun _ => (Algebra.ofId k A).mapMatrix M := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
    exact (scalarAlgHom_comm M (W a b)).eq.symm
  have e : Matrix.diagonal (fun _ : r => (Algebra.ofId k A).mapMatrix M) *
      W.map (doubleHom Λ₁ Λ₂) = W.map (sw.comp (doubleHom Λ₂ Λ₁)) *
        Matrix.diagonal fun _ => (Algebra.ofId k A).mapMatrix M := by
    rw [hE, hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_scalarBlocks hS,
      Matrix.mul_assoc (scalarBlocks A _), hW]
    simp only [Matrix.mul_assoc]
    rw [diagonal_mul_scalarBlocks hT]
  have e' := congrFun (congrFun e i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e'
  exact e'

end Exchange

end QuantumGroup.QuiverFrobenius

/-
First lemmas on weight modules of quantum `sl₂`: the action of `K`, Kronecker products, and the
Weyl modules.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Canon.QuantumSl2.WeightModule

/-!
# First lemmas on weight modules of quantum `sl₂`

* Kronecker products: subtraction, and the matrices `(1).submatrix id e` of a bijection `e` of
  index sets.
* `QuantumSl2.WeightModuleB.K_mul_of_wt`: a matrix shifting weights by `d` commutes with `K` up to
  the scalar `q ^ d`; in particular `K E = q² E K` and `K F = q⁻² F K`.
* Morphisms commute with `K`.
* The same relations at `q = s ^ 2`, written with powers of the square root `s`.
* `QuantumSl2.weylModule q n`: the Weyl module of highest weight `n`, of dimension `n + 1`, with its
  basis of divided powers; its quantum dimension is `[n + 1]_q`, and its endomorphisms are the
  scalars when this does not vanish.
* `QuantumSl2.vermaQuotient q n`: the quotient of the Verma module of highest weight `n` with basis
  `v, F v, …, F ^ n v`.
-/

namespace QuantumSl2

open CategoryTheory

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

section Matrix

variable {l m n p : Type*}

/-- The Kronecker product is additive for subtraction in the first factor. -/
theorem sub_kronecker (A₁ A₂ : Matrix l m k) (B : Matrix n p k) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [sub_mul]

/-- The Kronecker product is additive for subtraction in the second factor. -/
theorem kronecker_sub (A : Matrix l m k) (B₁ B₂ : Matrix n p k) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [mul_sub]

/-- Left multiplication by the matrix of a bijection `e` of index sets reindexes the rows. -/
theorem submatrix_one_mul [Fintype m] [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m l k) :
    (1 : Matrix n n k).submatrix id e * M = M.submatrix e.symm id :=
  Matrix.one_submatrix_mul id e M

/-- Right multiplication by the matrix of a bijection `e` of index sets reindexes the columns. -/
theorem mul_submatrix_one [Fintype n] [DecidableEq n] (M : Matrix l n k) (e : m ≃ n) :
    M * (1 : Matrix n n k).submatrix id e = M.submatrix id e :=
  Matrix.mul_submatrix_one (Equiv.refl n) e M

/-- The matrices of bijections of index sets compose. -/
theorem submatrix_one_mul_submatrix_one [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq p]
    (e : m ≃ n) (e' : n ≃ p) :
    (1 : Matrix p p k).submatrix id e' * (1 : Matrix n n k).submatrix id e =
      (1 : Matrix p p k).submatrix id (e.trans e') := by
  rw [mul_submatrix_one]
  rfl

/-- The Kronecker product of the matrices of two bijections is the matrix of their product. -/
theorem submatrix_one_kronecker [DecidableEq n] [DecidableEq p] (e : m ≃ n) (e' : l ≃ p) :
    (1 : Matrix n n k).submatrix id e ⊗ₖ (1 : Matrix p p k).submatrix id e' =
      (1 : Matrix (n × p) (n × p) k).submatrix id (e.prodCongr e') := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases h1 : i = e i' <;> by_cases h2 : j = e' j' <;>
    simp [Matrix.one_apply, h1, h2]

/-- The Kronecker product of the matrix of a bijection with an identity matrix. -/
theorem submatrix_one_kronecker_one [DecidableEq n] [DecidableEq p] (e : m ≃ n) :
    (1 : Matrix n n k).submatrix id e ⊗ₖ (1 : Matrix p p k) =
      (1 : Matrix (n × p) (n × p) k).submatrix id (e.prodCongr (Equiv.refl p)) := by
  rw [← submatrix_one_kronecker]
  rfl

/-- The Kronecker product of an identity matrix with the matrix of a bijection. -/
theorem one_kronecker_submatrix_one [DecidableEq n] [DecidableEq p] (e : m ≃ n) :
    (1 : Matrix p p k) ⊗ₖ (1 : Matrix n n k).submatrix id e =
      (1 : Matrix (p × n) (p × n) k).submatrix id ((Equiv.refl p).prodCongr e) := by
  rw [← submatrix_one_kronecker]
  rfl

end Matrix

/-- `(s ^ 2) ^ n = s ^ (2 n)`. -/
theorem sq_zpow (s : kˣ) (n : ℤ) : (s ^ 2) ^ n = s ^ (2 * n) := by
  rw [← zpow_natCast, ← zpow_mul]
  rfl

namespace WeightModuleB

variable {q : kˣ}

/-- The entries of `K`. -/
theorem K_apply (X : WeightModuleB q) (i j : X.ι) :
    X.K i j = if i = j then ((q ^ X.wt i : kˣ) : k) else 0 :=
  Matrix.diagonal_apply _ _ _

/-- The entries of `K⁻¹`. -/
theorem Kinv_apply (X : WeightModuleB q) (i j : X.ι) :
    X.Kinv i j = if i = j then ((q ^ (-X.wt i) : kˣ) : k) else 0 :=
  Matrix.diagonal_apply _ _ _

/-- `K K⁻¹ = 1`. -/
@[simp]
theorem K_mul_Kinv (X : WeightModuleB q) : X.K * X.Kinv = 1 := by
  rw [K, Kinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

/-- `K⁻¹ K = 1`. -/
@[simp]
theorem Kinv_mul_K (X : WeightModuleB q) : X.Kinv * X.K = 1 := by
  rw [K, Kinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

/-- A matrix that shifts weights by `d` commutes with `K` up to the scalar `q ^ d`. -/
theorem K_mul_of_wt {X Y : WeightModuleB q} (f : Matrix Y.ι X.ι k) (d : ℤ)
    (h : ∀ i j, f i j ≠ 0 → Y.wt i = X.wt j + d) :
    Y.K * f = ((q ^ d : kˣ) : k) • (f * X.K) := by
  ext i j
  rw [K, K, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  by_cases hf : f i j = 0
  · rw [hf, mul_zero, zero_mul, mul_zero]
  · rw [h i j hf, _root_.zpow_add, Units.val_mul]
    ring

/-- A matrix that shifts weights by `d` commutes with `K⁻¹` up to the scalar `q ^ (-d)`. -/
theorem Kinv_mul_of_wt {X Y : WeightModuleB q} (f : Matrix Y.ι X.ι k) (d : ℤ)
    (h : ∀ i j, f i j ≠ 0 → Y.wt i = X.wt j + d) :
    Y.Kinv * f = ((q ^ (-d) : kˣ) : k) • (f * X.Kinv) := by
  ext i j
  rw [Kinv, Kinv, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  by_cases hf : f i j = 0
  · rw [hf, mul_zero, zero_mul, mul_zero]
  · rw [h i j hf, neg_add, _root_.zpow_add, Units.val_mul]
    ring

/-- `K E = q² E K`. -/
theorem K_mul_E (X : WeightModuleB q) : X.K * X.E = ((q ^ (2 : ℤ) : kˣ) : k) • (X.E * X.K) :=
  K_mul_of_wt X.E 2 X.E_wt

/-- `K F = q⁻² F K`. -/
theorem K_mul_F (X : WeightModuleB q) : X.K * X.F = ((q ^ (-2 : ℤ) : kˣ) : k) • (X.F * X.K) :=
  K_mul_of_wt X.F (-2) X.F_wt

/-- `K⁻¹ E = q⁻² E K⁻¹`. -/
theorem Kinv_mul_E (X : WeightModuleB q) :
    X.Kinv * X.E = ((q ^ (-2 : ℤ) : kˣ) : k) • (X.E * X.Kinv) :=
  Kinv_mul_of_wt X.E 2 X.E_wt

/-- `K⁻¹ F = q² F K⁻¹`. -/
theorem Kinv_mul_F (X : WeightModuleB q) :
    X.Kinv * X.F = ((q ^ (2 : ℤ) : kˣ) : k) • (X.F * X.Kinv) := by
  have h := Kinv_mul_of_wt X.F (-2) X.F_wt
  rwa [neg_neg] at h

/-- `E K⁻¹ = q² K⁻¹ E`. -/
theorem E_mul_Kinv (X : WeightModuleB q) :
    X.E * X.Kinv = ((q ^ (2 : ℤ) : kˣ) : k) • (X.Kinv * X.E) := by
  rw [Kinv_mul_E, smul_smul, ← Units.val_mul, ← _root_.zpow_add]
  simp

/-- `F K = q² K F`. -/
theorem F_mul_K (X : WeightModuleB q) :
    X.F * X.K = ((q ^ (2 : ℤ) : kˣ) : k) • (X.K * X.F) := by
  rw [K_mul_F, smul_smul, ← Units.val_mul, ← _root_.zpow_add]
  simp

/-- Morphisms of weight modules commute with `K`. -/
theorem hom_mul_K {X Y : WeightModuleB q} (f : X ⟶ Y) : f.1 * X.K = Y.K * f.1 := by
  rw [K_mul_of_wt f.1 0 fun i j h => by rw [hom_wt f h, add_zero]]
  simp

/-- Morphisms of weight modules commute with `K⁻¹`. -/
theorem hom_mul_Kinv {X Y : WeightModuleB q} (f : X ⟶ Y) : f.1 * X.Kinv = Y.Kinv * f.1 := by
  rw [Kinv_mul_of_wt f.1 0 fun i j h => by rw [hom_wt f h, add_zero]]
  simp

section Sq

/-! ### Modules at a square `q = s ^ 2`, in terms of the square root `s` -/

variable {s : kˣ}

/-- The matrix of `K` at `q = s ^ 2`: diagonal, with entries `s ^ (2 wt i)`. -/
theorem K_eq_sq (X : WeightModuleB (s ^ 2)) :
    X.K = Matrix.diagonal fun i => ((s ^ (2 * X.wt i) : kˣ) : k) := by
  rw [K]
  congr 1
  funext i
  rw [sq_zpow]

/-- The matrix of `K⁻¹` at `q = s ^ 2`: diagonal, with entries `s ^ (-2 wt i)`. -/
theorem Kinv_eq_sq (X : WeightModuleB (s ^ 2)) :
    X.Kinv = Matrix.diagonal fun i => ((s ^ (-(2 * X.wt i)) : kˣ) : k) := by
  rw [Kinv]
  congr 1
  funext i
  rw [sq_zpow, mul_neg]

/-- The entries of `K` at `q = s ^ 2`. -/
theorem K_apply_sq (X : WeightModuleB (s ^ 2)) (i j : X.ι) :
    X.K i j = if i = j then ((s ^ (2 * X.wt i) : kˣ) : k) else 0 := by
  rw [K_eq_sq]
  exact Matrix.diagonal_apply _ _ _

/-- The entries of `K⁻¹` at `q = s ^ 2`. -/
theorem Kinv_apply_sq (X : WeightModuleB (s ^ 2)) (i j : X.ι) :
    X.Kinv i j = if i = j then ((s ^ (-(2 * X.wt i)) : kˣ) : k) else 0 := by
  rw [Kinv_eq_sq]
  exact Matrix.diagonal_apply _ _ _

/-- At `q = s ^ 2`, a matrix that shifts weights by `d` commutes with `K` up to the scalar
`s ^ (2 d)`. -/
theorem K_mul_of_wt_sq {X Y : WeightModuleB (s ^ 2)} (f : Matrix Y.ι X.ι k) (d : ℤ)
    (h : ∀ i j, f i j ≠ 0 → Y.wt i = X.wt j + d) :
    Y.K * f = ((s ^ (2 * d) : kˣ) : k) • (f * X.K) := by
  rw [K_mul_of_wt f d h, sq_zpow]

/-- At `q = s ^ 2`, a matrix that shifts weights by `d` commutes with `K⁻¹` up to the scalar
`s ^ (-2 d)`. -/
theorem Kinv_mul_of_wt_sq {X Y : WeightModuleB (s ^ 2)} (f : Matrix Y.ι X.ι k) (d : ℤ)
    (h : ∀ i j, f i j ≠ 0 → Y.wt i = X.wt j + d) :
    Y.Kinv * f = ((s ^ (-(2 * d)) : kˣ) : k) • (f * X.Kinv) := by
  rw [Kinv_mul_of_wt f d h, sq_zpow, mul_neg]

/-- `K E = s⁴ E K` at `q = s ^ 2`. -/
theorem K_mul_E_sq (X : WeightModuleB (s ^ 2)) :
    X.K * X.E = ((s ^ (4 : ℤ) : kˣ) : k) • (X.E * X.K) :=
  K_mul_of_wt_sq X.E 2 X.E_wt

/-- `K F = s⁻⁴ F K` at `q = s ^ 2`. -/
theorem K_mul_F_sq (X : WeightModuleB (s ^ 2)) :
    X.K * X.F = ((s ^ (-4 : ℤ) : kˣ) : k) • (X.F * X.K) :=
  K_mul_of_wt_sq X.F (-2) X.F_wt

/-- `K⁻¹ E = s⁻⁴ E K⁻¹` at `q = s ^ 2`. -/
theorem Kinv_mul_E_sq (X : WeightModuleB (s ^ 2)) :
    X.Kinv * X.E = ((s ^ (-4 : ℤ) : kˣ) : k) • (X.E * X.Kinv) :=
  Kinv_mul_of_wt_sq X.E 2 X.E_wt

/-- `K⁻¹ F = s⁴ F K⁻¹` at `q = s ^ 2`. -/
theorem Kinv_mul_F_sq (X : WeightModuleB (s ^ 2)) :
    X.Kinv * X.F = ((s ^ (4 : ℤ) : kˣ) : k) • (X.F * X.Kinv) :=
  Kinv_mul_of_wt_sq X.F (-2) X.F_wt

/-- `E K⁻¹ = s⁴ K⁻¹ E` at `q = s ^ 2`. -/
theorem E_mul_Kinv_sq (X : WeightModuleB (s ^ 2)) :
    X.E * X.Kinv = ((s ^ (4 : ℤ) : kˣ) : k) • (X.Kinv * X.E) := by
  rw [E_mul_Kinv, sq_zpow]
  rfl

/-- `F K = s⁴ K F` at `q = s ^ 2`. -/
theorem F_mul_K_sq (X : WeightModuleB (s ^ 2)) :
    X.F * X.K = ((s ^ (4 : ℤ) : kˣ) : k) • (X.K * X.F) := by
  rw [F_mul_K, sq_zpow]
  rfl

end Sq

end WeightModuleB

section Chain

open QuantumGroup

/-- On a chain of vectors `v₀, …, vₙ` with `E vᵢ₊₁ = e i • vᵢ` and `F vᵢ = f i • vᵢ₊₁` the
commutator of `E` and `F` is the quantum integer of the weight `n - 2 i` when
`e i * f i = [i + 1] [n - i]`. -/
theorem chain_comm (q : kˣ) (n : ℕ) (e f : ℕ → k)
    (h : ∀ i : ℕ, e i * f i = qInt q ((i : ℤ) + 1) * qInt q ((n : ℤ) - i)) :
    (Matrix.of fun i j : Fin (n + 1) => if (j : ℕ) = i + 1 then e i else 0) *
          (Matrix.of fun i j : Fin (n + 1) => if (i : ℕ) = j + 1 then f j else 0) -
        (Matrix.of fun i j : Fin (n + 1) => if (i : ℕ) = j + 1 then f j else 0) *
          (Matrix.of fun i j : Fin (n + 1) => if (j : ℕ) = i + 1 then e i else 0) =
      Matrix.diagonal fun i : Fin (n + 1) => qInt q ((n : ℤ) - 2 * (i : ℕ)) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have h1 : (∑ x : Fin (n + 1), (if (x : ℕ) = i + 1 then e i else 0) *
        (if (x : ℕ) = i + 1 then f i else 0)) =
        qInt q ((i : ℕ) + 1 : ℤ) * qInt q ((n : ℤ) - (i : ℕ)) := by
      by_cases hi : (i : ℕ) + 1 < n + 1
      · rw [Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin (n + 1))]
        · simpa using h i
        · intro x _ hx
          have : (x : ℕ) ≠ i + 1 := fun h => hx (Fin.ext h)
          simp [this]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · have hin : (i : ℕ) = n := by omega
        rw [Finset.sum_eq_zero]
        · rw [hin, sub_self, qInt_zero, mul_zero]
        · intro x _
          have : (x : ℕ) ≠ i + 1 := by omega
          simp [this]
    have h2 : (∑ x : Fin (n + 1), (if (i : ℕ) = x + 1 then f x else 0) *
        (if (i : ℕ) = x + 1 then e x else 0)) =
        qInt q ((i : ℕ) : ℤ) * qInt q ((n : ℤ) - (i : ℕ) + 1) := by
      by_cases hi : 0 < (i : ℕ)
      · have hlt : (i : ℕ) - 1 < n + 1 := by omega
        rw [Finset.sum_eq_single (⟨i - 1, hlt⟩ : Fin (n + 1))]
        · have h1 : (i : ℕ) = i - 1 + 1 := by omega
          have h2 : (((i : ℕ) - 1 : ℕ) : ℤ) = (i : ℕ) - 1 := by omega
          have h3 := h (i - 1)
          rw [mul_comm, h2, sub_add_cancel, show (n : ℤ) - ((i : ℕ) - 1) = n - (i : ℕ) + 1 by ring]
            at h3
          simpa only [← h1, if_true] using h3
        · intro x _ hx
          have : (i : ℕ) ≠ x + 1 := fun h => hx (Fin.ext (by simp only; omega))
          simp [this]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · have hi0 : (i : ℕ) = 0 := by omega
        rw [Finset.sum_eq_zero]
        · rw [hi0]
          simp
        · intro x _
          have : (i : ℕ) ≠ x + 1 := by omega
          simp [this]
    rw [h1, h2]
    have h := qInt_mul_qInt_sub_cyclic q ((i : ℕ) + 1 : ℤ) (i : ℕ) (2 * (i : ℕ) - n)
    have e1 : ((i : ℕ) : ℤ) - (2 * (i : ℕ) - n) = (n : ℤ) - (i : ℕ) := by ring
    have e2 : (2 * ((i : ℕ) : ℤ) - n) - ((i : ℕ) + 1) = -((n : ℤ) - (i : ℕ) + 1) := by ring
    have e3 : ((i : ℕ) : ℤ) + 1 - (i : ℕ) = 1 := by ring
    have e4 : (2 * ((i : ℕ) : ℤ) - n) = -((n : ℤ) - 2 * (i : ℕ)) := by ring
    rw [e1, e2, e3, e4, qInt_neg, qInt_neg, qInt_one] at h
    linear_combination h
  · rw [if_neg hij, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro x _
      by_cases h1 : (i : ℕ) = x + 1
      · have : (j : ℕ) ≠ x + 1 := fun h2 => hij (Fin.ext (h1.trans h2.symm))
        simp [this]
      · simp [h1]
    · intro x _
      by_cases h1 : (x : ℕ) = i + 1
      · have : (x : ℕ) ≠ j + 1 := fun h2 => hij (Fin.ext (by omega))
        simp [this]
      · simp [h1]

/-- The Weyl module of highest weight `n` of quantum `sl₂` at `q`: basis `v₀, …, vₙ` with
`vᵢ = F^(i) v₀`, a divided power, of weight `n - 2 i`, `F vᵢ = [i + 1]_q vᵢ₊₁` and
`E vᵢ₊₁ = [n - i]_q vᵢ`. -/
def weylModule (q : kˣ) (n : ℕ) : WeightModuleB q where
  ι := Fin (n + 1)
  wt i := (n : ℤ) - 2 * (i : ℕ)
  E := Matrix.of fun i j : Fin (n + 1) => if (j : ℕ) = i + 1 then qInt q ((n : ℤ) - (i : ℕ)) else 0
  F := Matrix.of fun i j : Fin (n + 1) => if (i : ℕ) = j + 1 then qInt q ((j : ℕ) + 1 : ℤ) else 0
  E_wt i j h := by
    have hij : (j : ℕ) = i + 1 := by
      by_contra h'
      exact h (if_neg h')
    rw [hij]
    push_cast
    ring
  F_wt i j h := by
    have hij : (i : ℕ) = j + 1 := by
      by_contra h'
      exact h (if_neg h')
    rw [hij]
    push_cast
    ring
  comm := chain_comm q n (fun i => qInt q ((n : ℤ) - i)) (fun i => qInt q ((i : ℤ) + 1))
    fun _ => mul_comm _ _

/-- The module over `E`, `F` and `K` that is the quotient of the Verma module of highest weight `n`
of quantum `sl₂` by its vector `F ^ (n + 1) v₀`: basis `v₀, …, vₙ` with `vᵢ = F ^ i v₀` of weight
`n - 2 i`, `F vᵢ = vᵢ₊₁` and `E vᵢ₊₁ = [i + 1]_q [n - i]_q vᵢ`.  When `[1], …, [n]` do not vanish,
it is the simple module of highest weight `n` and isomorphic to `weylModule q n`. -/
def vermaQuotient (q : kˣ) (n : ℕ) : WeightModuleB q where
  ι := Fin (n + 1)
  wt i := (n : ℤ) - 2 * (i : ℕ)
  E := Matrix.of fun i j : Fin (n + 1) =>
    if (j : ℕ) = i + 1 then qInt q ((i : ℕ) + 1 : ℤ) * qInt q ((n : ℤ) - (i : ℕ)) else 0
  F := Matrix.of fun i j : Fin (n + 1) => if (i : ℕ) = j + 1 then 1 else 0
  E_wt i j h := by
    have hij : (j : ℕ) = i + 1 := by
      by_contra h'
      exact h (if_neg h')
    rw [hij]
    push_cast
    ring
  F_wt i j h := by
    have hij : (i : ℕ) = j + 1 := by
      by_contra h'
      exact h (if_neg h')
    rw [hij]
    push_cast
    ring
  comm := chain_comm q n (fun i => qInt q ((i : ℤ) + 1) * qInt q ((n : ℤ) - i)) (fun _ => 1)
    fun _ => mul_one _

end Chain

namespace WeightModuleB

open QuantumGroup

/-- The Weyl module of highest weight `n` has dimension `n + 1`. -/
theorem card_weylModule (q : kˣ) (n : ℕ) : Fintype.card (weylModule q n).ι = n + 1 :=
  Fintype.card_fin (n + 1)

/-- Powers of `F` on a Weyl module: `F ^ r vⱼ = [r]! [j + r choose r] vⱼ₊ᵣ`. -/
theorem weylModule_F_pow_apply (q : kˣ) (n r : ℕ) (i j : Fin (n + 1)) :
    (((weylModule q n).F ^ r : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) i j =
      if (i : ℕ) = j + r then qFactorial q r * qBinomial q i r else 0 := by
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    Matrix.of fun i j : Fin (n + 1) => if (i : ℕ) = j + 1 then qInt q ((j : ℕ) + 1 : ℤ) else 0
  change (F ^ r) i j = _
  induction r generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, F, Matrix.of_apply]
    by_cases h : (i : ℕ) = j + (r + 1)
    · rw [if_pos h, Fintype.sum_eq_single (⟨j + 1, by omega⟩ : Fin (n + 1)) fun x hx => by
        rw [if_neg (show ¬(x : ℕ) = j + 1 from fun h' => hx (Fin.ext h')), mul_zero],
        if_pos (by simp only; omega), if_pos rfl, qFactorial_succ, mul_assoc, mul_assoc,
        qInt_mul_qBinomial_succ, mul_comm (qBinomial q i r)]
      congr 3
      omega
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : (x : ℕ) = j + 1
      · rw [if_neg (by omega), zero_mul]
      · rw [if_neg h1, mul_zero]

/-- Powers of `E` on a Weyl module: `E ^ r vᵢ₊ᵣ = [r]! [n - i choose r] vᵢ`. -/
theorem weylModule_E_pow_apply (q : kˣ) (n r : ℕ) (i j : Fin (n + 1)) :
    (((weylModule q n).E ^ r : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) i j =
      if (j : ℕ) = i + r then qFactorial q r * qBinomial q (n - i) r else 0 := by
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    Matrix.of fun i j : Fin (n + 1) => if (j : ℕ) = i + 1 then qInt q ((n : ℤ) - (i : ℕ)) else 0
  change (E ^ r) i j = _
  induction r generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, E, Matrix.of_apply]
    by_cases h : (j : ℕ) = i + (r + 1)
    · rw [if_pos h, Fintype.sum_eq_single (⟨i + r, by omega⟩ : Fin (n + 1)) fun x hx => by
        rw [if_neg (show ¬(x : ℕ) = i + r from fun h' => hx (Fin.ext h')), zero_mul],
        if_pos rfl, if_pos (by simp only; omega), qFactorial_succ, mul_assoc, mul_assoc,
        qInt_mul_qBinomial_succ, mul_comm (qBinomial q (n - i) r)]
      congr 3
      dsimp only
      omega
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : (x : ℕ) = i + r
      · rw [if_neg (show ¬(j : ℕ) = x + 1 by omega), mul_zero]
      · rw [if_neg h1, zero_mul]

/-- The matrix of an endomorphism of a Weyl module is diagonal, because the weights of the basis
vectors are different. -/
theorem weylModule_end_apply_of_ne {q : kˣ} {n : ℕ} (f : weylModule q n ⟶ weylModule q n)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    (f.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j = 0 := by
  by_contra h
  have hw : (n : ℤ) - 2 * ((i : ℕ) : ℤ) = (n : ℤ) - 2 * ((j : ℕ) : ℤ) := f.2.2.2 i j h
  exact hij (Fin.ext (by omega))

/-- Two neighbouring diagonal entries of an endomorphism of a Weyl module agree when `F` or `E`
links the two basis vectors. -/
theorem weylModule_end_succ {q : kˣ} {n : ℕ} (f : weylModule q n ⟶ weylModule q n) (i : ℕ)
    (hi : i + 1 < n + 1) (h : qInt q ((i : ℤ) + 1) ≠ 0 ∨ qInt q ((n : ℤ) - i) ≠ 0) :
    (f.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ =
      (f.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) ⟨i, by omega⟩ ⟨i, by omega⟩ := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k := f.1
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    Matrix.of fun i j : Fin (n + 1) => if (j : ℕ) = i + 1 then qInt q ((n : ℤ) - (i : ℕ)) else 0
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    Matrix.of fun i j : Fin (n + 1) => if (i : ℕ) = j + 1 then qInt q ((j : ℕ) + 1 : ℤ) else 0
  have hM : M = Matrix.diagonal fun i => M i i := by
    ext i j
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact weylModule_end_apply_of_ne f hij
  have hE : M * E = E * M := f.2.1
  have hF : M * F = F * M := f.2.2.1
  have h1 := congrFun (congrFun hF ⟨i + 1, hi⟩) ⟨i, by omega⟩
  have h2 := congrFun (congrFun hE ⟨i, by omega⟩) ⟨i + 1, hi⟩
  rw [hM, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h1 h2
  simp only [E, F, Matrix.of_apply, if_true] at h1 h2
  exact h.elim (fun h => mul_left_cancel₀ h h1) fun h => (mul_left_cancel₀ h h2).symm

/-- Every endomorphism of a Weyl module is a scalar when its quantum dimension `[n + 1]` does not
vanish. -/
theorem end_weylModule {q : kˣ} {n : ℕ} (hn : qInt q ((n : ℤ) + 1) ≠ 0)
    (f : weylModule q n ⟶ weylModule q n) : ∃ c : k, f = c • 𝟙 (weylModule q n) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k := f.1
  have hdiag : ∀ (i : ℕ) (hi : i < n + 1), M ⟨i, hi⟩ ⟨i, hi⟩ = M 0 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      refine (weylModule_end_succ f i hi ?_).trans (ih (by omega))
      by_contra! h
      exact hn (by rw [show (n : ℤ) + 1 = (n - i) + (i + 1) by ring, qInt_add, h.1, h.2, mul_zero,
        mul_zero, add_zero])
  refine ⟨M 0 0, hom_ext ?_⟩
  change M = M 0 0 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact hdiag i i.2
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    exact weylModule_end_apply_of_ne f hij

/-- The quantum dimension of the Weyl module of highest weight `n` is the quantum integer
`[n + 1]_q`. -/
theorem qTrace_id_weylModule (q : kˣ) (n : ℕ) :
    qTrace (𝟙 (weylModule q n)) = qInt q ((n : ℤ) + 1) := by
  have h : qTrace (𝟙 (weylModule q n)) =
      ∑ i : Fin (n + 1), ((q ^ ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) : kˣ) : k) := by
    rw [qTrace, id_val, Matrix.one_mul]
    exact Matrix.trace_diagonal _
  have h' := qInt_natCast q (n + 1)
  rw [Finset.sum_range] at h'
  rw [h]
  simp only [Nat.cast_add, Nat.cast_one] at h'
  rw [h']
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ring

end WeightModuleB

end QuantumSl2

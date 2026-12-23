/-
The Weyl module `V_{n+1}` of quantum `sl₂` as a summand of `V ⊗ V_n`.
-/
import Canon.Lemmas.QuantumSl2.TiltingWeylOfQInt

/-!
# The highest summand of `V ⊗ V_n`

The fundamental module `V` of quantum `sl₂` has the basis `w₀`, `w₁`, and the Weyl module `V_n` the
basis `v₀, …, vₙ` with `F vₐ = [a + 1] vₐ₊₁`.  This file has the two morphisms

* `QuantumSl2.highestIncl`: `V_{n+1} ⟶ V ⊗ V_n`, with
  `vₐ ↦ q ^ (-a) w₀ ⊗ vₐ + w₁ ⊗ vₐ₋₁`,
* `QuantumSl2.highestProj`: `V ⊗ V_n ⟶ V_{n+1}`, with `[n + 1] (w₀ ⊗ vₐ) ↦ [n + 1 - a] vₐ` and
  `[n + 1] (w₁ ⊗ vₐ) ↦ q ^ (n - a) [a + 1] vₐ₊₁`,

and `QuantumSl2.highestIncl_comp_highestProj`: the second is a retraction of the first when
`[n + 1]` is not zero.  `Canon.Lemmas.QuantumSl2.Weyl` has the same for `V_n ⊗ V`.
`QuantumSl2.LusztigModule.isSmall_std_tensor_weyl` is the fact that lets both morphisms commute with
the divided powers when `[1], …, [n + 1]` are not zero.  By `QuantumSl2.eq_zero_of_column_zero` and
`QuantumSl2.eq_zero_of_row_zero` a morphism from or to `V_n` is determined by its values at the
highest weight vector when `[1], …, [n]` are not zero.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB QuantumGroup

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

/-! ### Matrices with a two-element factor in front -/

section Stack

variable {α r c c' : Type*}

/-- The matrix with rows indexed by `Fin 2 × r` whose rows `(0, a)` are those of `A` and whose rows
`(1, a)` are those of `B`. -/
def leftStack (A B : Matrix r c α) : Matrix (Fin 2 × r) c α :=
  Matrix.of fun p j => if p.1 = 0 then A p.2 j else B p.2 j

/-- The matrix with columns indexed by `Fin 2 × r` whose columns `(0, a)` are those of `A` and whose
columns `(1, a)` are those of `B`. -/
def leftCstack (A B : Matrix c r α) : Matrix c (Fin 2 × r) α :=
  Matrix.of fun j p => if p.1 = 0 then A j p.2 else B j p.2

theorem leftStack_mul [Fintype c] (A B : Matrix r c k) (M : Matrix c c' k) :
    leftStack A B * M = leftStack (A * M) (B * M) := by
  ext ⟨a, b⟩ j
  fin_cases a <;> rfl

theorem mul_leftCstack [Fintype c] (M : Matrix c' c k) (A B : Matrix c r k) :
    M * leftCstack A B = leftCstack (M * A) (M * B) := by
  ext j ⟨a, b⟩
  fin_cases a <;> rfl

theorem leftCstack_mul_leftStack [Fintype r] (A B : Matrix c r k) (C D : Matrix r c' k) :
    leftCstack A B * leftStack C D = A * C + B * D := by
  ext i j
  simp [Matrix.mul_apply, leftCstack, leftStack, Fintype.sum_prod_type]

theorem kronecker_mul_leftStack [Fintype r] (Y : Matrix (Fin 2) (Fin 2) k) (X : Matrix r r k)
    (A B : Matrix r c k) :
    (Y ⊗ₖ X) * leftStack A B =
      leftStack (Y 0 0 • (X * A) + Y 0 1 • (X * B)) (Y 1 0 • (X * A) + Y 1 1 • (X * B)) := by
  ext ⟨a, b⟩ j
  fin_cases a <;>
    simp [Matrix.mul_apply, leftStack, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem leftCstack_mul_kronecker [Fintype r] (Y : Matrix (Fin 2) (Fin 2) k) (X : Matrix r r k)
    (A B : Matrix c r k) :
    leftCstack A B * (Y ⊗ₖ X) =
      leftCstack (Y 0 0 • (A * X) + Y 1 0 • (B * X)) (Y 0 1 • (A * X) + Y 1 1 • (B * X)) := by
  ext j ⟨a, b⟩
  fin_cases a <;>
    simp [Matrix.mul_apply, leftCstack, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]

theorem leftStack_add (A B A' B' : Matrix r c k) :
    leftStack A B + leftStack A' B' = leftStack (A + A') (B + B') := by
  ext ⟨a, b⟩ j
  fin_cases a <;> rfl

theorem leftCstack_add (A B A' B' : Matrix c r k) :
    leftCstack A B + leftCstack A' B' = leftCstack (A + A') (B + B') := by
  ext j ⟨a, b⟩
  fin_cases a <;> rfl

end Stack

/-! ### The action on `V ⊗ V_n` -/

section Action

variable (q : kˣ) (n : ℕ)

/-- The matrix of `K` on the Weyl module `V_n`. -/
def weylK : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  shiftMat (n + 1) (n + 1) 0 fun b => ((q ^ ((n : ℤ) - 2 * b) : kˣ) : k)

theorem weylModule_K : (weylModule q n).K = weylK q n := by
  rw [weylK, ← diagonal_eq_shiftMat]
  rfl

/-- The matrix of `E` on `V ⊗ V_n`, with rows and columns indexed by `Fin 2 × Fin (n + 1)`. -/
def leftTensorE : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) k :=
  (stdModule q ⊗ weylModule q n).E

/-- The matrix of `F` on `V ⊗ V_n`, with rows and columns indexed by `Fin 2 × Fin (n + 1)`. -/
def leftTensorF : Matrix (Fin 2 × Fin (n + 1)) (Fin 2 × Fin (n + 1)) k :=
  (stdModule q ⊗ weylModule q n).F

theorem leftTensorE_eq :
    leftTensorE q n = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) ⊗ₖ weylK q n +
      (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ weylE q (n + 1) n := by
  rw [← weylModule_K, ← weylModule_E]
  rfl

theorem stdModule_Kinv :
    (stdModule q).Kinv = (!![((q⁻¹ : kˣ) : k), 0; 0, (q : k)] : Matrix (Fin 2) (Fin 2) k) := by
  have h : (stdModule q).Kinv =
      Matrix.diagonal fun i : Fin 2 => ((q ^ (-(![1, -1] : Fin 2 → ℤ) i) : kˣ) : k) := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem leftTensorF_eq :
    leftTensorF q n =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) +
      (!![((q⁻¹ : kˣ) : k), 0; 0, (q : k)] : Matrix (Fin 2) (Fin 2) k) ⊗ₖ weylF q (n + 1) := by
  rw [← stdModule_Kinv, ← weylModule_F]
  rfl

variable {q n}

theorem leftTensorE_mul_leftStack {c : Type*} (A B : Matrix (Fin (n + 1)) c k) :
    leftTensorE q n * leftStack A B =
      leftStack (weylK q n * B + weylE q (n + 1) n * A) (weylE q (n + 1) n * B) := by
  rw [leftTensorE_eq, Matrix.add_mul, kronecker_mul_leftStack, kronecker_mul_leftStack,
    leftStack_add]
  congr 1 <;> simp

theorem leftTensorF_mul_leftStack {c : Type*} (A B : Matrix (Fin (n + 1)) c k) :
    leftTensorF q n * leftStack A B =
      leftStack (((q⁻¹ : kˣ) : k) • (weylF q (n + 1) * A))
        (A + (q : k) • (weylF q (n + 1) * B)) := by
  rw [leftTensorF_eq, Matrix.add_mul, kronecker_mul_leftStack, kronecker_mul_leftStack,
    leftStack_add]
  congr 1 <;> simp

theorem leftCstack_mul_leftTensorE {c : Type*} (A B : Matrix c (Fin (n + 1)) k) :
    leftCstack A B * leftTensorE q n =
      leftCstack (A * weylE q (n + 1) n) (A * weylK q n + B * weylE q (n + 1) n) := by
  rw [leftTensorE_eq, Matrix.mul_add, leftCstack_mul_kronecker, leftCstack_mul_kronecker,
    leftCstack_add]
  congr 1 <;> simp

theorem leftCstack_mul_leftTensorF {c : Type*} (A B : Matrix c (Fin (n + 1)) k) :
    leftCstack A B * leftTensorF q n =
      leftCstack (B + ((q⁻¹ : kˣ) : k) • (A * weylF q (n + 1)))
        ((q : k) • (B * weylF q (n + 1))) := by
  rw [leftTensorF_eq, Matrix.mul_add, leftCstack_mul_kronecker, leftCstack_mul_kronecker,
    leftCstack_add]
  congr 1 <;> simp

end Action

/-! ### The two morphisms -/

section Morphisms

variable (q : kˣ) (n : ℕ)

/-- The inclusion of `V_{n+1}` into `V ⊗ V_n`, on the rows `w₀ ⊗ vₐ`. -/
def highestI0 : Matrix (Fin (n + 1)) (Fin (n + 2)) k :=
  shiftMat (n + 1) (n + 2) 0 fun b => ((q ^ (-b) : kˣ) : k)

/-- The inclusion of `V_{n+1}` into `V ⊗ V_n`, on the rows `w₁ ⊗ vₐ`.  It does not depend on the
parameter. -/
def highestI1 (_q : kˣ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) k :=
  shiftMat (n + 1) (n + 2) (-1) fun _ => 1

/-- `[n + 1]` times the projection of `V ⊗ V_n` onto `V_{n+1}`, on the columns `w₀ ⊗ vₐ`. -/
def highestP0 : Matrix (Fin (n + 2)) (Fin (n + 1)) k :=
  shiftMat (n + 2) (n + 1) 0 fun a => qInt q ((n : ℤ) + 1 - a)

/-- `[n + 1]` times the projection of `V ⊗ V_n` onto `V_{n+1}`, on the columns `w₁ ⊗ vₐ`. -/
def highestP1 : Matrix (Fin (n + 2)) (Fin (n + 1)) k :=
  shiftMat (n + 2) (n + 1) 1 fun a => ((q ^ ((n : ℤ) - a) : kˣ) : k) * qInt q (a + 1)

variable {q n}

theorem highestI0_mul_F :
    highestI0 q n * weylF q (n + 2) = ((q⁻¹ : kˣ) : k) • (weylF q (n + 1) * highestI0 q n) := by
  rw [highestI0, weylF, weylF,
    shiftMat_mul 0 1 1 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 1 0 1 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_smul]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have e1 : ((q⁻¹ : kˣ) : k) * ((q ^ (-b) : kˣ) : k) = ((q ^ (-(b + 1)) : kˣ) : k) := by
    rw [val_inv_mul_val_zpow]
    exact val_zpow_congr q (by ring)
  rw [add_zero]
  linear_combination -(qInt q (b + 1)) * e1

theorem highestI1_mul_F :
    highestI1 q n * weylF q (n + 2) =
      highestI0 q n + (q : k) • (weylF q (n + 1) * highestI1 q n) := by
  rw [highestI0, highestI1, weylF, weylF,
    shiftMat_mul (-1) 1 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 1 (-1) 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = 0 := by omega
      simp),
    shiftMat_smul, shiftMat_add]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have e0 : b + -1 + 1 = b := by ring
  rw [e0]
  linear_combination qInt_add_one q b

theorem highestI0_mul_E :
    highestI0 q n * weylE q (n + 2) ((n + 1 : ℕ) : ℤ) =
      weylK q n * highestI1 q n + weylE q (n + 1) n * highestI0 q n := by
  rw [highestI0, highestI1, weylE, weylE, weylK,
    shiftMat_mul 0 (-1) (-1) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 0 (-1) (-1) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul (-1) 0 (-1) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = n + 1 := by omega
      simp),
    shiftMat_add]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have h := qInt_add_one' q ((n : ℤ) + 1 - b)
  have e0 : ((n + 1 : ℕ) : ℤ) + 1 - b = (n : ℤ) + 1 - b + 1 := by push_cast; ring
  have e1 : ((q ^ (-(b + -1)) : kˣ) : k) * ((q⁻¹ : kˣ) : k) = ((q ^ (-b) : kˣ) : k) := by
    rw [mul_comm, val_inv_mul_val_zpow]
    exact val_zpow_congr q (by ring)
  have e2 : ((q ^ (-(b + -1)) : kˣ) : k) * ((q ^ ((n : ℤ) + 1 - b) : kˣ) : k) =
      ((q ^ ((n : ℤ) - 2 * (b + -1)) : kˣ) : k) := val_zpow_mul_val_zpow q (by ring)
  rw [e0, add_zero]
  linear_combination ((q ^ (-(b + -1)) : kˣ) : k) * h + qInt q ((n : ℤ) + 1 - b) * e1 + e2

theorem highestI1_mul_E :
    highestI1 q n * weylE q (n + 2) ((n + 1 : ℕ) : ℤ) = weylE q (n + 1) n * highestI1 q n := by
  rw [highestI1, weylE, weylE,
    shiftMat_mul (-1) (-1) (-2) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul (-1) (-1) (-2) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega)]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have e0 : ((n + 1 : ℕ) : ℤ) + 1 - b = (n : ℤ) + 1 - (b + -1) := by push_cast; ring
  rw [e0]
  ring

theorem highestP0_mul_E :
    highestP0 q n * weylE q (n + 1) n = weylE q (n + 2) ((n + 1 : ℕ) : ℤ) * highestP0 q n := by
  rw [highestP0, weylE, weylE,
    shiftMat_mul 0 (-1) (-1) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul (-1) 0 (-1) _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega)]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have e0 : ((n + 1 : ℕ) : ℤ) + 1 - (b + 0) = (n : ℤ) + 1 - (b + -1) := by push_cast; ring
  have h := congrArg (qInt q) e0
  linear_combination -(qInt q ((n : ℤ) + 1 - b)) * h

theorem highestP1_mul_E :
    highestP0 q n * weylK q n + highestP1 q n * weylE q (n + 1) n =
      weylE q (n + 2) ((n + 1 : ℕ) : ℤ) * highestP1 q n := by
  rw [highestP0, highestP1, weylE, weylE, weylK,
    shiftMat_mul 0 0 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 1 (-1) 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = 0 := by omega
      simp),
    shiftMat_mul (-1) 1 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_add]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have h := qInt_add_one q b
  have e0 : ((n + 1 : ℕ) : ℤ) + 1 - (b + 1) = (n : ℤ) + 1 - b := by push_cast; ring
  have e1 : ((q ^ ((n : ℤ) - b) : kˣ) : k) * (q : k) = ((q ^ ((n : ℤ) - (b + -1)) : kˣ) : k) := by
    rw [mul_comm, val_mul_val_zpow]
    exact val_zpow_congr q (by ring)
  have e2 : ((q ^ ((n : ℤ) - b) : kˣ) : k) * ((q ^ (-b) : kˣ) : k) =
      ((q ^ ((n : ℤ) - 2 * b) : kˣ) : k) := val_zpow_mul_val_zpow q (by ring)
  have e3 : b + -1 + 1 = b := by ring
  rw [e0, e3, add_zero]
  linear_combination -(((q ^ ((n : ℤ) - b) : kˣ) : k) * qInt q ((n : ℤ) + 1 - b) * h) -
    qInt q b * qInt q ((n : ℤ) + 1 - b) * e1 - qInt q ((n : ℤ) + 1 - b) * e2

theorem highestP0_mul_F :
    highestP1 q n + ((q⁻¹ : kˣ) : k) • (highestP0 q n * weylF q (n + 1)) =
      weylF q (n + 2) * highestP0 q n := by
  rw [highestP0, highestP1, weylF, weylF,
    shiftMat_mul 0 1 1 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = n := by omega
      simp),
    shiftMat_mul 1 0 1 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_smul, shiftMat_add]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have h := qInt_add_one' q ((n : ℤ) - b)
  have e0 : (n : ℤ) + 1 - (b + 1) = (n : ℤ) - b := by ring
  have e1 : (n : ℤ) + 1 - b = (n : ℤ) - b + 1 := by ring
  rw [e0, e1, add_zero]
  linear_combination -(qInt q (b + 1)) * h

theorem highestP1_mul_F :
    (q : k) • (highestP1 q n * weylF q (n + 1)) = weylF q (n + 2) * highestP1 q n := by
  rw [highestP1, weylF, weylF,
    shiftMat_mul 1 1 2 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_mul 1 1 2 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by exfalso; omega),
    shiftMat_smul]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have e1 : (q : k) * ((q ^ ((n : ℤ) - (b + 1)) : kˣ) : k) = ((q ^ ((n : ℤ) - b) : kˣ) : k) := by
    rw [val_mul_val_zpow]
    exact val_zpow_congr q (by ring)
  linear_combination qInt q (b + 1 + 1) * qInt q (b + 1) * e1

theorem highestP0_mul_highestI0_add :
    highestP0 q n * highestI0 q n + highestP1 q n * highestI1 q n =
      qInt q ((n : ℤ) + 1) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) k) := by
  rw [highestP0, highestP1, highestI0, highestI1, one_eq_shiftMat, shiftMat_smul,
    shiftMat_mul 0 0 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = n + 1 := by omega
      simp),
    shiftMat_mul 1 (-1) 0 _ _ (by norm_num) (fun b h1 h2 h3 h4 h5 => by
      obtain rfl : b = 0 := by omega
      simp),
    shiftMat_add]
  refine shiftMat_congr fun b _ _ _ _ => ?_
  have h := qInt_add q b ((n : ℤ) + 1 - b)
  have e0 : b + ((n : ℤ) + 1 - b) = (n : ℤ) + 1 := by ring
  have e1 : ((q ^ ((n : ℤ) - (b + -1)) : kˣ) : k) = ((q ^ ((n : ℤ) + 1 - b) : kˣ) : k) :=
    val_zpow_congr q (by ring)
  have e2 : b + -1 + 1 = b := by ring
  rw [e0] at h
  rw [add_zero, e1, e2]
  linear_combination -h

variable (q n)

/-- The matrix of the inclusion of `V_{n+1}` into `V ⊗ V_n`. -/
def highestI : Matrix (Fin 2 × Fin (n + 1)) (Fin (n + 2)) k :=
  leftStack (highestI0 q n) (highestI1 q n)

/-- The matrix of the projection of `V ⊗ V_n` onto `V_{n+1}`. -/
def highestP : Matrix (Fin (n + 2)) (Fin 2 × Fin (n + 1)) k :=
  (qInt q ((n : ℤ) + 1))⁻¹ • leftCstack (highestP0 q n) (highestP1 q n)

variable {q n}

theorem highestI_mul_E :
    highestI q n * weylE q (n + 2) ((n + 1 : ℕ) : ℤ) = leftTensorE q n * highestI q n := by
  rw [highestI, leftStack_mul, highestI0_mul_E, highestI1_mul_E, leftTensorE_mul_leftStack]

theorem highestI_mul_F :
    highestI q n * weylF q (n + 2) = leftTensorF q n * highestI q n := by
  rw [highestI, leftStack_mul, highestI0_mul_F, highestI1_mul_F, leftTensorF_mul_leftStack]

theorem highestP_mul_E :
    highestP q n * leftTensorE q n = weylE q (n + 2) ((n + 1 : ℕ) : ℤ) * highestP q n := by
  rw [highestP, Matrix.mul_smul, mul_leftCstack, Matrix.smul_mul, leftCstack_mul_leftTensorE,
    highestP0_mul_E, highestP1_mul_E]

theorem highestP_mul_F :
    highestP q n * leftTensorF q n = weylF q (n + 2) * highestP q n := by
  rw [highestP, Matrix.mul_smul, mul_leftCstack, Matrix.smul_mul, leftCstack_mul_leftTensorF,
    highestP0_mul_F, highestP1_mul_F]

theorem highestP_mul_highestI (h : qInt q ((n : ℤ) + 1) ≠ 0) :
    highestP q n * highestI q n = 1 := by
  rw [highestP, highestI, Matrix.smul_mul, leftCstack_mul_leftStack, highestP0_mul_highestI0_add,
    smul_smul, inv_mul_cancel₀ h, one_smul]

variable (q n)

/-- The inclusion of `V_{n+1}` into `V ⊗ V_n` as its highest summand:
`vₐ ↦ q ^ (-a) w₀ ⊗ vₐ + w₁ ⊗ vₐ₋₁`. -/
def highestIncl : weylModule q (n + 1) ⟶ stdModule q ⊗ weylModule q n :=
  ⟨highestI q n, by rw [weylModule_E]; exact highestI_mul_E, by
    rw [weylModule_F]; exact highestI_mul_F, by
    rintro ⟨b, ⟨a, ha⟩⟩ ⟨j, hj⟩ h
    fin_cases b
    · change highestI0 q n ⟨a, ha⟩ ⟨j, hj⟩ ≠ 0 at h
      rw [highestI0, shiftMat_apply] at h
      have haj : (a : ℤ) = (j : ℤ) + 0 := by
        by_contra h'
        exact h (if_neg h')
      change 1 + ((n : ℤ) - 2 * (a : ℤ)) = ((n + 1 : ℕ) : ℤ) - 2 * (j : ℤ)
      push_cast
      omega
    · change highestI1 q n ⟨a, ha⟩ ⟨j, hj⟩ ≠ 0 at h
      rw [highestI1, shiftMat_apply] at h
      have haj : (a : ℤ) = (j : ℤ) + -1 := by
        by_contra h'
        exact h (if_neg h')
      change -1 + ((n : ℤ) - 2 * (a : ℤ)) = ((n + 1 : ℕ) : ℤ) - 2 * (j : ℤ)
      push_cast
      omega⟩

/-- The projection of `V ⊗ V_n` onto its highest summand `V_{n+1}`:
`[n + 1] (w₀ ⊗ vₐ) ↦ [n + 1 - a] vₐ` and `[n + 1] (w₁ ⊗ vₐ) ↦ q ^ (n - a) [a + 1] vₐ₊₁`.  It is
zero when `[n + 1] = 0`. -/
def highestProj : stdModule q ⊗ weylModule q n ⟶ weylModule q (n + 1) :=
  ⟨highestP q n, by rw [weylModule_E]; exact highestP_mul_E, by
    rw [weylModule_F]; exact highestP_mul_F, by
    rintro ⟨j, hj⟩ ⟨b, ⟨a, ha⟩⟩ h
    fin_cases b
    · change (qInt q ((n : ℤ) + 1))⁻¹ * highestP0 q n ⟨j, hj⟩ ⟨a, ha⟩ ≠ 0 at h
      rw [highestP0, shiftMat_apply] at h
      have haj : (j : ℤ) = (a : ℤ) + 0 := by
        by_contra h'
        exact h (by rw [if_neg h', mul_zero])
      change ((n + 1 : ℕ) : ℤ) - 2 * (j : ℤ) = 1 + ((n : ℤ) - 2 * (a : ℤ))
      push_cast
      omega
    · change (qInt q ((n : ℤ) + 1))⁻¹ * highestP1 q n ⟨j, hj⟩ ⟨a, ha⟩ ≠ 0 at h
      rw [highestP1, shiftMat_apply] at h
      have haj : (j : ℤ) = (a : ℤ) + 1 := by
        by_contra h'
        exact h (by rw [if_neg h', mul_zero])
      change ((n + 1 : ℕ) : ℤ) - 2 * (j : ℤ) = -1 + ((n : ℤ) - 2 * (a : ℤ))
      push_cast
      omega⟩

variable {q n}

/-- The projection onto the highest summand `V_{n+1}` of `V ⊗ V_n` is a retraction of the inclusion
when `[n + 1]` is not zero. -/
theorem highestIncl_comp_highestProj (h : qInt q ((n : ℤ) + 1) ≠ 0) :
    highestIncl q n ≫ highestProj q n = 𝟙 (weylModule q (n + 1)) :=
  hom_ext (highestP_mul_highestI h)

end Morphisms

/-! ### Morphisms from and to a Weyl module -/

section Determined

variable {q : kˣ} {n : ℕ} {X : WeightModuleB q}

/-- A morphism out of the Weyl module `V_n` is zero when it kills the highest weight vector `v₀`,
provided that `[1], …, [n]` are not zero. -/
theorem eq_zero_of_column_zero (hq : ∀ j : ℕ, 1 ≤ j → j ≤ n → qInt q (j : ℤ) ≠ 0)
    (f : weylModule q n ⟶ X) (h : ∀ i, f.1 i (0 : Fin (n + 1)) = 0) : f = 0 := by
  let M : Matrix X.ι (Fin (n + 1)) k := f.1
  have key : ∀ (j : ℕ) (hj : j < n + 1) (i : X.ι), M i ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero => exact fun _ i => h i
    | succ j ih =>
      intro hj i
      have h0 := hom_mul_F f
      rw [weylModule_F] at h0
      have h1 : (M * weylF q (n + 1)) i ⟨j, by omega⟩ = (X.F * M) i ⟨j, by omega⟩ :=
        congrFun (congrFun h0 _) _
      rw [weylF, mul_shiftMat_apply _ _ _ _ _ ⟨j + 1, hj⟩ (by push_cast; ring),
        Matrix.mul_apply, Finset.sum_eq_zero fun x _ => by rw [ih (by omega) x, mul_zero]] at h1
      have h2 := hq (j + 1) (by omega) (by omega)
      push_cast at h2
      exact (mul_eq_zero.mp h1).resolve_right h2
  refine hom_ext ?_
  change M = 0
  ext i ⟨j, hj⟩
  exact key j hj i

/-- A morphism into the Weyl module `V_n` is zero when the coordinate at the highest weight vector
`v₀` vanishes on its image, provided that `[1], …, [n]` are not zero. -/
theorem eq_zero_of_row_zero (hq : ∀ j : ℕ, 1 ≤ j → j ≤ n → qInt q (j : ℤ) ≠ 0)
    (g : X ⟶ weylModule q n) (h : ∀ i, g.1 (0 : Fin (n + 1)) i = 0) : g = 0 := by
  let M : Matrix (Fin (n + 1)) X.ι k := g.1
  have key : ∀ (j : ℕ) (hj : j < n + 1) (i : X.ι), M ⟨j, hj⟩ i = 0 := by
    intro j
    induction j with
    | zero => exact fun _ i => h i
    | succ j ih =>
      intro hj i
      have h0 := hom_mul_E g
      rw [weylModule_E] at h0
      have h1 : (M * X.E) ⟨j, by omega⟩ i = (weylE q (n + 1) n * M) ⟨j, by omega⟩ i :=
        congrFun (congrFun h0 _) _
      rw [weylE, shiftMat_mul_apply _ _ _ _ _ ⟨j + 1, hj⟩ (by push_cast; ring),
        Matrix.mul_apply, Finset.sum_eq_zero fun x _ => by rw [ih (by omega) x, zero_mul]] at h1
      have h3 := hq (n - j) (by omega) (by omega)
      have e : ((n - j : ℕ) : ℤ) = (n : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) := by omega
      rw [e] at h3
      exact (mul_eq_zero.mp h1.symm).resolve_left h3
  refine hom_ext ?_
  change M = 0
  ext ⟨j, hj⟩ i
  exact key j hj i

end Determined

/-! ### Divided powers, and the module `V_0` -/

section Divided

variable {q : kˣ} {n : ℕ}

/-- The divided powers of `V ⊗ V_n` are the powers divided by the quantum factorials when the
quantum integers `[1], …, [n + 1]` do not vanish. -/
theorem LusztigModule.isSmall_std_tensor_weyl
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → qInt q (i : ℤ) ≠ 0) :
    IsSmall (LusztigModule.std q ⊗ LusztigModule.weyl q n) := by
  have hT : IsTilting q (LusztigModule.std q ⊗ LusztigModule.weyl q n) :=
    isTilting_std.tensor (isTilting_weyl_of_qInt_ne_zero fun i h1 hi => h i h1 (by omega))
  refine hT.isGenuine.isSmall_of_qInt_ne_zero (fun i => ?_) h
  obtain ⟨b, a⟩ : Fin 2 × Fin (n + 1) := i
  have ha : (a : ℕ) < n + 1 := a.isLt
  change |(![1, -1] : Fin 2 → ℤ) b + ((n : ℤ) - 2 * ((a : ℕ) : ℤ))| ≤ ((n + 1 : ℕ) : ℤ)
  rw [abs_le]
  fin_cases b <;> simp <;> constructor <;> omega

variable (q)

/-- The one-dimensional Weyl module `V_0` is the unit object. -/
def weylModuleZeroIso : weylModule q 0 ≅ 𝟙_ (WeightModuleB q) :=
  isoOfEquiv finOneEquiv
    (by
      intro (i : Fin 1)
      change (0 : ℤ) = ((0 : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ)
      fin_cases i
      simp)
    (by
      have h : weylE q (0 + 1) ((0 : ℕ) : ℤ) = 0 := by
        ext i j
        have hi := i.isLt
        have hj := j.isLt
        rw [weylE, shiftMat_apply]
        exact if_neg (by omega)
      have h' : (weylModule q 0).E = (0 : Matrix (Fin 1) (Fin 1) k) := by
        rw [weylModule_E]
        exact h
      change (0 : Matrix Unit Unit k).submatrix finOneEquiv finOneEquiv = (weylModule q 0).E
      exact h'.symm)
    (by
      have h : weylF q (0 + 1) = 0 := by
        ext i j
        have hi := i.isLt
        have hj := j.isLt
        rw [weylF, shiftMat_apply]
        exact if_neg (by omega)
      have h' : (weylModule q 0).F = (0 : Matrix (Fin 1) (Fin 1) k) := by
        rw [weylModule_F]
        exact h
      change (0 : Matrix Unit Unit k).submatrix finOneEquiv finOneEquiv = (weylModule q 0).F
      exact h'.symm)

end Divided

end QuantumSl2

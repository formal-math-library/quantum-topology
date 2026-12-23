import Canon.AlgebraicTopology.StableHomotopy.SphereFamily
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Canon.Lemmas.StableHomotopy.EquivariantHomotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The universal family of spheres bounds

The Pontryagin–Thom collapse `Σⁿ (BΓ')₊ → Σⁿ MTΓ` of the universal family of spheres becomes
null-homotopic after the stabilisation map `Σⁿ MTΓ → Σⁿ⁺¹ MTΓ'`: the family of spheres bounds the
family of discs. On the Grassmannian models the null-homotopy has two stages. In the first the
new coordinate vector `e` of the frame `(e, b₁, …, b_n)` is turned into `b₀`, and in the second,
which needs no aligned representatives, the vector is pushed out of the unit disc along `e`.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

section Linear

variable {q n m : ℕ}

/-- The matrix `A` with the row `d` added at the new coordinate of `ℝ^{q+(n+1)}`. -/
def consRow (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (d : Fin m → ℝ) :
    Matrix (Fin q ⊕ Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of (cons (fun i => A i) d)

/-- The rows of `consRow A d` at the first `q` coordinates are the rows of `A` there. -/
@[simp]
theorem consRow_inl (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (d : Fin m → ℝ) (i : Fin q)
    (k : Fin m) : consRow A d (Sum.inl i) k = A (Sum.inl i) k :=
  rfl

/-- The row of `consRow A d` at the new coordinate is `d`. -/
@[simp]
theorem consRow_inr_zero (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (d : Fin m → ℝ) (k : Fin m) :
    consRow A d (Sum.inr 0) k = d k :=
  rfl

/-- The row of `consRow A d` at the coordinate after the `j`-th of the last `n + 1` is the row of
`A` at the `j`-th of its last `n` coordinates. -/
@[simp]
theorem consRow_inr_succ (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (d : Fin m → ℝ) (j : Fin n)
    (k : Fin m) : consRow A d (Sum.inr j.succ) k = A (Sum.inr j) k := by
  simp [consRow]

/-- The product `(consRow A d)ᵀ * consRow B e` is `Aᵀ * B` plus the outer product of the rows `d`
and `e`. -/
theorem transpose_consRow_mul_consRow (A B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ)
    (d e : Fin m → ℝ) : (consRow A d)ᵀ * consRow B e = Aᵀ * B + vecMulVec d e := by
  ext j k
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, vecMulVec_apply]
  ring

/-- The transpose of `consRow A d` takes the vector `cons v a` to `Aᵀ *ᵥ v + a • d`. -/
theorem transpose_consRow_mulVec_cons (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (d : Fin m → ℝ)
    (v : Fin q ⊕ Fin n → ℝ) (a : ℝ) : (consRow A d)ᵀ *ᵥ cons v a = Aᵀ *ᵥ v + a • d := by
  ext j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring

/-- Multiplying `consRow A d` on the right by a matrix `R` multiplies both the matrix `A` and the
row `d` on the right by `R`. -/
theorem consRow_mul (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (d : Fin m → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : consRow A d * R = consRow (A * R) (d ᵥ* R) := by
  ext i k
  rcases i with i | j
  · simp [Matrix.mul_apply]
  · induction j using Fin.cases with
    | zero => simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    | succ j => simp [Matrix.mul_apply]

/-- Adding the row `d` at the new coordinate of `ℝ^{q+(n+1)}` commutes with adding a zero row at the
new coordinate of `ℝ^{(q+1)+n}`. -/
theorem consRow_snocRow (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (d : Fin m → ℝ) :
    consRow (snocRow A) d = snocRow (consRow A d) :=
  congrArg Matrix.of (cons_snoc (fun i => A i) 0 d)

/-- The matrix `consRow (A y) (d y)` depends continuously on `y` when the matrix `A y` and the row
`d y` do. -/
theorem continuous_consRow {Y : Type*} [TopologicalSpace Y]
    {A : Y → Matrix (Fin q ⊕ Fin n) (Fin m) ℝ} {d : Y → Fin m → ℝ} (hA : Continuous A)
    (hd : Continuous d) : Continuous fun y => consRow (A y) (d y) :=
  continuous_cons (α := Fin m → ℝ) (f := fun y i => A y i) hA hd

/-- Multiplying every entry of the family `cons v a` by a real number `μ` gives the family `cons (μ
v) (μ a)`. -/
theorem cons_smul (μ : ℝ) (v : Fin q ⊕ Fin n → ℝ) (a : ℝ) :
    (fun i => μ * cons v a i) = cons (fun i => μ * v i) (μ * a) := by
  funext i
  rcases i with i | j
  · rfl
  · induction j using Fin.cases with
    | zero => rfl
    | succ j => simp

/-- The difference of the families `snoc u a` and `snoc v b` is `snoc (u - v) (a - b)`. -/
theorem snoc_sub_snoc (u v : Fin q ⊕ Fin n → ℝ) (a b : ℝ) :
    snoc u a - snoc v b = snoc (u - v) (a - b) := by
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  · simp

/-- The matrix `snocRow A` takes a vector `c` to the vector `A *ᵥ c` with the value zero at the new
coordinate. -/
theorem snocRow_mulVec (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (c : Fin m → ℝ) :
    snocRow A *ᵥ c = snoc (A *ᵥ c) 0 := by
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp [Matrix.mulVec, dotProduct]
    | cast i => simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

/-- The component `w - B Bᵀ w` of a vector `w` orthogonal to the vectors of a frame `B`. -/
def perp (B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (w : Fin q ⊕ Fin n → ℝ) : Fin q ⊕ Fin n → ℝ :=
  w - B *ᵥ (Bᵀ *ᵥ w)

/-- For a frame `B` with `Bᵀ * B = 1`, the vector `perp B w` is orthogonal to the vectors of the
frame: `Bᵀ *ᵥ perp B w = 0`. -/
theorem transpose_mulVec_perp {B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ} (hB : Bᵀ * B = 1)
    (w : Fin q ⊕ Fin n → ℝ) : Bᵀ *ᵥ perp B w = 0 := by
  unfold perp
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, sub_self]

/-- For a frame `B` with `Bᵀ * B = 1`, the squared length of `perp B w` is the squared length of `w`
minus that of the coefficient vector `Bᵀ *ᵥ w`. -/
theorem perp_dotProduct {B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ} (hB : Bᵀ * B = 1)
    (w : Fin q ⊕ Fin n → ℝ) :
    perp B w ⬝ᵥ perp B w = w ⬝ᵥ w - (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) := by
  have h1 : perp B w ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ w)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_mulVec_perp hB,
      zero_dotProduct]
  have h2 : (B *ᵥ (Bᵀ *ᵥ w)) ⬝ᵥ w = (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  calc perp B w ⬝ᵥ perp B w = perp B w ⬝ᵥ w - perp B w ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ w)) := by
        conv_lhs => rw [show perp B w = w - B *ᵥ (Bᵀ *ᵥ w) from rfl, dotProduct_sub]
        rfl
    _ = w ⬝ᵥ w - (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) := by
        rw [h1, sub_zero, show perp B w = w - B *ᵥ (Bᵀ *ᵥ w) from rfl, sub_dotProduct, h2]

/-- The vector `perp B w` does not change when the frame `B` is multiplied on the right by a matrix
`R` with `R * Rᵀ = 1`. -/
theorem perp_mul (B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R * Rᵀ = 1) (w : Fin q ⊕ Fin n → ℝ) : perp (B * R) w = perp B w := by
  unfold perp
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ R, hR, Matrix.one_mulVec]

/-- For the frame `snocRow B` and the vector `snoc (μ w) τ`, the orthogonal component `perp` is
`snoc (μ (perp B w)) τ`. -/
theorem perp_snocRow (B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (w : Fin q ⊕ Fin n → ℝ) (μ τ : ℝ) :
    perp (snocRow B) (snoc (fun i => μ * w i) τ) = snoc (fun i => μ * perp B w i) τ := by
  have h : (fun i => μ * w i) = μ • w := rfl
  unfold perp
  rw [transpose_snocRow_mulVec_snoc, snocRow_mulVec, snoc_sub_snoc, sub_zero, h, Matrix.mulVec_smul,
    Matrix.mulVec_smul, ← smul_sub]
  rfl

/-- The vector `perp (B y) (w y)` depends continuously on `y` when the frame `B y` and the vector `w
y` do. -/
theorem continuous_perp {Y : Type*} [TopologicalSpace Y]
    {B : Y → Matrix (Fin q ⊕ Fin n) (Fin m) ℝ} {w : Y → Fin q ⊕ Fin n → ℝ} (hB : Continuous B)
    (hw : Continuous w) : Continuous fun y => perp (B y) (w y) :=
  hw.sub (hB.matrix_mulVec (hB.matrix_transpose.matrix_mulVec hw))

end Linear

section Turn

variable {q n : ℕ}

/-- The frame `(α e + β b₀, b₁, …, b_n)` of `ℝ^{q+(n+1)}`, for a frame `B = (b₀, …, b_n)` of
`ℝ^{q+n}` and the new coordinate vector `e`. -/
def turnFrame (α β : ℝ) (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) :
    Matrix (Fin q ⊕ Fin (n + 1)) (Fin (n + 1)) ℝ :=
  consRow (B * diagonal (Fin.cons β fun _ => 1)) (Pi.single 0 α)

/-- The vector `w + ((a - z) α - a) b₀ + (z - a) β e` of `ℝ^{q+(n+1)}`. -/
def turnVec (α β : ℝ) (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) (w : Fin q ⊕ Fin n → ℝ)
    (a z : ℝ) : Fin q ⊕ Fin (n + 1) → ℝ :=
  cons (fun i => w i + ((a - z) * α - a) * B i 0) ((z - a) * β)

/-- For `α ^ 2 + β ^ 2 = 1`, the square of the diagonal matrix with the entries `β, 1, …, 1` plus
the outer product with itself of the vector with the single entry `α` at the index `0` is the
identity matrix. -/
theorem diagonal_cons_mul_self_add (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    diagonal (Fin.cons β fun _ => 1 : Fin (n + 1) → ℝ) * diagonal (Fin.cons β fun _ => 1) +
      vecMulVec (Pi.single 0 α) (Pi.single 0 α) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext j k
  induction j using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero =>
      simp [vecMulVec_apply]
      nlinarith
    | succ k => simp [vecMulVec_apply, (Fin.succ_ne_zero k).symm]
  | succ j =>
    induction k using Fin.cases with
    | zero => simp [vecMulVec_apply, Fin.succ_ne_zero]
    | succ k => simp [vecMulVec_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.succ_ne_zero]

/-- For `α ^ 2 + β ^ 2 = 1` and a frame `B` with `Bᵀ * B = 1`, the frame `turnFrame α β B` is
orthonormal as well. -/
theorem transpose_turnFrame_mul_turnFrame {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1)
    {B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ} (hB : Bᵀ * B = 1) :
    (turnFrame α β B)ᵀ * turnFrame α β B = 1 := by
  unfold turnFrame
  rw [transpose_consRow_mul_consRow, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ B, hB, Matrix.one_mul, diagonal_cons_mul_self_add α β h]

/-- The coefficient of index `k` of `Bᵀ` applied to the vector `w + κ b₀`, for `b₀` the first column
of `B`, is `(Bᵀ *ᵥ w) k + κ * (Bᵀ * B) k 0`. -/
theorem transpose_mulVec_add_col (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
    (w : Fin q ⊕ Fin n → ℝ) (κ : ℝ) (k : Fin (n + 1)) :
    (Bᵀ *ᵥ fun i => w i + κ * B i 0) k = (Bᵀ *ᵥ w) k + κ * (Bᵀ * B) k 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For a frame `B` with `Bᵀ * B = 1` and a vector `w` whose coefficients along the last `n` vectors
of `B` vanish, the vector `turnVec α β B w a z` with `a = (Bᵀ *ᵥ w) 0` is orthogonal to the vectors
of the frame `turnFrame α β B`, for all `α`, `β` and `z`. -/
theorem transpose_turnFrame_mulVec_turnVec (α β : ℝ)
    {B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ} (hB : Bᵀ * B = 1) {w : Fin q ⊕ Fin n → ℝ}
    (hw : ∀ j : Fin n, (Bᵀ *ᵥ w) j.succ = 0) (z : ℝ) :
    (turnFrame α β B)ᵀ *ᵥ turnVec α β B w ((Bᵀ *ᵥ w) 0) z = 0 := by
  unfold turnFrame turnVec
  rw [transpose_consRow_mulVec_cons, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← Matrix.mulVec_mulVec]
  ext k
  rw [Pi.add_apply, Matrix.mulVec_diagonal, transpose_mulVec_add_col, hB]
  induction k using Fin.cases with
  | zero =>
    simp
    ring
  | succ k => simp [hw k, Fin.succ_ne_zero]

/-- For `α ^ 2 + β ^ 2 = 1`, a frame `B` with `Bᵀ * B = 1` and a vector `w` with `w ⬝ᵥ w ≤ 1`, the
squared length of `turnVec α β B w a z`, with `a = (Bᵀ *ᵥ w) 0` and `z = √(1 - w ⬝ᵥ w)`, is `1 - 2 *
a * z`. -/
theorem turnVec_dotProduct {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1)
    {B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ} (hB : Bᵀ * B = 1) {w : Fin q ⊕ Fin n → ℝ}
    (hw : w ⬝ᵥ w ≤ 1) :
    turnVec α β B w ((Bᵀ *ᵥ w) 0) √(1 - w ⬝ᵥ w) ⬝ᵥ turnVec α β B w ((Bᵀ *ᵥ w) 0) √(1 - w ⬝ᵥ w) =
      1 - 2 * (Bᵀ *ᵥ w) 0 * √(1 - w ⬝ᵥ w) := by
  have h2 : ∑ i, B i 0 * B i 0 = 1 := by
    have h' := congrFun (congrFun hB 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h'
  have hz : √(1 - w ⬝ᵥ w) * √(1 - w ⬝ᵥ w) = 1 - w ⬝ᵥ w := Real.mul_self_sqrt (sub_nonneg.2 hw)
  have ha : (Bᵀ *ᵥ w) 0 = ∑ i, B i 0 * w i := rfl
  unfold turnVec
  rw [cons_dotProduct]
  have h3 : (fun i => w i + (((Bᵀ *ᵥ w) 0 - √(1 - w ⬝ᵥ w)) * α - (Bᵀ *ᵥ w) 0) * B i 0) ⬝ᵥ
      (fun i => w i + (((Bᵀ *ᵥ w) 0 - √(1 - w ⬝ᵥ w)) * α - (Bᵀ *ᵥ w) 0) * B i 0) =
      w ⬝ᵥ w + 2 * (((Bᵀ *ᵥ w) 0 - √(1 - w ⬝ᵥ w)) * α - (Bᵀ *ᵥ w) 0) * (Bᵀ *ᵥ w) 0 +
        (((Bᵀ *ᵥ w) 0 - √(1 - w ⬝ᵥ w)) * α - (Bᵀ *ᵥ w) 0) ^ 2 := by
    calc _ = ∑ i, (w i * w i + 2 * (((Bᵀ *ᵥ w) 0 - √(1 - w ⬝ᵥ w)) * α - (Bᵀ *ᵥ w) 0) *
          (B i 0 * w i) + (((Bᵀ *ᵥ w) 0 - √(1 - w ⬝ᵥ w)) * α - (Bᵀ *ᵥ w) 0) ^ 2 *
            (B i 0 * B i 0)) := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            h2, ← ha]
          simp only [dotProduct]
          ring
  rw [h3]
  linear_combination ((Bᵀ *ᵥ w) 0 - √(1 - w ⬝ᵥ w)) ^ 2 * h + hz

/-- At `α = 1` and `β = 0` the frame `turnFrame α β B` is the new coordinate vector followed by the
last `n` vectors of `B`. -/
theorem turnFrame_one_zero (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) :
    turnFrame 1 0 B = consFrame (tailFrame B) := by
  ext i k
  rcases i with i | j
  · induction k using Fin.cases with
    | zero => simp [turnFrame]
    | succ k => simp [turnFrame]
  · induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => simp [turnFrame]
      | succ k => simp [turnFrame, (Fin.succ_ne_zero k)]
    | succ j =>
      induction k using Fin.cases with
      | zero => simp [turnFrame]
      | succ k => simp [turnFrame]

/-- At `α = 1`, `β = 0` and `z = √(1 - w ⬝ᵥ w)` the vector `turnVec α β B w a z` is `collapseVec B
w` with the value zero at the new coordinate, for every `a`. -/
theorem turnVec_one_zero (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) (w : Fin q ⊕ Fin n → ℝ)
    (a : ℝ) : turnVec 1 0 B w a √(1 - w ⬝ᵥ w) = cons (collapseVec B w) 0 := by
  unfold turnVec collapseVec
  congr 1
  · funext i
    ring
  · ring

/-- At `α = 0` and `β = 1` the frame `turnFrame α β B` is the matrix `B` with a zero row added at
the new coordinate. -/
theorem turnFrame_zero_one (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) :
    turnFrame 0 1 B = consRow B 0 := by
  have h : (Fin.cons 1 fun _ => 1 : Fin (n + 1) → ℝ) = fun _ => 1 := by
    funext k
    induction k using Fin.cases with
    | zero => rfl
    | succ k => simp
  unfold turnFrame
  rw [h, Matrix.diagonal_one, Matrix.mul_one, Pi.single_zero]

/-- The block matrix `succDiag S` commutes with the diagonal matrix with the entries `β, 1, …, 1`.
-/
theorem succDiag_mul_diagonal_cons (S : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    succDiag S * diagonal (Fin.cons β fun _ => 1) =
      diagonal (Fin.cons β fun _ => 1) * succDiag S := by
  ext j k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  induction j using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => simp [mul_comm]
    | succ k => simp
  | succ j =>
    induction k using Fin.cases with
    | zero => simp
    | succ k => simp

/-- The row vector with the single entry `α` at the index `0` is not changed by right multiplication
with the block matrix `succDiag S`. -/
theorem single_vecMul_succDiag (S : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    (Pi.single 0 α : Fin (n + 1) → ℝ) ᵥ* succDiag S = Pi.single 0 α := by
  ext k
  induction k using Fin.cases with
  | zero => simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  | succ k => simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.succ_ne_zero]

/-- Turning a frame commutes with right multiplication by the block matrix `succDiag S`: `turnFrame
α β (B * succDiag S) = turnFrame α β B * succDiag S`. -/
theorem turnFrame_mul_succDiag (α β : ℝ) (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    turnFrame α β (B * succDiag S) = turnFrame α β B * succDiag S := by
  unfold turnFrame
  rw [consRow_mul, single_vecMul_succDiag, Matrix.mul_assoc, Matrix.mul_assoc,
    succDiag_mul_diagonal_cons]

/-- Turning a frame commutes with adding a zero row at the new coordinate of `ℝ^{(q+1)+n}`. -/
theorem turnFrame_snocRow (α β : ℝ) (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) :
    turnFrame α β (snocRow B) = snocRow (turnFrame α β B) := by
  unfold turnFrame
  rw [snocRow_mul, consRow_snocRow]

/-- For the frame `snocRow B`, the vector `turnVec` of `snoc (μ w) τ`, `μ * a` and `μ * z` is `snoc
(μ (turnVec α β B w a z)) τ`. -/
theorem turnVec_snoc (α β : ℝ) (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
    (w : Fin q ⊕ Fin n → ℝ) (a z μ τ : ℝ) :
    turnVec α β (snocRow B) (snoc (fun i => μ * w i) τ) (μ * a) (μ * z) =
      snoc (fun i => μ * turnVec α β B w a z i) τ := by
  unfold turnVec
  rw [cons_smul, ← cons_snoc]
  congr 1
  · funext i
    rcases i with i | j
    · induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [snoc_inl_castSucc, snocRow_inl_castSucc]
        ring
    · simp only [snoc_inr, snocRow_inr]
      ring
  · ring

end Turn

section Lift

variable {Γ : Type} [Group Γ] {q n m : ℕ} {P : Type} {c : Bool}
  (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] {W T : Type*}

/-- The family of maps out of the Thom space induced by a family of maps on the disc bundle that
is invariant under the group and takes the vectors of length one to a fixed point, the image of
the base point. -/
def Space.liftFamily (Ψ : Disc P c q n m → T → W) (w₀ : W)
    (h1 : ∀ x t, x.1.2.2 ⬝ᵥ x.1.2.2 = 1 → Ψ x t = w₀)
    (h2 : ∀ γ x t, Ψ (Disc.smul ρ γ x) t = Ψ x t) (p : Space ρ P c n q × T) : W :=
  Quotient.lift (Sum.elim (fun x => Ψ x p.2) fun _ => w₀) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · rcases a with x | u <;> rcases b with y | v
      · exact (h1 x p.2 h.1).trans (h1 y p.2 h.2).symm
      · exact h1 x p.2 h.1
      · exact (h1 y p.2 h.2).symm
      · rfl
    · rcases a with x | u
      · exact (h2 γ x p.2).symm
      · rfl) p.1

/-- The map on the product of the Thom space with a locally compact space `T` induced by a family
`Ψ` of maps on the disc bundle is continuous when `Ψ` is jointly continuous. -/
theorem Space.continuous_liftFamily [TopologicalSpace P] [TopologicalSpace T]
    [LocallyCompactSpace T] [TopologicalSpace W] {Ψ : Disc P c q n m → T → W} {w₀ : W}
    (h1 : ∀ x t, x.1.2.2 ⬝ᵥ x.1.2.2 = 1 → Ψ x t = w₀)
    (h2 : ∀ γ x t, Ψ (Disc.smul ρ γ x) t = Ψ x t)
    (hΨ : Continuous fun p : Disc P c q n m × T => Ψ p.1 p.2) :
    Continuous (Space.liftFamily ρ Ψ w₀ h1 h2) := by
  refine (isQuotientMap_quotient_mk' (s := setoid ρ P c n q)).continuous_lift_prod_left ?_
  refine ((hΨ.sumElim (continuous_const (y := w₀))).comp
    (Homeomorph.sumProdDistrib (X := Disc P c q n m) (Y := Unit) (Z := T)).continuous).congr ?_
  rintro ⟨x | u, t⟩ <;> rfl

end Lift

namespace Disc

variable {Γ' : Type} [Group Γ'] {q n : ℕ} {P' P'' : Type}

/-- The new coordinate of the vector in the second stage of the null-homotopy, for a point
`(p, B, w)` with `c = Bᵀ w`: it moves from `√(1 - |w|²) - |c|` at the time `0` to
`-√(|c|² + 1 - |w|²)` at the time `1`. -/
noncomputable def height (s : I) (x : Disc P' false q n (n + 1)) : ℝ :=
  (1 - (s : ℝ)) * (√(1 - x.1.2.2 ⬝ᵥ x.1.2.2) - √(coef x ⬝ᵥ coef x)) -
    (s : ℝ) * √(coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2))

/-- The squared length of the coefficient vector `coef x` of a point of the disc bundle is
non-negative. -/
theorem coef_dotProduct_nonneg {c : Bool} {m : ℕ} (x : Disc P' c q n m) :
    0 ≤ coef x ⬝ᵥ coef x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The square of `height s x` is at most `|c|² + (1 - |w|²)`, for `c = coef x` and `w` the vector
of the point `x`. -/
theorem height_sq_le (s : I) (x : Disc P' false q n (n + 1)) :
    height s x ^ 2 ≤ coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
  have hA : 0 ≤ coef x ⬝ᵥ coef x := coef_dotProduct_nonneg x
  have hZ : 0 ≤ 1 - x.1.2.2 ⬝ᵥ x.1.2.2 := sub_nonneg.2 x.2.2.2
  have ha := Real.sqrt_nonneg (coef x ⬝ᵥ coef x)
  have hz := Real.sqrt_nonneg (1 - x.1.2.2 ⬝ᵥ x.1.2.2)
  have hr := Real.sqrt_nonneg (coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2))
  have ha2 := Real.mul_self_sqrt hA
  have hz2 := Real.mul_self_sqrt hZ
  have hr2 := Real.mul_self_sqrt (add_nonneg hA hZ)
  have h1 : (√(1 - x.1.2.2 ⬝ᵥ x.1.2.2) - √(coef x ⬝ᵥ coef x)) ^ 2 ≤
      √(coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) ^ 2 := by
    nlinarith [mul_nonneg ha hz]
  obtain ⟨h2, h3⟩ := abs_le_of_sq_le_sq' h1 hr
  have hlo := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 s.2.2)
  have hhi := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 s.2.2)
  have hsr := mul_nonneg s.2.1 hr
  have hlo' : -√(coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) ≤ height s x := by
    unfold height
    linarith
  have hhi' : height s x ≤ √(coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) := by
    unfold height
    linarith
  calc height s x ^ 2 ≤ √(coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) ^ 2 := sq_le_sq' hlo' hhi'
    _ = coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by rw [sq, hr2]

/-- The point of the second stage of the null-homotopy over a point `(p, B, w)`, at the time `s`:
the frame `B` in `ℝ^{q+(n+1)}`, with the component of `w` orthogonal to `B` moved to the height
`height s` of the new coordinate. -/
noncomputable def sink (f : P' → P'') (s : I) (x : Disc P' false q n (n + 1)) :
    Disc P'' true q (n + 1) (n + 1) :=
  ⟨(f x.1.1, consRow x.1.2.1 0, cons (perp x.1.2.1 x.1.2.2) (height s x)), by
    refine ⟨?_, fun _ => ?_, ?_⟩
    · change (consRow x.1.2.1 0)ᵀ * consRow x.1.2.1 0 = 1
      rw [transpose_consRow_mul_consRow, x.2.1]
      simp
    · change (consRow x.1.2.1 0)ᵀ *ᵥ cons (perp x.1.2.1 x.1.2.2) (height s x) = 0
      rw [transpose_consRow_mulVec_cons, transpose_mulVec_perp x.2.1, smul_zero, add_zero]
    · change cons (perp x.1.2.1 x.1.2.2) (height s x) ⬝ᵥ
        cons (perp x.1.2.1 x.1.2.2) (height s x) ≤ 1
      rw [cons_dotProduct, perp_dotProduct x.2.1]
      have h := height_sq_le s x
      have e : coef x = x.1.2.1ᵀ *ᵥ x.1.2.2 := rfl
      rw [e] at h
      nlinarith⟩

/-- The squared length of the vector of `sink f s x` is `|w|² - |c|² + (height s x)²`, for `w` the
vector of `x` and `c = coef x`. -/
theorem sink_dotProduct (f : P' → P'') (s : I) (x : Disc P' false q n (n + 1)) :
    (sink f s x).1.2.2 ⬝ᵥ (sink f s x).1.2.2 =
      x.1.2.2 ⬝ᵥ x.1.2.2 - coef x ⬝ᵥ coef x + height s x ^ 2 := by
  change cons (perp x.1.2.1 x.1.2.2) (height s x) ⬝ᵥ cons (perp x.1.2.1 x.1.2.2) (height s x) = _
  rw [cons_dotProduct, perp_dotProduct x.2.1, sq]
  rfl

/-- Over the vectors of length one the second stage stays at the base point. -/
theorem sink_dotProduct_of_eq_one (f : P' → P'') (s : I) {x : Disc P' false q n (n + 1)}
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1) : (sink f s x).1.2.2 ⬝ᵥ (sink f s x).1.2.2 = 1 := by
  have hh : height s x = -√(coef x ⬝ᵥ coef x) := by
    unfold height
    rw [hx, sub_self, Real.sqrt_zero, add_zero]
    ring
  rw [sink_dotProduct, hh, hx, neg_sq, Real.sq_sqrt (coef_dotProduct_nonneg x)]
  ring

/-- The second stage ends at the base point. -/
theorem sink_one_dotProduct (f : P' → P'') (x : Disc P' false q n (n + 1)) :
    (sink f 1 x).1.2.2 ⬝ᵥ (sink f 1 x).1.2.2 = 1 := by
  have hh : height 1 x = -√(coef x ⬝ᵥ coef x + (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) := by
    unfold height
    rw [Set.Icc.coe_one]
    ring
  rw [sink_dotProduct, hh, neg_sq, Real.sq_sqrt (add_nonneg (coef_dotProduct_nonneg x)
    (sub_nonneg.2 x.2.2.2))]
  ring

/-- The height `height s x` does not change when the group acts on the point `x` of the disc bundle.
-/
theorem height_smul [MulAction Γ' P'] (ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ) (s : I)
    (g : Γ') (x : Disc P' false q n (n + 1)) : height s (smul ρ' g x) = height s x := by
  have hR : (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ *
      (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).1 (ρ' g).2
  have h : coef (smul ρ' g x) ⬝ᵥ coef (smul ρ' g x) = coef x ⬝ᵥ coef x := by
    rw [coef_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR,
      Matrix.one_mulVec]
  unfold height
  rw [h]
  rfl

/-- For an equivariant map `f`, the second stage `sink f s` commutes with the action of the group on
the disc bundles. -/
theorem sink_smul [MulAction Γ' P'] [MulAction Γ' P'']
    (ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ) {f : P' → P''}
    (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p) (s : I) (g : Γ')
    (x : Disc P' false q n (n + 1)) : sink f s (smul ρ' g x) = smul ρ' g (sink f s x) := by
  have hR : (ρ' g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
      (ρ' g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).1 (ρ' g⁻¹).2
  refine Subtype.ext (Prod.ext (hf g _) (Prod.ext ?_ ?_))
  · change consRow (x.1.2.1 * (ρ' g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 =
      consRow x.1.2.1 0 * (ρ' g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    rw [consRow_mul, Matrix.zero_vecMul]
  · change cons (perp (x.1.2.1 * (ρ' g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x.1.2.2)
      (height s (smul ρ' g x)) = cons (perp x.1.2.1 x.1.2.2) (height s x)
    rw [perp_mul _ hR, height_smul]

/-- Raising a point `x` of the disc bundle one level up at the time `t` multiplies its height
`height s x` by `√(1 - (2 t - 1)²)`. -/
theorem height_raise (s t : I) (x : Disc P' false q n (n + 1)) :
    height s (raise t x) = √(1 - (2 * (t : ℝ) - 1) ^ 2) * height s x := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  have hμ := Real.mul_self_sqrt ht
  have h1 : coef (raise t x) ⬝ᵥ coef (raise t x) =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * (coef x ⬝ᵥ coef x) := by
    rw [coef_raise, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hμ]
  have h2 : 1 - (raise t x).1.2.2 ⬝ᵥ (raise t x).1.2.2 =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * (1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
    rw [raise_dotProduct]
    ring
  unfold height
  rw [h1, h2, ← mul_add, Real.sqrt_mul ht, Real.sqrt_mul ht, Real.sqrt_mul ht]
  ring

/-- The second stage `sink f s` commutes with raising a point of the disc bundle one level up. -/
theorem sink_raise (f : P' → P'') (s t : I) (x : Disc P' false q n (n + 1)) :
    sink f s (raise t x) = raise t (sink f s x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (consRow_snocRow _ _) ?_))
  change cons (perp (snocRow x.1.2.1)
      (snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1)))
      (height s (raise t x)) =
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * cons (perp x.1.2.1 x.1.2.2) (height s x) i)
      (2 * (t : ℝ) - 1)
  rw [perp_snocRow, height_raise, cons_snoc, cons_smul]

/-- The second stage is natural in the map `f`: if `f ∘ τ' = τ'' ∘ f`, then `sink f s` takes
`Disc.map τ' x` to `Disc.map τ''` of `sink f s x`. -/
theorem sink_map (f : P' → P'') {τ' : P' → P'} {τ'' : P'' → P''}
    (h : ∀ p, f (τ' p) = τ'' (f p)) (s : I) (x : Disc P' false q n (n + 1)) :
    sink f s (Disc.map τ' x) = Disc.map τ'' (sink f s x) :=
  Subtype.ext (Prod.ext (h _) rfl)

/-- The height `height s x` is jointly continuous in the point `x` of the disc bundle and the time
`s`. -/
theorem continuous_height [TopologicalSpace P'] :
    Continuous fun p : Disc P' false q n (n + 1) × I => height p.2 p.1 := by
  have hc : Continuous fun p : Disc P' false q n (n + 1) × I => coef p.1 :=
    continuous_coef.comp continuous_fst
  have hw : Continuous fun p : Disc P' false q n (n + 1) × I => p.1.1.2.2 :=
    (continuous_subtype_val.comp continuous_fst).snd.snd
  have hs : Continuous fun p : Disc P' false q n (n + 1) × I => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hcc := hc.dotProduct hc
  have hww : Continuous fun p : Disc P' false q n (n + 1) × I => 1 - p.1.1.2.2 ⬝ᵥ p.1.1.2.2 :=
    continuous_const.sub (hw.dotProduct hw)
  exact ((continuous_const.sub hs).mul
    ((Real.continuous_sqrt.comp hww).sub (Real.continuous_sqrt.comp hcc))).sub
      (hs.mul (Real.continuous_sqrt.comp (hcc.add hww)))

/-- For a continuous map `f`, the point `sink f s x` is jointly continuous in the point `x` of the
disc bundle and the time `s`. -/
theorem continuous_sink [TopologicalSpace P'] [TopologicalSpace P''] {f : P' → P''}
    (hf : Continuous f) :
    Continuous fun p : Disc P' false q n (n + 1) × I => sink f p.2 p.1 := by
  have hval : Continuous fun p : Disc P' false q n (n + 1) × I => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  exact Continuous.subtype_mk ((hf.comp hval.fst).prodMk
    ((continuous_consRow hval.snd.fst continuous_const).prodMk
      (continuous_cons (continuous_perp hval.snd.fst hval.snd.snd) continuous_height))) _

end Disc

namespace Disc

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {q n : ℕ} {P P' P'' : Type}

/-- The point of the first stage of the null-homotopy over an aligned point `(p, B, w)`, with
`w = a b₀ + w'` and `z = √(1 - |w|²)`, for a point `(α, β)` of the unit circle: the frame
`(α e + β b₀, b₁, …, b_n)` of `ℝ^{q+(n+1)}` with the vector `w' + (a - z) (α b₀ - β e)`. -/
noncomputable def turn (f : P' → P'') (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (x : {x : Disc P' false q n (n + 1) // IsAligned x}) : Disc P'' true q (n + 1) (n + 1) :=
  ⟨(f x.1.1.1, turnFrame α β x.1.1.2.1,
      turnVec α β x.1.1.2.1 x.1.1.2.2 (coef x.1 0) √(1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2)), by
    refine ⟨transpose_turnFrame_mul_turnFrame h x.1.2.1, fun _ =>
      transpose_turnFrame_mulVec_turnVec α β x.1.2.1 x.2.2 _, ?_⟩
    change turnVec α β x.1.1.2.1 x.1.1.2.2 ((x.1.1.2.1ᵀ *ᵥ x.1.1.2.2) 0)
        √(1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2) ⬝ᵥ
      turnVec α β x.1.1.2.1 x.1.1.2.2 ((x.1.1.2.1ᵀ *ᵥ x.1.1.2.2) 0)
        √(1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2) ≤ 1
    rw [turnVec_dotProduct h x.1.2.1 x.1.2.2.2]
    have h1 := Real.sqrt_nonneg (1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2)
    have h2 : 0 ≤ (x.1.1.2.1ᵀ *ᵥ x.1.1.2.2) 0 := x.2.1
    nlinarith [mul_nonneg h2 h1]⟩

/-- The point `turn f α β h x` depends only on the numbers `α` and `β`, not on the proof `h` that
they lie on the unit circle. -/
theorem turn_congr (f : P' → P'') {α β α' β' : ℝ} (h : α ^ 2 + β ^ 2 = 1) (hα : α = α')
    (hβ : β = β') (x : {x : Disc P' false q n (n + 1) // IsAligned x}) :
    turn f α β h x = turn f α' β' (hα ▸ hβ ▸ h) x := by
  subst hα hβ
  rfl

/-- The squared length of the vector of `turn f α β h x`, for an aligned point `x` with the vector
`w`, is `1 - 2 * a * √(1 - |w|²)`, where `a` is the coefficient of `w` along the first vector of the
frame. -/
theorem turn_dotProduct (f : P' → P'') (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (x : {x : Disc P' false q n (n + 1) // IsAligned x}) :
    (turn f α β h x).1.2.2 ⬝ᵥ (turn f α β h x).1.2.2 =
      1 - 2 * coef x.1 0 * √(1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2) :=
  turnVec_dotProduct h x.1.2.1 x.1.2.2.2

/-- The first stage starts at the stabilisation of the collapse. -/
theorem turn_one_zero {f : P' → P''} {f₀ : P' → P} {f₁ : P → P''} (hf : ∀ p, f p = f₁ (f₀ p))
    (h : (1 : ℝ) ^ 2 + 0 ^ 2 = 1) (x : {x : Disc P' false q n (n + 1) // IsAligned x}) :
    turn f 1 0 h x = Disc.stab f₁ (collapse f₀ x) :=
  Subtype.ext (Prod.ext (hf _) (Prod.ext (turnFrame_one_zero _) (turnVec_one_zero _ _ _)))

/-- The first stage ends at the start of the second. -/
theorem turn_zero_one (f : P' → P'') (h : (0 : ℝ) ^ 2 + 1 ^ 2 = 1)
    (x : {x : Disc P' false q n (n + 1) // IsAligned x}) : turn f 0 1 h x = sink f 0 x.1 := by
  have hc : ∀ i, (x.1.1.2.1 *ᵥ (x.1.1.2.1ᵀ *ᵥ x.1.1.2.2)) i = x.1.1.2.1 i 0 * coef x.1 0 := by
    intro i
    change ∑ k, x.1.1.2.1 i k * coef x.1 k = _
    rw [Fin.sum_univ_succ]
    simp [x.2.2]
  have hcc : coef x.1 ⬝ᵥ coef x.1 = coef x.1 0 * coef x.1 0 := by
    change ∑ k, coef x.1 k * coef x.1 k = _
    rw [Fin.sum_univ_succ]
    simp [x.2.2]
  refine Subtype.ext (Prod.ext rfl (Prod.ext (turnFrame_zero_one _) ?_))
  change turnVec 0 1 x.1.1.2.1 x.1.1.2.2 (coef x.1 0) √(1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2) =
    cons (perp x.1.1.2.1 x.1.1.2.2) (height 0 x.1)
  unfold turnVec
  congr 1
  · funext i
    change _ = x.1.1.2.2 i - (x.1.1.2.1 *ᵥ (x.1.1.2.1ᵀ *ᵥ x.1.1.2.2)) i
    rw [hc]
    ring
  · unfold height
    rw [hcc, Real.sqrt_mul_self x.2.1, Set.Icc.coe_zero]
    ring

/-- Under the hypotheses `IsSphereQuotient ι ρ ρ'`, the action of an element `ι γ` on a point of the
disc bundle keeps the coefficient of its vector along the first vector of the frame. -/
theorem coef_smul_map_zero [MulAction Γ' P'] {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} (H : IsSphereQuotient ι ρ ρ') (γ : Γ)
    (y : Disc P' false q n (n + 1)) : coef (smul ρ' (ι γ) y) 0 = coef y 0 := by
  rw [coef_smul, H.map_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Under the hypotheses `IsSphereQuotient ι ρ ρ'` and for an equivariant map `f`, the first stage
`turn f α β h` commutes with the action of the elements `ι γ` on the aligned points. -/
theorem turn_smul [MulAction Γ' P'] [MulAction Γ' P''] {ι : Γ →* Γ'}
    {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}
    (H : IsSphereQuotient ι ρ ρ') {f : P' → P''} (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p)
    (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (γ : Γ) {y : Disc P' false q n (n + 1)}
    (hy : IsAligned y) :
    turn f α β h ⟨smul ρ' (ι γ) y, isAligned_smul_map H γ hy⟩ =
      smul ρ' (ι γ) (turn f α β h ⟨y, hy⟩) := by
  have hR : (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      succDiag (ρ γ⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← map_inv ι, H.map_eq]
  refine Subtype.ext (Prod.ext (hf (ι γ) _) (Prod.ext ?_ ?_))
  · change turnFrame α β (y.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      turnFrame α β y.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    rw [hR, turnFrame_mul_succDiag]
  · change turnVec α β (y.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) y.1.2.2
        (coef (smul ρ' (ι γ) y) 0) √(1 - y.1.2.2 ⬝ᵥ y.1.2.2) =
      turnVec α β y.1.2.1 y.1.2.2 (coef y 0) √(1 - y.1.2.2 ⬝ᵥ y.1.2.2)
    rw [coef_smul_map_zero H γ y, hR]
    unfold turnVec
    simp only [mul_succDiag_apply_zero]

/-- The first stage `turn f α β h` commutes with raising an aligned point of the disc bundle one
level up. -/
theorem turn_raise (f : P' → P'') (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (t : I)
    {x : Disc P' false q n (n + 1)} (hx : IsAligned x) :
    turn f α β h ⟨raise t x, isAligned_raise t hx⟩ = raise t (turn f α β h ⟨x, hx⟩) := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  have hsq : √(1 - (raise t x).1.2.2 ⬝ᵥ (raise t x).1.2.2) =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
    rw [raise_dotProduct, ← Real.sqrt_mul ht]
    congr 1
    ring
  have hco : coef (raise t x) 0 = √(1 - (2 * (t : ℝ) - 1) ^ 2) * coef x 0 := by
    rw [coef_raise]
    rfl
  refine Subtype.ext (Prod.ext rfl (Prod.ext (turnFrame_snocRow _ _ _) ?_))
  change turnVec α β (snocRow x.1.2.1)
      (snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1))
      (coef (raise t x) 0) √(1 - (raise t x).1.2.2 ⬝ᵥ (raise t x).1.2.2) =
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) *
      turnVec α β x.1.2.1 x.1.2.2 (coef x 0) √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) i) (2 * (t : ℝ) - 1)
  rw [hco, hsq]
  exact turnVec_snoc _ _ _ _ _ _ _ _

/-- The first stage is natural in the map `f`: if `f ∘ τ' = τ'' ∘ f`, then `turn f α β h` takes
`Disc.map τ' y` to `Disc.map τ''` of `turn f α β h y`, for an aligned point `y`. -/
theorem turn_map (f : P' → P'') (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) {τ' : P' → P'}
    {τ'' : P'' → P''} (h' : ∀ p, f (τ' p) = τ'' (f p)) {y : Disc P' false q n (n + 1)}
    (hy : IsAligned y) :
    turn f α β h ⟨Disc.map τ' y, hy⟩ = Disc.map τ'' (turn f α β h ⟨y, hy⟩) :=
  Subtype.ext (Prod.ext (h' _) rfl)

/-- For a continuous map `f` and continuous functions `α` and `β` on a space `Y` with `α ^ 2 + β ^ 2
= 1`, the point `turn f (α y) (β y) _ x` is jointly continuous in the aligned point `x` and in `y`.
-/
theorem continuous_turn [TopologicalSpace P'] [TopologicalSpace P''] {f : P' → P''}
    (hf : Continuous f) {Y : Type*} [TopologicalSpace Y] {α β : Y → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (h : ∀ y, α y ^ 2 + β y ^ 2 = 1) :
    Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y =>
      turn f (α p.2) (β p.2) (h p.2) p.1 := by
  have hx : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hval : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y => p.1.1.1 :=
    continuous_subtype_val.comp hx
  have hB : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y => p.1.1.1.2.1 :=
    hval.snd.fst
  have hw : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y => p.1.1.1.2.2 :=
    hval.snd.snd
  have ha : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y =>
      coef p.1.1 0 :=
    (continuous_apply 0).comp (continuous_coef.comp hx)
  have hz : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y =>
      √(1 - p.1.1.1.2.2 ⬝ᵥ p.1.1.1.2.2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hw.dotProduct hw))
  have hα' : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y => α p.2 :=
    hα.comp continuous_snd
  have hβ' : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y => β p.2 :=
    hβ.comp continuous_snd
  have hd : Continuous fun p : {x : Disc P' false q n (n + 1) // IsAligned x} × Y =>
      (Fin.cons (β p.2) fun _ => 1 : Fin (n + 1) → ℝ) := by
    refine continuous_pi fun k => ?_
    induction k using Fin.cases with
    | zero => simpa using hβ'
    | succ k => simpa using continuous_const
  refine Continuous.subtype_mk ((hf.comp hval.fst).prodMk (Continuous.prodMk ?_ ?_)) _
  · exact continuous_consRow (hB.matrix_mul hd.matrix_diagonal) ((continuous_single 0).comp hα')
  · refine continuous_cons (continuous_pi fun i => ?_) ((hz.sub ha).mul hβ')
    exact ((continuous_apply i).comp hw).add ((((ha.sub hz).mul hα').sub ha).mul
      (hB.matrix_elem i 0))

end Disc

section Sink

variable {Γ' : Type} [Group Γ'] {n : ℕ} {P' P'' : Type} [MulAction Γ' P'] [MulAction Γ' P'']
  [TopologicalSpace P'] [TopologicalSpace P''] (ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ)
  {f : P' → P''} (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p) (hfc : Continuous f)

/-- The second stage of the null-homotopy on the Thom spaces: at the time `s` the class of
`(p, B, w)` goes to the class of `Disc.sink f s (p, B, w)`. -/
noncomputable def sinkHomotopy (q : ℕ) :
    C(Space ρ' P' false n q × I, Space ρ' P'' true (n + 1) q) :=
  ⟨Space.liftFamily ρ' (fun x s => Space.mk ρ' (Disc.sink f s x)) (Space.base ρ')
      (fun _ s hx => Space.mk_eq_base (Disc.sink_dotProduct_of_eq_one f s hx))
      (fun g x s => (congrArg (Space.mk ρ') (Disc.sink_smul ρ' hf s g x)).trans
        (Space.mk_smul g _)),
    Space.continuous_liftFamily ρ' _ _ ((Space.continuous_mk ρ').comp (Disc.continuous_sink hfc))⟩

/-- At the time `s` the homotopy `sinkHomotopy` takes the class of a point `x` of the disc bundle to
the class of `Disc.sink f s x`. -/
theorem sinkHomotopy_mk (q : ℕ) (x : Disc P' false q n (n + 1)) (s : I) :
    sinkHomotopy ρ' hf hfc q (Space.mk ρ' x, s) = Space.mk ρ' (Disc.sink f s x) :=
  rfl

/-- The homotopy `sinkHomotopy` keeps the base point of the Thom space at every time. -/
theorem sinkHomotopy_base (q : ℕ) (s : I) :
    sinkHomotopy ρ' hf hfc q (Space.base ρ', s) = Space.base ρ' :=
  rfl

/-- The homotopy `sinkHomotopy` commutes with the structure maps of the Thom spaces at every time.
-/
theorem sinkHomotopy_structFun (q : ℕ) (t : I) (x : Space ρ' P' false n q) (s : I) :
    sinkHomotopy ρ' hf hfc (q + 1) (Space.structFun ρ' (t, x), s) =
      Space.structFun ρ' (t, sinkHomotopy ρ' hf hfc q (x, s)) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Disc.sink_raise f s t x)
    · rfl

/-- At the time `1` the homotopy `sinkHomotopy` takes every point of the Thom space to the base
point. -/
theorem sinkHomotopy_one (q : ℕ) (x : Space ρ' P' false n q) :
    sinkHomotopy ρ' hf hfc q (x, 1) = Space.base ρ' := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact Space.mk_eq_base (Disc.sink_one_dotProduct f x)
    · rfl

/-- The homotopy `sinkHomotopy` is natural: for equivariant maps `τ'` and `τ''` with `f ∘ τ' = τ'' ∘
f` it commutes with the maps of Thom spaces over `τ'` and `τ''`. -/
theorem sinkHomotopy_map (q : ℕ) {τ' : P' → P'} (hτ' : ∀ (g : Γ') (p : P'), τ' (g • p) = g • τ' p)
    {τ'' : P'' → P''} (hτ'' : ∀ (g : Γ') (p : P''), τ'' (g • p) = g • τ'' p)
    (h : ∀ p, f (τ' p) = τ'' (f p)) (x : Space ρ' P' false n q) (s : I) :
    sinkHomotopy ρ' hf hfc q (Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hτ' x, s) =
      Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hτ'' (sinkHomotopy ρ' hf hfc q (x, s)) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Disc.sink_map f h s x)
    · rfl

/-- The map of spectra at the start of the second stage of the null-homotopy: it takes the class
of `(p, B, w)` to the class of `(f p, B, (w - B Bᵀ w, √(1 - |w|²) - |Bᵀ w|))`. -/
noncomputable def sinkMap : spectrum ρ' P' false n ⟶ spectrum ρ' P'' true (n + 1) where
  app q := (sinkHomotopy ρ' hf hfc q).comp ⟨fun x => (x, 0), by fun_prop⟩
  app_base _ := rfl
  app_structMap q t x := sinkHomotopy_structFun ρ' hf hfc q t x 0

/-- The second stage of the null-homotopy: a homotopy from `sinkMap` to the zero map. -/
noncomputable def sinkMapHomotopy :
    SequentialSpectrum.Homotopy (sinkMap ρ' hf hfc) (0 : spectrum ρ' P' false n ⟶ _) :=
  SequentialSpectrum.Homotopy.ofLevelwise (fun q => sinkHomotopy ρ' hf hfc q)
    (fun q s => sinkHomotopy_base ρ' hf hfc q s)
    (fun q t x s => sinkHomotopy_structFun ρ' hf hfc q t x s) (fun _ _ => rfl)
    (fun q x => sinkHomotopy_one ρ' hf hfc q x)

end Sink

section AlignedLift

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {q n : ℕ} {P' : Type} [MulAction Γ' P']
  {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {Z : Type*}

/-- The value of a function on the aligned points of the disc bundle at an aligned point of the
orbit of `x`. -/
noncomputable def alignedLift (H : IsSphereQuotient ι ρ ρ')
    (Φ : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} → Z)
    (x : Disc P' false q n (n + 1)) : Z :=
  Φ ⟨Disc.smul ρ' (H.exists_isAligned x).choose x, (H.exists_isAligned x).choose_spec⟩

variable (H : IsSphereQuotient ι ρ ρ')
  {Φ : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} → Z} {z₀ : Z}
  (hι : ∀ (γ : Γ) (y : Disc P' false q n (n + 1)) (hy : Disc.IsAligned y),
    Φ ⟨Disc.smul ρ' (ι γ) y, Disc.isAligned_smul_map H γ hy⟩ = Φ ⟨y, hy⟩)
  (h0 : ∀ (y : Disc P' false q n (n + 1)) (hy : Disc.IsAligned y), Disc.coef y 0 = 0 →
    Φ ⟨y, hy⟩ = z₀)

include hι h0 in
/-- A function `Φ` on the aligned points that is invariant under the elements `ι γ` and takes the
value `z₀` where the coefficient along the first vector of the frame vanishes has the same value at
an aligned point `y` and at every aligned point `k • y` of its orbit. -/
theorem apply_smul_eq_of_isAligned (k : Γ') {y : Disc P' false q n (n + 1)}
    (hy : Disc.IsAligned y) (hky : Disc.IsAligned (Disc.smul ρ' k y)) :
    Φ ⟨Disc.smul ρ' k y, hky⟩ = Φ ⟨y, hy⟩ := by
  rcases hy.1.lt_or_eq with hpos | hzero
  · have hk : (ρ' k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
      have h1 := hky
      unfold Disc.IsAligned at h1
      rw [Disc.coef_smul] at h1
      exact apply_zero_zero_eq_one (ρ' k).2 hpos hy.2 h1.1 h1.2
    obtain ⟨γ, rfl⟩ := H.mem_range k hk
    exact hι γ y hy
  · have hc : Disc.coef y = 0 := by
      funext i
      induction i using Fin.cases with
      | zero => exact hzero.symm
      | succ j => exact hy.2 j
    have hc' : Disc.coef (Disc.smul ρ' k y) 0 = 0 := by
      rw [Disc.coef_smul, hc, Matrix.mulVec_zero]
      rfl
    exact (h0 _ hky hc').trans (h0 y hy hzero.symm).symm

include hι h0 in
/-- For a function `Φ` on the aligned points that is invariant under the elements `ι γ` and takes
the value `z₀` where the coefficient along the first vector of the frame vanishes, `alignedLift H Φ
x` is the value of `Φ` at any aligned point `g • x` of the orbit of `x`. -/
theorem alignedLift_eq {x : Disc P' false q n (n + 1)} {g : Γ'}
    (hg : Disc.IsAligned (Disc.smul ρ' g x)) :
    alignedLift H Φ x = Φ ⟨Disc.smul ρ' g x, hg⟩ := by
  have key : ∀ (k : Γ') (hk : Disc.IsAligned (Disc.smul ρ' k x)),
      Φ ⟨Disc.smul ρ' k x, hk⟩ = Φ ⟨Disc.smul ρ' g x, hg⟩ := by
    intro k hk
    have e : Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x) = Disc.smul ρ' k x := by
      rw [← Disc.smul_mul, inv_mul_cancel_right]
    have hk' : Disc.IsAligned (Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x)) := by
      rw [e]
      exact hk
    rw [← apply_smul_eq_of_isAligned H hι h0 (k * g⁻¹) hg hk']
    exact congrArg Φ (Subtype.ext e.symm)
  exact key _ _

include hι h0 in
/-- For a function `Φ` on the aligned points that is invariant under the elements `ι γ` and takes
the value `z₀` where the coefficient along the first vector of the frame vanishes, `alignedLift H Φ`
agrees with `Φ` at every aligned point. -/
theorem alignedLift_of_isAligned {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x) :
    alignedLift H Φ x = Φ ⟨x, hx⟩ := by
  have e : Disc.smul ρ' 1 x = x := Disc.smul_one ρ' x
  have hx' : Disc.IsAligned (Disc.smul ρ' 1 x) := by
    rw [e]
    exact hx
  rw [alignedLift_eq H hι h0 hx']
  exact congrArg Φ (Subtype.ext e)

include hι h0 in
/-- For a function `Φ` on the aligned points that is invariant under the elements `ι γ` and takes
the value `z₀` where the coefficient along the first vector of the frame vanishes, `alignedLift H Φ`
is invariant under the whole group `Γ'`. -/
theorem alignedLift_smul (g : Γ') (x : Disc P' false q n (n + 1)) :
    alignedLift H Φ (Disc.smul ρ' g x) = alignedLift H Φ x := by
  obtain ⟨k, hk⟩ := H.exists_isAligned x
  have e : Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x) = Disc.smul ρ' k x := by
    rw [← Disc.smul_mul, inv_mul_cancel_right]
  have hk' : Disc.IsAligned (Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x)) := by
    rw [e]
    exact hk
  rw [alignedLift_eq H hι h0 hk', alignedLift_eq H hι h0 hk]
  exact congrArg Φ (Subtype.ext e)

include H in
/-- A function on the product of the disc bundle with a space `T` that is given, on the aligned
points of each orbit, by a continuous function is continuous, when the group is compact. -/
theorem continuous_of_isAligned [TopologicalSpace P'] [TopologicalSpace Γ'] [CompactSpace Γ']
    [ContinuousSMul Γ' P'] {T W : Type*} [TopologicalSpace T] [TopologicalSpace W]
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    {Ψ : Disc P' false q n (n + 1) × T → W}
    {Φ' : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} × T → W} (hΦ : Continuous Φ')
    (h : ∀ (x : Disc P' false q n (n + 1)) (t : T) (g : Γ')
      (hg : Disc.IsAligned (Disc.smul ρ' g x)), Ψ (x, t) = Φ' (⟨Disc.smul ρ' g x, hg⟩, t)) :
    Continuous Ψ := by
  have hs : Continuous fun e : Γ' × (Disc P' false q n (n + 1) × T) => Disc.smul ρ' e.1 e.2.1 :=
    (Disc.continuous_smul ρ' hρ').comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hE : IsClosed {e : Γ' × (Disc P' false q n (n + 1) × T) |
      Disc.IsAligned (Disc.smul ρ' e.1 e.2.1)} :=
    Disc.isClosed_isAligned.preimage hs
  have hπ : Topology.IsQuotientMap
      fun e : {e : Γ' × (Disc P' false q n (n + 1) × T) |
        Disc.IsAligned (Disc.smul ρ' e.1 e.2.1)} => e.1.2 := by
    refine IsClosedMap.isQuotientMap ?_ (continuous_snd.comp continuous_subtype_val) ?_
    · exact isClosedMap_snd_of_compactSpace.comp hE.isClosedEmbedding_subtypeVal.isClosedMap
    · rintro ⟨x, t⟩
      obtain ⟨g, hg⟩ := H.exists_isAligned x
      exact ⟨⟨(g, x, t), hg⟩, rfl⟩
  rw [hπ.continuous_iff]
  have h' : (Ψ ∘ fun e : {e : Γ' × (Disc P' false q n (n + 1) × T) |
      Disc.IsAligned (Disc.smul ρ' e.1 e.2.1)} => e.1.2) =
      fun e => Φ' (⟨Disc.smul ρ' e.1.1 e.1.2.1, e.2⟩, e.1.2.2) :=
    funext fun e => h _ _ _ e.2
  rw [h']
  exact hΦ.comp ((Continuous.subtype_mk (hs.comp continuous_subtype_val) _).prodMk
    ((continuous_snd.comp continuous_snd).comp continuous_subtype_val))

end AlignedLift

section TurnHomotopy

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ} {P P' P'' : Type} [MulAction Γ P]
  [MulAction Γ' P'] [MulAction Γ' P''] {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} (H : IsSphereQuotient ι ρ ρ') {f : P' → P''}
  (hf : ∀ (g : Γ') (p : P'), f (g • p) = g • f p)

include hf in
/-- For an equivariant map `f`, the class in the Thom space of `Disc.turn f α β h y` does not change
when an element `ι γ` acts on the aligned point `y`. -/
theorem mk_turn_smul {q : ℕ} (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (γ : Γ)
    (y : Disc P' false q n (n + 1)) (hy : Disc.IsAligned y) :
    Space.mk ρ' (Disc.turn f α β h ⟨Disc.smul ρ' (ι γ) y, Disc.isAligned_smul_map H γ hy⟩) =
      Space.mk ρ' (Disc.turn f α β h ⟨y, hy⟩) := by
  rw [Disc.turn_smul H hf]
  exact Space.mk_smul _ _

omit [MulAction Γ' P'] in
/-- The class in the Thom space of `Disc.turn f α β h y` is the base point when the coefficient of
the aligned point `y` along the first vector of its frame vanishes. -/
theorem mk_turn_eq_base {q : ℕ} (f : P' → P'') (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (y : Disc P' false q n (n + 1)) (hy : Disc.IsAligned y) (h0 : Disc.coef y 0 = 0) :
    Space.mk ρ' (Disc.turn f α β h ⟨y, hy⟩) = Space.base ρ' :=
  Space.mk_eq_base (by rw [Disc.turn_dotProduct, h0]; ring)

/-- The first stage of the null-homotopy on the disc bundle: at the time `r` the point `x` goes
to the class of `Disc.turn f (cos (r π / 2)) (sin (r π / 2))` of an aligned point of its
orbit. -/
noncomputable def turnDisc {q : ℕ} (f : P' → P'') (x : Disc P' false q n (n + 1)) (r : I) :
    Space ρ' P'' true (n + 1) q :=
  alignedLift H (fun y => Space.mk ρ' (Disc.turn f (Real.cos (r * (Real.pi / 2)))
    (Real.sin (r * (Real.pi / 2))) (Real.cos_sq_add_sin_sq _) y)) x

include hf in
/-- For an equivariant map `f`, the point `turnDisc H f x r` is the class of `Disc.turn f (cos (r π
/ 2)) (sin (r π / 2))` at any aligned point `g • x` of the orbit of `x`. -/
theorem turnDisc_eq {q : ℕ} {x : Disc P' false q n (n + 1)} {g : Γ'}
    (hg : Disc.IsAligned (Disc.smul ρ' g x)) (r : I) :
    turnDisc H f x r = Space.mk ρ' (Disc.turn f (Real.cos (r * (Real.pi / 2)))
      (Real.sin (r * (Real.pi / 2))) (Real.cos_sq_add_sin_sq _) ⟨Disc.smul ρ' g x, hg⟩) :=
  alignedLift_eq H (fun γ y hy => mk_turn_smul H hf _ _ _ γ y hy)
    (fun y hy h => mk_turn_eq_base f _ _ _ y hy h) hg

include hf in
/-- For an equivariant map `f` and an aligned point `x`, the point `turnDisc H f x r` is the class
of `Disc.turn f (cos (r π / 2)) (sin (r π / 2))` at `x`. -/
theorem turnDisc_of_isAligned {q : ℕ} {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x)
    (r : I) :
    turnDisc H f x r = Space.mk ρ' (Disc.turn f (Real.cos (r * (Real.pi / 2)))
      (Real.sin (r * (Real.pi / 2))) (Real.cos_sq_add_sin_sq _) ⟨x, hx⟩) :=
  alignedLift_of_isAligned H (fun γ y hy => mk_turn_smul H hf _ _ _ γ y hy)
    (fun y hy h => mk_turn_eq_base f _ _ _ y hy h) hx

include hf in
/-- For an equivariant map `f`, the point `turnDisc H f x r` does not change when the group `Γ'`
acts on `x`. -/
theorem turnDisc_smul {q : ℕ} (g : Γ') (x : Disc P' false q n (n + 1)) (r : I) :
    turnDisc H f (Disc.smul ρ' g x) r = turnDisc H f x r :=
  alignedLift_smul H (fun γ y hy => mk_turn_smul H hf _ _ _ γ y hy)
    (fun y hy h => mk_turn_eq_base f _ _ _ y hy h) g x

include hf in
/-- For an equivariant map `f`, the point `turnDisc H f x r` is the base point when the vector of
`x` has length one. -/
theorem turnDisc_of_eq_one {q : ℕ} {x : Disc P' false q n (n + 1)}
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1) (r : I) : turnDisc H f x r = Space.base ρ' := by
  obtain ⟨k, hk⟩ := H.exists_isAligned x
  rw [turnDisc_eq H hf hk]
  refine Space.mk_eq_base ?_
  rw [Disc.turn_dotProduct]
  have h : (Disc.smul ρ' k x).1.2.2 ⬝ᵥ (Disc.smul ρ' k x).1.2.2 = 1 := hx
  simp [h]

include H in
/-- Every point of the Thom space is the base point or the class of an aligned point. -/
theorem Space.exists_isAligned {q : ℕ} (z : Space ρ' P' false n q) :
    z = Space.base ρ' ∨ ∃ x : Disc P' false q n (n + 1), Disc.IsAligned x ∧ z = Space.mk ρ' x := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · obtain ⟨g, hg⟩ := H.exists_isAligned x
      exact Or.inr ⟨Disc.smul ρ' g x, hg, (Space.mk_smul g x).symm⟩
    · exact Or.inl rfl

variable [TopologicalSpace P'] [TopologicalSpace P''] [TopologicalSpace Γ'] [CompactSpace Γ']
  [ContinuousSMul Γ' P']
  (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (hfc : Continuous f)

include hf hρ' hfc in
/-- For a compact group `Γ'` acting continuously, a continuous representation `ρ'` and a continuous
equivariant map `f`, the point `turnDisc H f x r` is jointly continuous in the point `x` of the disc
bundle and the time `r`. -/
theorem continuous_turnDisc {q : ℕ} :
    Continuous fun p : Disc P' false q n (n + 1) × I => turnDisc H f p.1 p.2 := by
  have hr : Continuous fun r : I => (r : ℝ) * (Real.pi / 2) :=
    continuous_subtype_val.mul continuous_const
  exact continuous_of_isAligned H hρ'
    (Φ' := fun p => Space.mk ρ' (Disc.turn f (Real.cos (p.2 * (Real.pi / 2)))
      (Real.sin (p.2 * (Real.pi / 2))) (Real.cos_sq_add_sin_sq _) p.1))
    ((Space.continuous_mk ρ').comp (Disc.continuous_turn hfc (Real.continuous_cos.comp hr)
      (Real.continuous_sin.comp hr) fun r => Real.cos_sq_add_sin_sq _))
    fun x t g hg => turnDisc_eq H hf hg t

/-- The first stage of the null-homotopy on the Thom spaces. -/
noncomputable def turnHomotopy (q : ℕ) :
    C(Space ρ' P' false n q × I, Space ρ' P'' true (n + 1) q) :=
  ⟨Space.liftFamily ρ' (turnDisc H f) (Space.base ρ')
      (fun _ r hx => turnDisc_of_eq_one H hf hx r) (fun g x r => turnDisc_smul H hf g x r),
    Space.continuous_liftFamily ρ' _ _ (continuous_turnDisc H hf hρ' hfc)⟩

/-- At the time `r` the homotopy `turnHomotopy` takes the class of an aligned point `x` to the class
of `Disc.turn f (cos (r π / 2)) (sin (r π / 2))` at `x`. -/
theorem turnHomotopy_mk (q : ℕ) {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x)
    (r : I) :
    turnHomotopy H hf hρ' hfc q (Space.mk ρ' x, r) =
      Space.mk ρ' (Disc.turn f (Real.cos (r * (Real.pi / 2))) (Real.sin (r * (Real.pi / 2)))
        (Real.cos_sq_add_sin_sq _) ⟨x, hx⟩) :=
  turnDisc_of_isAligned H hf hx r

/-- The homotopy `turnHomotopy` commutes with the structure maps of the Thom spaces at every time.
-/
theorem turnHomotopy_structFun (q : ℕ) (t : I) (z : Space ρ' P' false n q) (r : I) :
    turnHomotopy H hf hρ' hfc (q + 1) (Space.structFun ρ' (t, z), r) =
      Space.structFun ρ' (t, turnHomotopy H hf hρ' hfc q (z, r)) := by
  rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
  · rfl
  · rw [Space.structFun_mk, turnHomotopy_mk H hf hρ' hfc (q + 1) (Disc.isAligned_raise t hx),
      turnHomotopy_mk H hf hρ' hfc q hx, Space.structFun_mk, Disc.turn_raise]

/-- The first stage starts at the collapse of the universal family of spheres followed by the
stabilisation map. -/
theorem turnHomotopy_zero {f₀ : P' → P} (hf₀ : ∀ γ p, f₀ (ι γ • p) = γ • f₀ p) {f₁ : P → P''}
    (hf₁ : ∀ γ p, f₁ (γ • p) = ι γ • f₁ p) (hff : ∀ p, f p = f₁ (f₀ p)) (q : ℕ)
    (z : Space ρ' P' false n q) :
    turnHomotopy H hf hρ' hfc q (z, 0) =
      Space.stab (ρ := ρ) (ρ' := ρ') (φ := ι) H.map_eq hf₁ (sphereFun H hf₀ z) := by
  rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
  · rfl
  · rw [turnHomotopy_mk H hf hρ' hfc q hx, sphereFun_mk H hf₀ hx]
    refine congrArg (Space.mk ρ') ?_
    rw [Disc.turn_congr f _ (show Real.cos (((0 : I) : ℝ) * (Real.pi / 2)) = 1 by simp)
      (show Real.sin (((0 : I) : ℝ) * (Real.pi / 2)) = 0 by simp)]
    exact Disc.turn_one_zero hff _ _

/-- The first stage ends at the start of the second. -/
theorem turnHomotopy_one (q : ℕ) (z : Space ρ' P' false n q) :
    turnHomotopy H hf hρ' hfc q (z, 1) = sinkHomotopy ρ' hf hfc q (z, 0) := by
  rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
  · rfl
  · rw [turnHomotopy_mk H hf hρ' hfc q hx, sinkHomotopy_mk]
    refine congrArg (Space.mk ρ') ?_
    rw [Disc.turn_congr f _ (show Real.cos (((1 : I) : ℝ) * (Real.pi / 2)) = 0 by simp)
      (show Real.sin (((1 : I) : ℝ) * (Real.pi / 2)) = 1 by simp)]
    exact Disc.turn_zero_one f _ _

/-- The homotopy `turnHomotopy` is natural: for equivariant maps `τ'` and `τ''` with `f ∘ τ' = τ'' ∘
f` it commutes with the maps of Thom spaces over `τ'` and `τ''`. -/
theorem turnHomotopy_map (q : ℕ) {τ' : P' → P'}
    (hτ' : ∀ (g : Γ') (p : P'), τ' (g • p) = g • τ' p) {τ'' : P'' → P''}
    (hτ'' : ∀ (g : Γ') (p : P''), τ'' (g • p) = g • τ'' p) (h : ∀ p, f (τ' p) = τ'' (f p))
    (z : Space ρ' P' false n q) (r : I) :
    turnHomotopy H hf hρ' hfc q (Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hτ' z, r) =
      Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hτ''
        (turnHomotopy H hf hρ' hfc q (z, r)) := by
  rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
  · rfl
  · have hx' : Disc.IsAligned (Disc.map τ' x) := hx
    change turnHomotopy H hf hρ' hfc q (Space.mk ρ' (Disc.map τ' x), r) = _
    rw [turnHomotopy_mk H hf hρ' hfc q hx', turnHomotopy_mk H hf hρ' hfc q hx]
    exact congrArg (Space.mk ρ') (Disc.turn_map f _ _ _ h hx)

/-- The first stage of the null-homotopy: a homotopy from the collapse of the universal family of
spheres followed by the stabilisation map to the map `sinkMap`. -/
noncomputable def turnMapHomotopy [TopologicalSpace P] {f₀ : P' → P}
    (hf₀ : ∀ γ p, f₀ (ι γ • p) = γ • f₀ p) (hf₀c : Continuous f₀) {f₁ : P → P''}
    (hf₁ : ∀ γ p, f₁ (γ • p) = ι γ • f₁ p) (hf₁c : Continuous f₁) (hff : ∀ p, f p = f₁ (f₀ p)) :
    SequentialSpectrum.Homotopy
      (sphereSpectrumMap H hf₀ hρ' hf₀c ≫
        spectrumStab (ρ := ρ) (ρ' := ρ') (φ := ι) H.map_eq hf₁ hf₁c true)
      (sinkMap ρ' hf hfc) :=
  SequentialSpectrum.Homotopy.ofLevelwise (fun q => turnHomotopy H hf hρ' hfc q)
    (fun _ _ => rfl) (fun q t x r => turnHomotopy_structFun H hf hρ' hfc q t x r)
    (fun q x => turnHomotopy_zero H hf hρ' hfc hf₀ hf₁ hff q x)
    (fun q x => turnHomotopy_one H hf hρ' hfc q x)

end TurnHomotopy

end StiefelThom

namespace GSpectrum

open StiefelThom

/-- The universal family of spheres bounds: the equivariant Pontryagin–Thom collapse
`Σⁿ (BH_{n+1}^β)₊ → Σⁿ MTH_n^β` of the universal family of `H_n`-spheres, followed by the
equivariant stabilisation map `Σⁿ MTH_n^β → Σⁿ⁺¹ MTH_{n+1}^β`, is zero in the homotopy category
of Borel `ℤ/2`-spectra. -/
theorem sphereFamily_comp_madsenTillmannStabilization {Γ Γ' Γ'' : Type} [Group Γ]
    [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ']
    [Group Γ''] [TopologicalSpace Γ''] {n : ℕ} (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ)
    (ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ) (ι : Γ →ₜ* Γ') (φ' : Γ' →ₜ* Γ'')
    (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
    (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1) (hsgn : Function.Surjective fun g => (ρ' g).1) :
    (toBorelHomotopyCategory ℤˣ).map (sphereFamily ρ ρ' ι H hε hsgn ≫
      madsenTillmannSuspensionIn.stabilization (ρ₁ := ρ) (φ₁ := ι) (ρ₂ := ρ') (φ₂ := φ')
        ι.toMonoidHom φ' (fun _ => rfl) hε H.map_eq) = (toBorelHomotopyCategory ℤˣ).map 0 := by
  have : ContinuousSMul Γ' (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) :=
    ReflectionJoin.continuousSMul (continuous_fst.comp ρ'.continuous_toFun) continuous_id
  have hρ' : Continuous fun g => (rotation ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp ρ'.continuous_toFun)
  have hf : ∀ (g : Γ') (p : ReflectionJoin (sign ρ') (MonoidHom.id Γ')),
      ReflectionJoin.map (sign ρ') (MonoidHom.id Γ') (sign ρ') φ'.toMonoidHom φ'.toMonoidHom
        (g • p) = g • ReflectionJoin.map (sign ρ') (MonoidHom.id Γ') (sign ρ') φ'.toMonoidHom
          φ'.toMonoidHom p :=
    fun g p => ReflectionJoin.map_smul (ι := MonoidHom.id Γ') (fun _ => rfl) (fun _ => rfl) g p
  have hfc : Continuous (ReflectionJoin.map (sign ρ') (MonoidHom.id Γ') (sign ρ')
      φ'.toMonoidHom φ'.toMonoidHom) :=
    ReflectionJoin.continuous_map φ'.continuous_toFun
  let g : reflectionSpectrum (sign ρ') (rotation ρ') (MonoidHom.id Γ') false n ⟶
      madsenTillmannSuspensionIn ρ' φ' :=
    { hom := sinkMap (rotation ρ') hf hfc
      hom_act := fun q a x => sinkHomotopy_map (rotation ρ') hf hfc q
        (fun γ p => ReflectionJoin.translate_smul (sign ρ') (MonoidHom.id Γ') a γ p)
        (fun γ p => ReflectionJoin.translate_smul (sign ρ') φ'.toMonoidHom a γ p)
        (fun _ => rfl) x 0 }
  have h1 : (toBorelHomotopyCategory ℤˣ).map (sphereFamily ρ ρ' ι H hε hsgn ≫
      madsenTillmannSuspensionIn.stabilization (ρ₁ := ρ) (φ₁ := ι) (ρ₂ := ρ') (φ₂ := φ')
        ι.toMonoidHom φ' (fun _ => rfl) hε H.map_eq) = (toBorelHomotopyCategory ℤˣ).map g :=
    eq_in_ho_of_homotopy
      (turnMapHomotopy H hf hρ' hfc (f₀ := ReflectionJoin.restrict (sign ρ') (sign ρ) ι.toMonoidHom)
        (ReflectionJoin.restrict_smul hε) continuous_id
        (f₁ := ReflectionJoin.map (sign ρ) ι.toMonoidHom (sign ρ') φ'.toMonoidHom φ'.toMonoidHom)
        (ReflectionJoin.map_smul (fun _ => rfl) hε)
        (ReflectionJoin.continuous_map φ'.continuous_toFun) fun _ => rfl)
      fun q a x => ContinuousMap.ext fun r => turnHomotopy_map H hf hρ' hfc q
        (fun γ p => ReflectionJoin.translate_smul (sign ρ') (MonoidHom.id Γ') a γ p)
        (fun γ p => ReflectionJoin.translate_smul (sign ρ') φ'.toMonoidHom a γ p)
        (fun _ => rfl) x r
  have h2 : (toBorelHomotopyCategory ℤˣ).map g = (toBorelHomotopyCategory ℤˣ).map 0 :=
    eq_in_ho_of_homotopy (sinkMapHomotopy (rotation ρ') hf hfc)
      fun q a x => ContinuousMap.ext fun r => sinkHomotopy_map (rotation ρ') hf hfc q
        (fun γ p => ReflectionJoin.translate_smul (sign ρ') (MonoidHom.id Γ') a γ p)
        (fun γ p => ReflectionJoin.translate_smul (sign ρ') φ'.toMonoidHom a γ p)
        (fun _ => rfl) x r
  exact h1.trans h2

end GSpectrum

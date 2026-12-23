import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.WeightModule
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The braiding of weight modules

The R-matrix is `Σ c_k E^k ⊗ F^k` after `A ^ (wt ⊗ wt)` at a positive crossing, the upper strand
raised and the lower one lowered; at a negative one it is the same for the transposed modules and
`A⁻¹`. It is natural, satisfies both hexagons, and on tensor powers of the fundamental module it
is the weight of the grid of crossings.
-/

open Matrix
open scoped Kronecker

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] (A : Kˣ)

/-- The coefficient `(A - A⁻³) ^ 2k / ((1 - A⁻⁴) ⋯ (1 - A^(-4k)))` of `E ^ k ⊗ F ^ k`, equal to
`A ^ (k (k - 1)) (A² - A⁻²) ^ k / [k]!`. -/
def braidingCoeff (k : ℕ) : K :=
  ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ (2 * k) /
    ∏ i ∈ Finset.range k, (1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (i + 1))

variable {A}

theorem inv_pow_ne_one (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    ((A⁻¹ : Kˣ) : K) ^ n ≠ 1 := fun h => hA n hn <| by
  rwa [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one] at h

theorem inv_pow_four_pow_ne_one (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (i : ℕ) :
    (((A⁻¹ : Kˣ) : K) ^ 4) ^ (i + 1) ≠ 1 := by
  rw [← pow_mul]
  exact inv_pow_ne_one hA (by omega)

variable (A)

@[simp] theorem braidingCoeff_zero : braidingCoeff A 0 = 1 := by simp [braidingCoeff]

variable {A}

theorem braidingCoeff_succ (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (k : ℕ) :
    (1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (k + 1)) * braidingCoeff A (k + 1) =
      ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2 * braidingCoeff A k := by
  have h1 : ∀ i, 1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (i + 1) ≠ 0 := fun i =>
    sub_ne_zero.2 (inv_pow_four_pow_ne_one hA i).symm
  have h2 : ∏ i ∈ Finset.range k, (1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => h1 i
  have := h1 k
  rw [braidingCoeff, braidingCoeff, Finset.prod_range_succ]
  generalize 1 - (((A⁻¹ : Kˣ) : K) ^ 4) ^ (k + 1) = r at this ⊢
  rw [mul_add 2, pow_add, mul_one]
  field_simp

/-- `Σ c_a c_b X ^ a Y ^ b = c_n (X + Y) ^ n` for `Y X = A⁻⁴ X Y`, the q-binomial theorem. -/
theorem sum_antidiagonal_braidingCoeff {M : Type*} [Ring M] [Algebra K M]
    (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {X Y : M}
    (hXY : Y * X = ((A⁻¹ : Kˣ) : K) ^ 4 • (X * Y)) : ∀ n,
    ∑ p ∈ Finset.antidiagonal n, (braidingCoeff A p.1 * braidingCoeff A p.2) • (X ^ p.1 * Y ^ p.2) =
      braidingCoeff A n • (X + Y) ^ n
  | 0 => by simp
  | n + 1 => by
    set x := ((A⁻¹ : Kˣ) : K) ^ 4
    set c := ((A : K) - ((A⁻¹ : Kˣ) : K) ^ 3) ^ 2
    have hYX : ∀ a, Y * X ^ a = x ^ a • (X ^ a * Y) := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hXY, mul_smul_comm, smul_smul,
          pow_succ x, ← mul_assoc]
    refine smul_right_injective M (sub_ne_zero.2 (inv_pow_four_pow_ne_one hA n).symm) ?_
    show (1 - x ^ (n + 1)) • _ = (1 - x ^ (n + 1)) • _
    rw [smul_smul, braidingCoeff_succ hA, mul_smul,
      pow_succ' (X + Y) n, ← mul_smul_comm,
      ← sum_antidiagonal_braidingCoeff hA hXY n, Finset.smul_sum, Finset.mul_sum, Finset.smul_sum]
    have key : ∀ p ∈ Finset.antidiagonal (n + 1),
        (1 - x ^ (n + 1)) • ((braidingCoeff A p.1 * braidingCoeff A p.2) • (X ^ p.1 * Y ^ p.2)) =
        ((1 - x ^ p.1) * braidingCoeff A p.1 * braidingCoeff A p.2) • (X ^ p.1 * Y ^ p.2) +
        (x ^ p.1 * braidingCoeff A p.1 * ((1 - x ^ p.2) * braidingCoeff A p.2)) •
          (X ^ p.1 * Y ^ p.2) := by
      intro p hp
      rw [smul_smul, ← add_smul, ← Finset.mem_antidiagonal.1 hp, pow_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ']
    simp only [pow_zero, sub_self, zero_mul, mul_zero, zero_smul, zero_add,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [braidingCoeff_succ hA, braidingCoeff_succ hA, add_mul, mul_smul_comm, mul_smul_comm,
      ← mul_assoc Y, hYX, smul_mul_assoc, mul_assoc (X ^ p.1) Y, ← pow_succ' Y p.2, ← mul_assoc X,
      ← pow_succ' X p.1, smul_smul, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring

namespace WeightModule

variable {ι κ μ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

variable (A) in
/-- The R-matrix: upper strand `u → u'`, lower strand `l → l'`. The power of the raising operator
is read off from the weights. -/
def rMatrix (M : WeightModule K ι) (N : WeightModule K κ) (u : ι) (l : κ) (u' : ι) (l' : κ) : K :=
  braidingCoeff A ((M.wt u' - M.wt u) / 2).toNat * (M.raise ^ ((M.wt u' - M.wt u) / 2).toNat) u' u *
    (N.lower ^ ((M.wt u' - M.wt u) / 2).toNat) l' l * ((A ^ (M.wt u * N.wt l) : Kˣ) : K)

variable (A) in
/-- The weight of a crossing of two strands coloured by modules. -/
def braiding (pos : Bool) (M : WeightModule K ι) (N : WeightModule K κ)
    (u : ι) (l : κ) (u' : ι) (l' : κ) : K :=
  if pos then rMatrix A M N u l u' l' else rMatrix A⁻¹ M.dual N.dual u' l' u l

theorem toNat_wt_sub {M : WeightModule K ι} {k : ℕ} {i j : ι} (h : (M.raise ^ k) i j ≠ 0) :
    ((M.wt i - M.wt j) / 2).toNat = k := by
  have := M.wt_raise_pow k i j h
  omega

/-- Any power of the raising operator may be put into the R-matrix. -/
theorem rMatrix_eq_of_ne_zero (A : Kˣ) {M : WeightModule K ι} {u u' : ι} {k : ℕ}
    (h : (M.raise ^ k) u' u ≠ 0) (N : WeightModule K κ) (l l' : κ) :
    rMatrix A M N u l u' l' = braidingCoeff A k * (M.raise ^ k) u' u * (N.lower ^ k) l' l *
      ((A ^ (M.wt u * N.wt l) : Kˣ) : K) := by
  rw [rMatrix, toNat_wt_sub h]

theorem weightPow_pow (A : Kˣ) (M : WeightModule K ι) (k : ℤ) (b : ℕ) :
    M.weightPow A k ^ b = M.weightPow A (k * b) := by
  rw [weightPow, weightPow, diagonal_pow]
  congr 1
  funext i
  rw [Pi.pow_apply, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_right_comm]

theorem kronecker_pow (P : Matrix ι ι K) (Q : Matrix κ κ K) :
    ∀ n : ℕ, (P ⊗ₖ Q) ^ n = (P ^ n) ⊗ₖ (Q ^ n)
  | 0 => by simp
  | n + 1 => by rw [pow_succ, kronecker_pow P Q n, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

theorem weightPow_mul_raise (A : Kˣ) (M : WeightModule K ι) (k : ℤ) :
    M.weightPow A k * M.raise = ((A ^ (2 * k) : Kˣ) : K) • (M.raise * M.weightPow A k) := by
  ext i j
  rw [weightPow, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : M.raise i j = 0
  · simp [h]
  rw [M.wt_raise i j h, mul_add, zpow_add, Units.val_mul, mul_comm k 2]
  ring

theorem weightPow_mul_lower (A : Kˣ) (M : WeightModule K ι) (k : ℤ) :
    M.weightPow A k * M.lower = ((A ^ (-2 * k) : Kˣ) : K) • (M.lower * M.weightPow A k) := by
  ext i j
  rw [weightPow, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : M.lower i j = 0
  · simp [h]
  rw [M.wt_lower i j h, mul_sub, zpow_sub, Units.val_mul, show -2 * k = -(k * 2) by ring, zpow_neg]
  ring

/-- The divided powers of the raising operator of a tensor product. -/
theorem braidingCoeff_smul_raise_tensor (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (M : WeightModule K ι) (N : WeightModule K κ) (n : ℕ) :
    braidingCoeff A n • (M.tensor A N).raise ^ n = ∑ p ∈ Finset.antidiagonal n,
      (braidingCoeff A p.1 * braidingCoeff A p.2) •
        ((M.raise ^ p.1 * M.weightPow A (-2 * p.2)) ⊗ₖ (N.raise ^ p.2)) := by
  have h : (M.weightPow A (-2) ⊗ₖ N.raise) * (M.raise ⊗ₖ (1 : Matrix κ κ K)) =
      ((A⁻¹ : Kˣ) : K) ^ 4 • ((M.raise ⊗ₖ (1 : Matrix κ κ K)) * (M.weightPow A (-2) ⊗ₖ N.raise)) :=
          by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, weightPow_mul_raise, mul_one, one_mul,
      smul_kronecker, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]
    norm_num
  rw [show (M.tensor A N).raise = M.raise ⊗ₖ 1 + M.weightPow A (-2) ⊗ₖ N.raise from rfl,
    ← sum_antidiagonal_braidingCoeff hA h n]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [kronecker_pow, kronecker_pow, one_pow, weightPow_pow, ← mul_kronecker_mul, one_mul]

/-- The divided powers of the lowering operator of a tensor product. -/
theorem braidingCoeff_smul_lower_tensor (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (M : WeightModule K ι) (N : WeightModule K κ) (n : ℕ) :
    braidingCoeff A n • (M.tensor A N).lower ^ n = ∑ p ∈ Finset.antidiagonal n,
      (braidingCoeff A p.1 * braidingCoeff A p.2) •
        ((M.lower ^ p.2) ⊗ₖ (N.lower ^ p.1 * N.weightPow A (2 * p.2))) := by
  have h : (M.lower ⊗ₖ N.weightPow A 2) * ((1 : Matrix ι ι K) ⊗ₖ N.lower) =
      ((A⁻¹ : Kˣ) : K) ^ 4 • (((1 : Matrix ι ι K) ⊗ₖ N.lower) * (M.lower ⊗ₖ N.weightPow A 2)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, weightPow_mul_lower, mul_one, one_mul,
      kronecker_smul, ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast, ← zpow_neg]
    norm_num
  rw [show (M.tensor A N).lower = M.lower ⊗ₖ N.weightPow A 2 + 1 ⊗ₖ N.lower from rfl, add_comm,
    ← sum_antidiagonal_braidingCoeff hA h n]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [kronecker_pow, kronecker_pow, one_pow, weightPow_pow, ← mul_kronecker_mul, one_mul]

/-- The first hexagon: two parallels above a strand, the right one crosses first. -/
theorem rMatrix_tensor_left (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι)
    (N : WeightModule K κ) (L : WeightModule K μ) (u u' : ι × κ) (l l' : μ) :
    rMatrix A (M.tensor A N) L u l u' l' =
      ∑ k, rMatrix A N L u.2 l u'.2 k * rMatrix A M L u.1 k u'.1 l' := by
  set n := (((M.tensor A N).wt u' - (M.tensor A N).wt u) / 2).toNat with hn
  set a := ((M.wt u'.1 - M.wt u.1) / 2).toNat with ha
  set b := ((N.wt u'.2 - N.wt u.2) / 2).toNat with hb
  have hl := congrFun₂ (braidingCoeff_smul_raise_tensor hA M N n) u' u
  simp only [Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, weightPow, mul_diagonal,
    smul_eq_mul] at hl
  rw [rMatrix, ← hn, hl]
  by_cases h : (M.raise ^ a) u'.1 u.1 * (N.raise ^ b) u'.2 u.2 = 0
  · rw [Finset.sum_eq_zero, zero_mul, zero_mul, Finset.sum_eq_zero]
    · intro k _
      rcases mul_eq_zero.1 h with h | h <;> simp [rMatrix, ← ha, ← hb, h]
    · intro p _
      by_cases hM : (M.raise ^ p.1) u'.1 u.1 = 0
      · simp [hM]
      by_cases hN : (N.raise ^ p.2) u'.2 u.2 = 0
      · simp [hN]
      rw [ha, hb, toNat_wt_sub hM, toNat_wt_sub hN] at h
      exact absurd h (mul_ne_zero hM hN)
  have hM := left_ne_zero_of_mul h
  have hN := right_ne_zero_of_mul h
  have hab : n = a + b := by
    have := M.wt_raise_pow a _ _ hM
    have := N.wt_raise_pow b _ _ hN
    simp only [hn, tensor]
    omega
  rw [Finset.sum_eq_single (a, b)]
  · rw [hab, pow_add, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rMatrix_eq_of_ne_zero A hN, rMatrix_eq_of_ne_zero A hM]
    by_cases hk : (L.lower ^ b) k l = 0
    · simp [hk]
    rw [L.wt_lower_pow b k l hk, show M.wt u.1 * (L.wt l - 2 * (b : ℤ)) =
      M.wt u.1 * L.wt l + -2 * (b : ℤ) * M.wt u.1 by ring, zpow_add, Units.val_mul,
      show (M.tensor A N).wt u * L.wt l = M.wt u.1 * L.wt l + N.wt u.2 * L.wt l by
        simp only [tensor]; ring, zpow_add, Units.val_mul]
    ring
  · rintro ⟨p, q⟩ _ hpq
    by_cases hp : (M.raise ^ p) u'.1 u.1 = 0
    · simp [hp]
    by_cases hq : (N.raise ^ q) u'.2 u.2 = 0
    · simp [hq]
    rw [ha, hb, toNat_wt_sub hp, toNat_wt_sub hq] at hpq
    exact absurd rfl hpq
  · intro h'
    exact absurd (Finset.mem_antidiagonal.2 hab.symm) h'

/-- The power of the R-matrix may be read off from the lower strand. -/
theorem rMatrix_eq_lower (A : Kˣ) (M : WeightModule K ι) (N : WeightModule K κ) (u u' : ι)
    (l l' : κ) {k : ℕ} (hk : k = ((N.wt l - N.wt l') / 2).toNat) :
    rMatrix A M N u l u' l' = braidingCoeff A k * (M.raise ^ k) u' u * (N.lower ^ k) l' l *
      ((A ^ (M.wt u * N.wt l) : Kˣ) : K) := by
  by_cases h : (M.raise ^ k) u' u = 0
  · rw [rMatrix, h]
    set j := ((M.wt u' - M.wt u) / 2).toNat with hj
    by_cases hN : (N.lower ^ j) l' l = 0
    · simp [hN]
    have : j = k := by have := N.wt_lower_pow j l' l hN; omega
    simp [this, h]
  · exact rMatrix_eq_of_ne_zero A h N l l'

/-- The second hexagon: one strand above two parallels, the left one crossed first. -/
theorem rMatrix_tensor_right (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (L : WeightModule K μ)
    (M : WeightModule K ι) (N : WeightModule K κ) (u u' : μ) (l l' : ι × κ) :
    rMatrix A L (M.tensor A N) u l u' l' =
      ∑ p, rMatrix A L M u l.1 p l'.1 * rMatrix A L N p l.2 u' l'.2 := by
  set n := (((M.tensor A N).wt l - (M.tensor A N).wt l') / 2).toNat with hn
  set b := ((M.wt l.1 - M.wt l'.1) / 2).toNat with hb
  set a := ((N.wt l.2 - N.wt l'.2) / 2).toNat with ha
  have hl := congrFun₂ (braidingCoeff_smul_lower_tensor hA M N n) l' l
  simp only [Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, weightPow, mul_diagonal,
    smul_eq_mul] at hl
  rw [rMatrix_eq_lower A L _ u u' l l' hn, mul_right_comm (braidingCoeff A n), hl]
  simp only [rMatrix_eq_lower A L M _ _ _ _ hb, rMatrix_eq_lower A L N _ _ _ _ ha]
  have hM : ∀ k, (M.lower ^ k) l'.1 l.1 ≠ 0 → k = b := fun k hk => by
    have := M.wt_lower_pow k _ _ hk; omega
  have hN : ∀ k, (N.lower ^ k) l'.2 l.2 ≠ 0 → k = a := fun k hk => by
    have := N.wt_lower_pow k _ _ hk; omega
  by_cases h : (M.lower ^ b) l'.1 l.1 * (N.lower ^ a) l'.2 l.2 = 0
  · rw [Finset.sum_eq_zero, zero_mul, zero_mul, Finset.sum_eq_zero]
    · intro p _
      rcases mul_eq_zero.1 h with h | h <;> simp [h]
    · intro p _
      by_cases h1 : (M.lower ^ p.2) l'.1 l.1 = 0
      · simp [h1]
      by_cases h2 : (N.lower ^ p.1) l'.2 l.2 = 0
      · simp [h2]
      rw [← hM _ h1, ← hN _ h2] at h
      exact absurd h (mul_ne_zero h1 h2)
  have hMb := left_ne_zero_of_mul h
  have hNa := right_ne_zero_of_mul h
  have hab : n = a + b := by
    have := M.wt_lower_pow b _ _ hMb
    have := N.wt_lower_pow a _ _ hNa
    simp only [hn, tensor]
    omega
  rw [Finset.sum_eq_single (a, b)]
  · rw [hab, pow_add, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (L.raise ^ b) p u = 0
    · simp [hp]
    rw [L.wt_raise_pow b p u hp, show (L.wt u + 2 * (b : ℤ)) * N.wt l.2 =
      L.wt u * N.wt l.2 + 2 * (b : ℤ) * N.wt l.2 by ring, zpow_add, Units.val_mul,
      show L.wt u * (M.tensor A N).wt l = L.wt u * M.wt l.1 + L.wt u * N.wt l.2 by
        simp only [tensor]; ring, zpow_add, Units.val_mul]
    ring
  · rintro ⟨p, q⟩ _ hpq
    by_cases h1 : (M.lower ^ q) l'.1 l.1 = 0
    · simp [h1]
    by_cases h2 : (N.lower ^ p) l'.2 l.2 = 0
    · simp [h2]
    exact absurd (by rw [hM _ h1, hN _ h2]) hpq
  · intro h'
    exact absurd (Finset.mem_antidiagonal.2 hab.symm) h'

theorem forall_inv_pow_ne_one (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) :
    ∀ n : ℕ, n ≠ 0 → ((A⁻¹ : Kˣ) : K) ^ n ≠ 1 := fun _ => inv_pow_ne_one hA

/-- The first hexagon at a crossing of either sign. -/
theorem braiding_tensor_left (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool)
    (M : WeightModule K ι) (N : WeightModule K κ) (L : WeightModule K μ) (u u' : ι × κ) (l l' : μ) :
    braiding A pos (M.tensor A N) L u l u' l' =
      if pos then ∑ k, braiding A pos N L u.2 l u'.2 k * braiding A pos M L u.1 k u'.1 l'
      else ∑ k, braiding A pos M L u.1 l u'.1 k * braiding A pos N L u.2 k u'.2 l' := by
  cases pos
  · simp only [braiding, Bool.false_eq_true, if_false, dual_tensor,
      rMatrix_tensor_left (forall_inv_pow_ne_one hA)]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp only [braiding, if_true, rMatrix_tensor_left hA]

/-- The second hexagon at a crossing of either sign. -/
theorem braiding_tensor_right (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool)
    (L : WeightModule K μ) (M : WeightModule K ι) (N : WeightModule K κ) (u u' : μ) (l l' : ι × κ) :
    braiding A pos L (M.tensor A N) u l u' l' =
      if pos then ∑ p, braiding A pos L M u l.1 p l'.1 * braiding A pos L N p l.2 u' l'.2
      else ∑ p, braiding A pos L N u l.2 p l'.2 * braiding A pos L M p l.1 u' l'.1 := by
  cases pos
  · simp only [braiding, Bool.false_eq_true, if_false, dual_tensor,
      rMatrix_tensor_right (forall_inv_pow_ne_one hA)]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp only [braiding, if_true, rMatrix_tensor_right hA]

theorem pow_comm_of_mul_eq {g : Matrix κ ι K} {P : Matrix ι ι K} {Q : Matrix κ κ K}
    (h : g * P = Q * g) : ∀ k : ℕ, g * P ^ k = Q ^ k * g
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← Matrix.mul_assoc, pow_comm_of_mul_eq h k, Matrix.mul_assoc, h,
      ← Matrix.mul_assoc, ← pow_succ]

/-- A map of modules may slide along the upper strand. -/
theorem sum_rMatrix_upper (A : Kˣ) {M : WeightModule K ι} {N : WeightModule K κ} {g : Matrix κ ι K}
    (hg : IsHom M N g) (L : WeightModule K μ) (u : ι) (l l' : μ) (v : κ) :
    ∑ w, g w u * rMatrix A N L w l v l' = ∑ w, rMatrix A M L u l w l' * g v w := by
  set k := ((N.wt v - M.wt u) / 2).toNat with hk
  set c := braidingCoeff A k * (L.lower ^ k) l' l * ((A ^ (M.wt u * L.wt l) : Kˣ) : K)
  calc ∑ w, g w u * rMatrix A N L w l v l' = c * (N.raise ^ k * g) v u := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : g w u = 0
        · simp [h]
        rw [rMatrix, hg.1 w u h, ← hk]
        simp only [c]
        ring
    _ = c * (g * M.raise ^ k) v u := by rw [pow_comm_of_mul_eq hg.2.1 k]
    _ = ∑ w, rMatrix A M L u l w l' * g v w := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : g v w = 0
        · simp [h]
        rw [rMatrix, ← hg.1 v w h, ← hk]
        simp only [c]
        ring

/-- A map of modules may slide along the lower strand. -/
theorem sum_rMatrix_lower (A : Kˣ) {M : WeightModule K ι} {N : WeightModule K κ} {g : Matrix κ ι K}
    (hg : IsHom M N g) (L : WeightModule K μ) (u u' : μ) (l : ι) (v : κ) :
    ∑ w, g w l * rMatrix A L N u w u' v = ∑ w, rMatrix A L M u l u' w * g v w := by
  set k := ((M.wt l - N.wt v) / 2).toNat with hk
  set c := braidingCoeff A k * (L.raise ^ k) u' u * ((A ^ (L.wt u * M.wt l) : Kˣ) : K)
  calc ∑ w, g w l * rMatrix A L N u w u' v = c * (N.lower ^ k * g) v l := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : g w l = 0
        · simp [h]
        rw [rMatrix_eq_lower A L N u u' w v rfl, hg.1 w l h, ← hk]
        simp only [c]
        ring
    _ = c * (g * M.lower ^ k) v l := by rw [pow_comm_of_mul_eq hg.2.2 k]
    _ = ∑ w, rMatrix A L M u l u' w * g v w := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : g v w = 0
        · simp [h]
        rw [rMatrix_eq_lower A L M u u' l w rfl, ← hg.1 v w h, ← hk]
        simp only [c]
        ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem IsHom.dual {M : WeightModule K ι} {N : WeightModule K κ} {g : Matrix κ ι K}
    (hg : IsHom M N g) : IsHom N.dual M.dual gᵀ := by
  refine ⟨fun i j h => ?_, ?_, ?_⟩
  · simpa [WeightModule.dual] using (hg.1 j i h).symm
  · simp [WeightModule.dual, ← Matrix.transpose_mul, hg.2.1]
  · simp [WeightModule.dual, ← Matrix.transpose_mul, hg.2.2]

/-- A map of modules may slide along the upper strand of either crossing. -/
theorem sum_braiding_upper (A : Kˣ) (pos : Bool) {M : WeightModule K ι} {N : WeightModule K κ}
    {g : Matrix κ ι K} (hg : IsHom M N g) (L : WeightModule K μ) (u : ι) (l l' : μ) (v : κ) :
    ∑ w, g w u * braiding A pos N L w l v l' = ∑ w, braiding A pos M L u l w l' * g v w := by
  cases pos
  · simpa [braiding, Matrix.transpose_apply, mul_comm] using
      (sum_rMatrix_upper A⁻¹ hg.dual L.dual v l' l u).symm
  · simpa [braiding] using sum_rMatrix_upper A hg L u l l' v

/-- A map of modules may slide along the lower strand of either crossing. -/
theorem sum_braiding_lower (A : Kˣ) (pos : Bool) {M : WeightModule K ι} {N : WeightModule K κ}
    {g : Matrix κ ι K} (hg : IsHom M N g) (L : WeightModule K μ) (u u' : μ) (l : ι) (v : κ) :
    ∑ w, g w l * braiding A pos L N u w u' v = ∑ w, braiding A pos L M u l u' w * g v w := by
  cases pos
  · simpa [braiding, Matrix.transpose_apply, mul_comm] using
      (sum_rMatrix_lower A⁻¹ hg.dual L.dual u' u v l).symm
  · simpa [braiding] using sum_rMatrix_lower A hg L u u' l v

theorem submatrix_equiv_pow {P : Matrix ι ι K} (e : κ ≃ ι) :
    ∀ k : ℕ, P.submatrix e e ^ k = (P ^ k).submatrix e e
  | 0 => by simp
  | k + 1 => by rw [pow_succ, submatrix_equiv_pow e k, submatrix_mul_equiv, ← pow_succ]

theorem braiding_reindex_left (A : Kˣ) (pos : Bool) (e : ι ≃ ι') (M : WeightModule K ι)
    (L : WeightModule K μ) (u u' : ι') (l l' : μ) :
    braiding A pos (M.reindex e) L u l u' l' = braiding A pos M L (e.symm u) l (e.symm u') l' := by
  cases pos <;> simp [braiding, rMatrix, reindex, WeightModule.dual, Matrix.transpose_submatrix,
    submatrix_equiv_pow, neg_mul]

theorem braiding_reindex_right (A : Kˣ) (pos : Bool) (e : ι ≃ ι') (L : WeightModule K μ)
    (M : WeightModule K ι) (u u' : μ) (l l' : ι') :
    braiding A pos L (M.reindex e) u l u' l' = braiding A pos L M u (e.symm l) u' (e.symm l') := by
  cases pos <;> simp [braiding, rMatrix, reindex, WeightModule.dual, Matrix.transpose_submatrix,
    submatrix_equiv_pow]

/-- On two fundamental modules the braiding is the weight of a crossing. -/
theorem braiding_fundamental (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool)
    (u l u' l' : Bool) :
    braiding A pos fundamental fundamental u l u' l' = crossingWeight A pos u l u' l' := by
  have h1 : ∀ {B : Kˣ}, (∀ n : ℕ, n ≠ 0 → (B : K) ^ n ≠ 1) →
      braidingCoeff B 1 = (B : K) ^ 2 - ((B⁻¹ : Kˣ) : K) ^ 2 := by
    intro B hB
    have h := braidingCoeff_succ hB 0
    rw [braidingCoeff_zero, zero_add, pow_one, mul_one] at h
    refine mul_left_cancel₀ (sub_ne_zero.2 (inv_pow_ne_one hB (by omega : 4 ≠ 0)).symm) ?_
    rw [h, Units.val_inv_eq_inv_val]
    field_simp [B.ne_zero]
  have ha := h1 hA
  have hb := h1 (forall_inv_pow_ne_one hA)
  cases pos <;> cases u <;> cases l <;> cases u' <;> cases l' <;>
    simp [braiding, rMatrix, crossingWeight, fundamental, WeightModule.dual, ha, hb,
      Units.val_inv_eq_inv_val] <;>
    field_simp

/-- On the trivial module as a lower strand the braiding is the identity. -/
theorem braiding_tensorPower_zero_right (A : Kˣ) (pos : Bool) (M : WeightModule K ι) (u u' : ι)
    (l l' : Fin 0 → Bool) :
    braiding A pos M (tensorPower A 0) u l u' l' = if u' = u then 1 else 0 := by
  have key : ∀ (B : Kˣ) (P : WeightModule K ι) (T : WeightModule K (Fin 0 → Bool)) (a b : ι),
      ∀ (l l' : Fin 0 → Bool), T.wt = 0 → T.lower = 0 →
        rMatrix B P T a l b l' = if b = a then 1 else 0 := by
    intro B P T a b l l' hw hT
    rw [rMatrix_eq_lower B P T a b l l' (k := 0) (by simp [hw]), Subsingleton.elim l' l]
    simp [hw, Matrix.one_apply]
  cases pos
  · simp only [braiding, Bool.false_eq_true, if_false]
    rw [key _ _ _ _ _ _ _ (by ext; simp [tensorPower, WeightModule.dual])
      (by simp [tensorPower, WeightModule.dual])]
    simp [eq_comm]
  · simp only [braiding, if_true]
    exact key _ _ _ _ _ _ _ rfl rfl

/-- On the trivial module as an upper strand the braiding is the identity. -/
theorem braiding_tensorPower_zero_left (A : Kˣ) (pos : Bool) (M : WeightModule K ι)
    (u u' : Fin 0 → Bool) (l l' : ι) :
    braiding A pos (tensorPower A 0) M u l u' l' = if l' = l then 1 else 0 := by
  obtain rfl := Subsingleton.elim u u'
  cases pos <;> simp [braiding, rMatrix, tensorPower, WeightModule.dual, Matrix.one_apply, eq_comm]

/-- On one letter above a word the braiding is the weight of a row of crossings. -/
theorem braiding_fundamental_tensorPower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool) :
    ∀ {n : ℕ} (u : Bool) (l : Fin n → Bool) (u' : Bool) (l' : Fin n → Bool),
      braiding A pos fundamental (tensorPower A n) u l u' l' = rowWeight A pos u l u' l'
  | 0, u, l, u', l' => by rw [braiding_tensorPower_zero_right, rowWeight]
  | n + 1, u, l, u', l' => by
    simp only [tensorPower, braiding_reindex_right, braiding_tensor_right hA, rowWeight,
      braiding_fundamental hA, braiding_fundamental_tensorPower hA pos]
    rfl

/-- On two words the braiding is the weight of the grid of crossings. -/
theorem braiding_tensorPower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool) :
    ∀ {m n : ℕ} (u : Fin m → Bool) (l : Fin n → Bool) (u' : Fin m → Bool) (l' : Fin n → Bool),
      braiding A pos (tensorPower A m) (tensorPower A n) u l u' l' = gridWeight A pos u l u' l'
  | 0, n, u, l, u', l' => by rw [braiding_tensorPower_zero_left, gridWeight]
  | m + 1, n, u, l, u', l' => by
    rw [show tensorPower A (m + 1) = (fundamental.tensor A (tensorPower A m)).reindex (consWord m)
      from rfl, braiding_reindex_left, braiding_tensor_left hA, gridWeight]
    simp only [braiding_tensorPower hA pos (m := m), braiding_fundamental_tensorPower hA pos]
    rfl

theorem blockDiagonal'_pow' {S : Type*} [Fintype S] [DecidableEq S] {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] (P : ∀ s, Matrix (ι s) (ι s) K) :
    ∀ k : ℕ, blockDiagonal' P ^ k = blockDiagonal' fun s => P s ^ k
  | 0 => by simp [← blockDiagonal'_one]; rfl
  | k + 1 => by
    rw [pow_succ, blockDiagonal'_pow' P k, ← blockDiagonal'_mul]
    simp [pow_succ]

/-- The braiding of direct sums keeps each strand in its summand. -/
theorem braiding_sum (A : Kˣ) (pos : Bool) {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]
    [DecidableEq T] {ι : S → Type*} {κ : T → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    [∀ t, Fintype (κ t)] [∀ t, DecidableEq (κ t)] (M : ∀ s, WeightModule K (ι s))
    (N : ∀ t, WeightModule K (κ t)) (s s' : S) (t t' : T) (u : ι s) (l : κ t) (u' : ι s')
    (l' : κ t') :
    braiding A pos (WeightModule.sum M) (WeightModule.sum N) ⟨s, u⟩ ⟨t, l⟩ ⟨s', u'⟩ ⟨t', l'⟩ =
      if h : s' = s ∧ t' = t then braiding A pos (M s) (N t) u l (h.1 ▸ u') (h.2 ▸ l') else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    cases pos <;> simp [braiding, rMatrix, WeightModule.sum, WeightModule.dual, blockDiagonal'_pow']
  · rcases not_and_or.1 h with h | h
    · cases pos <;> simp [braiding, rMatrix, WeightModule.sum, WeightModule.dual,
        blockDiagonal'_pow', blockDiagonal'_apply_ne _ _ _ h,
            blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
    · cases pos <;> simp [braiding, rMatrix, WeightModule.sum, WeightModule.dual,
        blockDiagonal'_pow', blockDiagonal'_apply_ne _ _ _ h,
            blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]

end WeightModule

end Canon.QHolonomicity

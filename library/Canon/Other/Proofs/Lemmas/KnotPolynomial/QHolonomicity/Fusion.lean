import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.WeightModule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The decomposition of the tensor powers of the fundamental module

Tensoring with the fundamental module sends the module of dimension `n` to those of dimensions
`n + 1` and `n - 1`, so the `m`th tensor power is a sum of irreducible modules with the
multiplicities by which `X ^ m` is a sum of Chebyshev polynomials.
-/

open Matrix
open scoped Kronecker

namespace Canon.QHolonomicity.WeightModule

variable {K : Type*} [Field K] (A : Kˣ)
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]

/-- Isomorphism of modules by a pair of inverse matrices. -/
def Isomorphic (M : WeightModule K ι) (N : WeightModule K κ) : Prop :=
  ∃ (g : Matrix κ ι K) (f : Matrix ι κ K), IsHom M N g ∧ g * f = 1 ∧ f * g = 1

omit [DecidableEq ι] [DecidableEq κ] in
theorem IsHom.comp {M : WeightModule K ι} {N : WeightModule K κ} {L : WeightModule K μ}
    {g : Matrix κ ι K} {h : Matrix μ κ K} (hh : IsHom N L h) (hg : IsHom M N g) :
    IsHom M L (h * g) := by
  refine ⟨fun i j hij => ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply] at hij
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    rw [hh.1 i k (left_ne_zero_of_mul hk), hg.1 k j (right_ne_zero_of_mul hk)]
  · rw [Matrix.mul_assoc, hg.2.1, ← Matrix.mul_assoc, hh.2.1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem Isomorphic.trans [DecidableEq μ] {M : WeightModule K ι} {N : WeightModule K κ}
    {L : WeightModule K μ} (h₁ : Isomorphic M N) (h₂ : Isomorphic N L) : Isomorphic M L := by
  obtain ⟨g, f, hg, hgf, hfg⟩ := h₁
  obtain ⟨g', f', hg', hgf', hfg'⟩ := h₂
  refine ⟨g' * g, f * f', hg'.comp hg, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc g, hgf, Matrix.one_mul, hgf']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc f', hfg', Matrix.one_mul, hfg]

/-- Renaming the basis gives an isomorphic module. -/
theorem isomorphic_reindex (e : ι ≃ κ) (M : WeightModule K ι) : Isomorphic M (M.reindex e) := by
  have h1 : ∀ P : Matrix ι ι K, (1 : Matrix ι ι K).submatrix e.symm id * P =
      P.submatrix e.symm id := fun P => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  have h2 : ∀ P : Matrix ι ι K, P.submatrix e.symm e.symm * (1 : Matrix ι ι K).submatrix e.symm id =
      P.submatrix e.symm id := fun P => by rw [submatrix_mul_equiv, Matrix.mul_one]
  refine ⟨(1 : Matrix ι ι K).submatrix e.symm id, (1 : Matrix ι ι K).submatrix id e.symm,
    ⟨fun i j h => ?_, ?_, ?_⟩, ?_, ?_⟩
  · have : e.symm i = j := by_contra fun hij => h (Matrix.one_apply_ne hij)
    simp [reindex, this]
  · exact (h1 _).trans (h2 _).symm
  · exact (h1 _).trans (h2 _).symm
  · exact (submatrix_mul 1 1 e.symm id e.symm Function.bijective_id).symm.trans
      (by rw [Matrix.one_mul, submatrix_one_equiv])
  · rw [submatrix_mul_equiv, Matrix.mul_one, submatrix_id_id]

/-- Tensoring on the left respects isomorphisms. -/
theorem Isomorphic.tensor_left {M : WeightModule K ι} {N : WeightModule K κ} (h : Isomorphic M N)
    [DecidableEq μ] (L : WeightModule K μ) : Isomorphic (L.tensor A M) (L.tensor A N) := by
  obtain ⟨g, f, hg, hgf, hfg⟩ := h
  refine ⟨(1 : Matrix μ μ K) ⊗ₖ g, (1 : Matrix μ μ K) ⊗ₖ f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    rw [kroneckerMap_apply] at h
    obtain rfl : a = b := by_contra fun hab => left_ne_zero_of_mul h (Matrix.one_apply_ne hab)
    simp [WeightModule.tensor, hg.1 i j (right_ne_zero_of_mul h)]
  · simp [WeightModule.tensor, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, hg.2.1]
  · have hw : g * M.weightPow A 2 = N.weightPow A 2 * g := by
      ext i j
      rw [weightPow, weightPow, mul_diagonal, diagonal_mul]
      by_cases h : g i j = 0
      · simp [h]
      · rw [hg.1 i j h, mul_comm]
    simp [WeightModule.tensor, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, hg.2.2, hw]
  · rw [← mul_kronecker_mul, hgf, Matrix.one_mul, one_kronecker_one]
  · rw [← mul_kronecker_mul, hfg, Matrix.one_mul, one_kronecker_one]

/-- Direct sums respect isomorphisms. -/
theorem Isomorphic.sum {S : Type*} [Fintype S] [DecidableEq S] {ι κ : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
    {M : ∀ s, WeightModule K (ι s)} {N : ∀ s, WeightModule K (κ s)}
    (h : ∀ s, Isomorphic (M s) (N s)) :
    Isomorphic (WeightModule.sum M) (WeightModule.sum N) := by
  choose g f hg hgf hfg using h
  refine ⟨blockDiagonal' g, blockDiagonal' f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨s, i⟩ ⟨t, j⟩ h
    obtain rfl : s = t := by_contra fun hst => h (blockDiagonal'_apply_ne _ i j hst)
    exact (hg s).1 i j (by rwa [blockDiagonal'_apply_eq] at h)
  · simp [WeightModule.sum, ← blockDiagonal'_mul, (hg _).2.1]
  · simp [WeightModule.sum, ← blockDiagonal'_mul, (hg _).2.2]
  · simp [← blockDiagonal'_mul, hgf, ← blockDiagonal'_one]
    rfl
  · simp [← blockDiagonal'_mul, hfg, ← blockDiagonal'_one]
    rfl

/-- The dimensions of the two summands of the fundamental module times that of dimension `n`. -/
def fusionDim (n : ℕ) (k : Bool) : ℕ := if k then (if n = 0 then 0 else n + 1) else n - 1

section Coordinates

variable {n : ℕ}

theorem sum_fin_ite (F : ℕ → K) (m : ℕ) :
    ∑ x : Fin n, (if (x : ℕ) = m then F x else 0) = if m < n then F m else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun x _ hx => if_neg fun hh => hx (Fin.ext hh)) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun x _ => if_neg fun hh : (x : ℕ) = m => h (hh ▸ x.2)

theorem sum_mul_raise_irreducible (F : ℕ → K) (j : Fin n) :
    ∑ x : Fin n, F x * (irreducible A n).raise x j = if (j : ℕ) = 0 then 0 else
      F ((j : ℕ) - 1) * (qNat (A ^ 2) j * qNat (A ^ 2) (n - j)) := by
  have h : ∀ x : Fin n, F x * (irreducible A n).raise x j = if (x : ℕ) + 1 = j then
      F x * (qNat (A ^ 2) j * qNat (A ^ 2) (n - j)) else 0 := fun x => by
    simp only [irreducible, of_apply, mul_ite, mul_zero]
  simp only [h]
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  · simp only [show ∀ x : ℕ, x + 1 = (j : ℕ) ↔ x = (j : ℕ) - 1 from fun x => by omega, hj,
      if_false, sum_fin_ite (n := n) (fun x => F x * (qNat (A ^ 2) j * qNat (A ^ 2) (n - j))),
      if_pos (show (j : ℕ) - 1 < n by omega)]

theorem sum_mul_lower_irreducible (F : ℕ → K) (j : Fin n) :
    ∑ x : Fin n, F x * (irreducible A n).lower x j =
      if (j : ℕ) + 1 < n then F ((j : ℕ) + 1) else 0 := by
  simp only [irreducible, of_apply, mul_ite, mul_one, mul_zero, sum_fin_ite]

theorem sum_raise_irreducible_mul (F : ℕ → K) (i : Fin n) :
    ∑ x : Fin n, (irreducible A n).raise i x * F x = if (i : ℕ) + 1 < n then
      qNat (A ^ 2) (i + 1) * qNat (A ^ 2) (n - (i + 1)) * F ((i : ℕ) + 1) else 0 := by
  simp only [irreducible, of_apply, ite_mul, zero_mul, eq_comm (a := (i : ℕ) + 1)]
  exact sum_fin_ite (fun x => qNat (A ^ 2) x * qNat (A ^ 2) (n - x) * F x) _

theorem sum_lower_irreducible_mul (F : ℕ → K) (i : Fin n) :
    ∑ x : Fin n, (irreducible A n).lower i x * F x =
      if (i : ℕ) = 0 then 0 else F ((i : ℕ) - 1) := by
  simp only [irreducible, of_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · simp only [show ∀ x : ℕ, (i : ℕ) = x + 1 ↔ x = (i : ℕ) - 1 from fun x => by omega, hi,
      if_false, sum_fin_ite, if_pos (show (i : ℕ) - 1 < n by omega)]

end Coordinates

/-- `[j + 1] = q [j] + q ^ (-j)`. -/
theorem qNat_succ_eq_mul_add (q : Kˣ) (j : ℕ) :
    qNat q (j + 1) = (q : K) * qNat q j + ((q ^ (-(j : ℤ)) : Kˣ) : K) := by
  rw [qNat_add, qNat_one]
  simp

/-- `[j + 1] = q ^ j + q⁻¹ [j]`. -/
theorem qNat_succ_eq_add_mul (q : Kˣ) (j : ℕ) :
    qNat q (j + 1) = ((q ^ (j : ℤ) : Kˣ) : K) + ((q⁻¹ : Kˣ) : K) * qNat q j := by
  rw [add_comm j, qNat_add, qNat_one]
  simp

/-- The raised coefficient of the summand of dimension `n + 1`. -/
def fusionAlpha (n j : ℕ) : K := (((A ^ 2) ^ ((n : ℤ) - j) : Kˣ) : K) * qNat (A ^ 2) j

/-- The raised coefficient of the summand of dimension `n - 1`. -/
def fusionGamma (n j : ℕ) : K :=
  -((((A ^ 2) ^ (-((j : ℤ) + 1)) : Kˣ) : K) * qNat (A ^ 2) (n - 1 - j))

/-- The embedding of a summand, on the natural numbers. -/
def fusionEntry (n : ℕ) (k b : Bool) (i j : ℕ) : K :=
  match k, b with
  | true, true => if i = j then 1 else 0
  | true, false => if i + 1 = j then fusionAlpha A n j else 0
  | false, true => if i = j + 1 then 1 else 0
  | false, false => if i = j then fusionGamma A n j else 0

theorem wt_fusionEntry {n : ℕ} {k b : Bool} {i : Fin n} {j : Fin (fusionDim n k)}
    (h : fusionEntry A n k b i j ≠ 0) :
    (fundamental.tensor A (irreducible A n)).wt (b, i) = (irreducible A (fusionDim n k)).wt j := by
  have := i.2; have := j.2
  cases k <;> cases b <;> simp only [fusionEntry, ne_eq, ite_eq_right_iff, not_forall] at h <;>
    obtain ⟨hij, -⟩ := h <;>
    simp only [tensor, fundamental, irreducible, fusionDim, Bool.false_eq_true, if_false,
      if_true] at * <;>
    split_ifs at * <;> omega

theorem fusionEntry_raise {n : ℕ} (k b : Bool) (i : Fin n) (j : Fin (fusionDim n k)) :
    ∑ x : Fin (fusionDim n k), fusionEntry A n k b i x * (irreducible A (fusionDim n k)).raise x j =
      ∑ y : Bool × Fin n, (fundamental.tensor A (irreducible A n)).raise (b, i) y *
        fusionEntry A n k y.1 y.2 j := by
  have hn : n ≠ 0 := (i.pos).ne'
  have hj : (j : ℕ) < fusionDim n k := j.2
  rw [sum_mul_raise_irreducible A (fun x => fusionEntry A n k b i x), Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [tensor, weightPow, Matrix.add_apply, kroneckerMap_apply, fundamental, of_apply,
    diagonal_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, sum_raise_irreducible_mul A (fun x => fusionEntry A n k true x j),
    sum_raise_irreducible_mul A (fun x => fusionEntry A n k false x j)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hA0 : (A : K) ^ 2 ≠ 0 := pow_ne_zero 2 A.ne_zero
  cases k <;> cases b <;> simp [fusionEntry, fusionDim] at hj ⊢ <;> split_ifs <;>
    first | omega | rfl | simp only [add_zero, zero_add] | skip
  · generalize (i : ℕ) = a at *
    obtain ⟨r, rfl⟩ : ∃ r, m = a + 1 + r := ⟨m - (a + 1), by omega⟩
    rw [show (j : ℕ) = a + 1 by omega, show a + 1 - 1 = a by omega]
    simp only [fusionGamma, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      show a + 1 + r + 1 - 1 - a = r + 1 by omega, add_tsub_cancel_left,
      show a + 1 + r + 1 - 1 - (a + 1) = r by omega,
      show a + 1 + r - a = r + 1 by omega]
    rw [show (-((a : ℤ) + 1)) = 1 + -(((a + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
      zpow_add₀ hA0, zpow_one]
    ring
  · rw [show (j : ℕ) = 0 by omega, show (i : ℕ) = 0 by omega]
    simp [fusionGamma, qNat_one]
  · rw [show (i : ℕ) = j by omega, qNat_succ_eq_mul_add]
    simp only [fusionGamma, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      show m + 1 - 1 - (j : ℕ) = m - j by omega]
    rw [neg_add, zpow_add₀ hA0, zpow_neg_one]
    field_simp
    ring
  · generalize (i : ℕ) = a at *
    obtain ⟨r, rfl⟩ : ∃ r, m = a + 1 + r := ⟨m - (a + 1), by omega⟩
    rw [show (j : ℕ) = a + 1 + 1 by omega, show a + 1 + 1 - 1 = a + 1 by omega,
      show a + 1 + r + 1 + 1 - (a + 1 + 1) = r + 1 by omega,
      show a + 1 + r - a = r + 1 by omega]
    simp only [fusionAlpha, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
    push_cast
    rw [show (a : ℤ) + 1 + r + 1 - (a + 1) = 1 + r by ring,
      show (a : ℤ) + 1 + r + 1 - (a + 1 + 1) = r by ring, zpow_add₀ hA0, zpow_one]
    ring
  · generalize (i : ℕ) = a at *
    obtain ⟨r, rfl⟩ : ∃ r, m = a + 1 + r := ⟨m - (a + 1), by omega⟩
    rw [show (j : ℕ) = a + 1 by omega, show a + 1 + r + 1 + 1 - (a + 1) = r + 1 + 1 by omega,
      show a + 1 + r - a = r + 1 by omega, qNat_succ_eq_add_mul (A ^ 2) (r + 1)]
    simp only [fusionAlpha, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    push_cast
    rw [show (a : ℤ) + 1 + r + 1 - (a + 1) = r + 1 by ring]
    ring
  · rw [show (j : ℕ) = m + 1 by omega, show m + 1 + 1 - (m + 1) = 1 by omega, qNat_one]
    simp [fusionAlpha]

theorem fusionAlpha_succ (n j : ℕ) : fusionAlpha A n (j + 1) =
    (((A ^ 2) ^ ((n : ℤ) - 1 - 2 * j) : Kˣ) : K) + fusionAlpha A n j := by
  simp only [fusionAlpha, qNat_succ_eq_mul_add, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    ← zpow_add_one]
  rw [show (n : ℤ) - ((j + 1 : ℕ) : ℤ) + 1 = n - j by push_cast; ring,
    show (n : ℤ) - ((j + 1 : ℕ) : ℤ) + -(j : ℤ) = n - 1 - 2 * j by push_cast; ring, add_comm]

theorem fusionGamma_succ {n j : ℕ} (hj : j + 1 < n) : fusionGamma A n (j + 1) =
    (((A ^ 2) ^ ((n : ℤ) - 1 - 2 * (j + 1 : ℕ)) : Kˣ) : K) + fusionGamma A n j := by
  obtain ⟨r, rfl⟩ : ∃ r, n = j + 2 + r := ⟨n - (j + 2), by omega⟩
  rw [fusionGamma, fusionGamma, show j + 2 + r - 1 - (j + 1) = r by omega,
    show j + 2 + r - 1 - j = r + 1 by omega, qNat_succ_eq_add_mul]
  simp only [mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add, ← zpow_sub_one]
  push_cast
  rw [show (j : ℤ) + 2 + r - 1 - 2 * ((j : ℤ) + 1) = -((j : ℤ) + 1) + r by ring,
    show -((j : ℤ) + 1) - 1 = -((j : ℤ) + 1 + 1) by ring]
  ring

theorem fusionEntry_lower {n : ℕ} (k b : Bool) (i : Fin n) (j : Fin (fusionDim n k)) :
    ∑ x : Fin (fusionDim n k), fusionEntry A n k b i x * (irreducible A (fusionDim n k)).lower x j =
      ∑ y : Bool × Fin n, (fundamental.tensor A (irreducible A n)).lower (b, i) y *
        fusionEntry A n k y.1 y.2 j := by
  have hn : n ≠ 0 := (i.pos).ne'
  have hj : (j : ℕ) < fusionDim n k := j.2
  rw [sum_mul_lower_irreducible A (fun x => fusionEntry A n k b i x), Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [tensor, weightPow, Matrix.add_apply, kroneckerMap_apply, fundamental, of_apply,
    diagonal_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  cases b <;> simp only [Bool.false_eq_true, reduceCtorEq, and_true, and_false, if_true, if_false,
    Finset.sum_const_zero, sum_lower_irreducible_mul A (fun x => fusionEntry A n k true x j),
    sum_lower_irreducible_mul A (fun x => fusionEntry A n k false x j)]
  all_goals
    have hw : ((A ^ (2 * (irreducible A n).wt i) : Kˣ) : K) =
        (((A ^ 2) ^ ((n : ℤ) - 1 - 2 * (i : ℕ)) : Kˣ) : K) := by
      rw [zpow_mul]
      rfl
    have hd : fusionDim n true = n + 1 := by simp [fusionDim, hn]
    have hd' : fusionDim n false = n - 1 := rfl
    cases k <;> simp only [fusionEntry, hd, hd', hw, mul_ite, mul_one, mul_zero,
      add_zero, zero_add] at hj ⊢ <;> split_ifs <;> try omega
  all_goals try simp only [add_zero]
  · rw [show (i : ℕ) = j + 1 by omega, fusionGamma_succ A (by omega)]
  · have : n - 1 - (j : ℕ) = 1 := by omega
    rw [show (i : ℕ) = j + 1 by omega, fusionGamma, this, qNat_one, mul_one,
      show (n : ℤ) - 1 - 2 * ((j + 1 : ℕ) : ℤ) = -((j : ℕ) + 1 : ℤ) by push_cast; omega,
      add_neg_cancel]
  · rw [show (i : ℕ) = 0 by omega, show (j : ℕ) = 0 by omega]
    simp [fusionAlpha, qNat_one]
  · rw [show (i : ℕ) = j by omega, fusionAlpha_succ]

/-- The matrix that embeds the two summands. -/
def fusionMatrix (n : ℕ) : Matrix (Bool × Fin n) (Σ k, Fin (fusionDim n k)) K :=
  of fun x y => fusionEntry A n y.1 x.1 x.2 y.2

theorem isHom_fusionMatrix (n : ℕ) :
    IsHom (WeightModule.sum fun k => irreducible A (fusionDim n k))
      (fundamental.tensor A (irreducible A n)) (fusionMatrix A n) := by
  refine ⟨fun ⟨b, i⟩ ⟨k, j⟩ h => wt_fusionEntry A h, ?_, ?_⟩ <;> ext ⟨b, i⟩ ⟨k, j⟩ <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun k' _ hk => Finset.sum_eq_zero fun x _ => by
        simp [WeightModule.sum, blockDiagonal'_apply_ne _ _ _ hk]) (by simp)]
  · simpa [WeightModule.sum, fusionMatrix] using fusionEntry_raise A k b i j
  · simpa [WeightModule.sum, fusionMatrix] using fusionEntry_lower A k b i j

/-- The entries of the inverse, on the natural numbers. -/
def fusionInvEntry (n : ℕ) (k b : Bool) (j i : ℕ) : K :=
  (qNat (A ^ 2) n)⁻¹ * match k, b with
    | true, true => if j = i then (((A ^ 2) ^ (-(j : ℤ)) : Kˣ) : K) * qNat (A ^ 2) (n - j) else 0
    | true, false => if j = i + 1 then 1 else 0
    | false, true => if j + 1 = i then fusionAlpha A n (j + 1) else 0
    | false, false => if j = i then -1 else 0

theorem qNat_sq_ne_zero {A : Kˣ} (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    qNat (A ^ 2) n ≠ 0 := by
  intro h
  have := sub_inv_mul_qNat (A ^ 2) n
  rw [h, mul_zero, eq_comm, sub_eq_zero, Units.val_inj, zpow_neg, eq_inv_iff_mul_eq_one,
    ← zpow_add] at this
  refine hA (4 * n) (by omega) ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_one, Units.val_inj, ← this, ← Nat.cast_add,
    zpow_natCast, ← pow_mul]
  congr 1
  omega

theorem fusionAlpha_add {n i : ℕ} (hi : i ≤ n) :
    fusionAlpha A n i + (((A ^ 2) ^ (-(i : ℤ)) : Kˣ) : K) * qNat (A ^ 2) (n - i) =
      qNat (A ^ 2) n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [fusionAlpha, qNat_add, add_tsub_cancel_left, show ((i + r : ℕ) : ℤ) - i = r by
      push_cast; ring]

variable {A}

/-- The tensor product of the fundamental module with an irreducible one is a sum of two. -/
theorem isomorphic_fusion (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (n : ℕ) :
    Isomorphic (WeightModule.sum fun k => irreducible A (fusionDim n k))
      (fundamental.tensor A (irreducible A n)) := by
  let f : Matrix (Σ k, Fin (fusionDim n k)) (Bool × Fin n) K :=
    of fun y x => fusionInvEntry A n y.1 x.1 y.2 x.2
  have h : fusionMatrix A n * f = 1 := by
    ext ⟨b, i⟩ ⟨b', i'⟩
    have hn : n ≠ 0 := (i.pos).ne'
    have hq := qNat_sq_ne_zero hA hn
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_bool]
    simp only [fusionMatrix, f, of_apply]
    have hi := i.2
    have hi' := i'.2
    have hd : fusionDim n true = n + 1 := by simp [fusionDim, hn]
    have hd' : fusionDim n false = n - 1 := rfl
    cases b <;> simp only [fusionEntry, ite_mul, one_mul, zero_mul, eq_comm (a := (i : ℕ)),
      eq_comm (a := (i : ℕ) + 1)]
    · rw [sum_fin_ite (fun j => fusionAlpha A n j * fusionInvEntry A n true b' j i'),
        sum_fin_ite (fun j => fusionGamma A n j * fusionInvEntry A n false b' j i'), hd, hd',
        if_pos (show (i : ℕ) + 1 < n + 1 by omega)]
      have e2 : (if (i : ℕ) < n - 1 then
          fusionGamma A n i * fusionInvEntry A n false b' i i' else 0) =
          fusionGamma A n i * fusionInvEntry A n false b' i i' := by
        split_ifs with h
        · rfl
        · simp [fusionGamma, show n - 1 - (i : ℕ) = 0 by omega, qNat_zero]
      have hg : fusionGamma A n i =
          -((((A ^ 2) ^ (-((i : ℕ) + 1 : ℤ)) : Kˣ) : K) * qNat (A ^ 2) (n - 1 - i)) := rfl
      have hdet := fusionAlpha_add A (show (i : ℕ) + 1 ≤ n by omega)
      rw [show n - ((i : ℕ) + 1) = n - 1 - i by omega, Nat.cast_succ] at hdet
      rw [e2]
      cases b' <;> simp only [fusionInvEntry, Matrix.one_apply, Prod.mk.injEq, Fin.ext_iff,
        reduceCtorEq, false_and, true_and, if_false, Nat.add_right_cancel_iff]
      · split_ifs
        · field_simp
          linear_combination hdet + (-1) * hg
        · simp
      · split_ifs <;> try omega
        · field_simp
          rw [show n - ((i : ℕ) + 1) = n - 1 - i by omega, Nat.cast_succ]
          linear_combination (fusionAlpha A n ((i : ℕ) + 1)) * hg
        · simp
    · rw [sum_fin_ite (fun j => fusionInvEntry A n true b' j i'), hd,
        if_pos (show (i : ℕ) < n + 1 by omega)]
      have h0 : ∀ F : ℕ → K, (∑ x : Fin (fusionDim n false), if (x : ℕ) + 1 = i then F x else 0) =
          if (i : ℕ) = 0 then 0 else F ((i : ℕ) - 1) := fun F => by
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0]
        · simp only [show ∀ x : ℕ, x + 1 = (i : ℕ) ↔ x = (i : ℕ) - 1 from fun x => by omega,
            sum_fin_ite, hd', hi0, if_false, if_pos (show (i : ℕ) - 1 < n - 1 by omega)]
      rw [h0 (fun j => fusionInvEntry A n false b' j i')]
      cases b' <;> simp only [fusionInvEntry, Matrix.one_apply, Prod.mk.injEq, Fin.ext_iff,
        reduceCtorEq, false_and, true_and, if_false]
      · split_ifs <;> (try omega) <;> simp
      · split_ifs <;> try omega
        all_goals field_simp
        · rw [show (i : ℕ) = 0 by omega, Nat.cast_zero, neg_zero, zpow_zero, tsub_zero]
          simp
        · rw [show (i : ℕ) - 1 + 1 = i by omega]
          linear_combination fusionAlpha_add A (le_of_lt hi)
        all_goals simp
  refine ⟨fusionMatrix A n, f, isHom_fusionMatrix A n, h,
    (mul_eq_one_comm_of_card_eq _ _ K ?_).1 h⟩
  rw [Fintype.card_sigma, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  simp only [fusionDim, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> omega

/-- Flattening a sum of sums gives an isomorphic module. -/
theorem isomorphic_sum_sigma {S : Type*} [Fintype S] [DecidableEq S] {T : S → Type*}
    [∀ s, Fintype (T s)] [∀ s, DecidableEq (T s)] {ι : (Σ s, T s) → Type*}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)] (M : ∀ x, WeightModule K (ι x)) :
    Isomorphic (WeightModule.sum M)
      (WeightModule.sum fun s => WeightModule.sum fun t => M ⟨s, t⟩) := by
  have e : (WeightModule.sum M).reindex (Equiv.sigmaAssoc fun s t => ι ⟨s, t⟩) =
      WeightModule.sum fun s => WeightModule.sum fun t => M ⟨s, t⟩ := by
    ext1
    · rfl
    all_goals
      ext ⟨s, t, i⟩ ⟨s', t', i'⟩
      by_cases hs : s = s'
      · subst hs
        by_cases ht : t = t'
        · subst ht
          simp [reindex, WeightModule.sum, Equiv.sigmaAssoc]
        · simp [reindex, WeightModule.sum, Equiv.sigmaAssoc, blockDiagonal'_apply_ne _ _ _ ht,
            blockDiagonal'_apply_ne _ _ _ (show (⟨s, t⟩ : Σ s, T s) ≠ ⟨s, t'⟩ by simp [ht])]
      · simp [reindex, WeightModule.sum, Equiv.sigmaAssoc, blockDiagonal'_apply_ne _ _ _ hs,
          blockDiagonal'_apply_ne _ _ _ (show (⟨s, t⟩ : Σ s, T s) ≠ ⟨s', t'⟩ by simp [hs])]
  exact e ▸ isomorphic_reindex _ _

/-- The tensor product distributes over a direct sum. -/
theorem isomorphic_sum_tensor (A : Kˣ) (L : WeightModule K μ) [DecidableEq μ] {S : Type*}
    [Fintype S] [DecidableEq S] {κ : S → Type*} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
    (M : ∀ s, WeightModule K (κ s)) :
    Isomorphic (WeightModule.sum fun s => L.tensor A (M s)) (L.tensor A (WeightModule.sum M)) := by
  let e : (Σ s, μ × κ s) ≃ μ × (Σ s, κ s) :=
    { toFun := fun x => (x.2.1, ⟨x.1, x.2.2⟩)
      invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩ }
  have h : (WeightModule.sum fun s => L.tensor A (M s)).reindex e =
      L.tensor A (WeightModule.sum M) := by
    ext1
    · rfl
    all_goals
      ext ⟨a, s, i⟩ ⟨b, t, j⟩
      by_cases hs : s = t
      · subst hs
        simp [reindex, WeightModule.sum, WeightModule.tensor, e, weightPow, Matrix.one_apply,
          diagonal_apply]
      · simp [reindex, WeightModule.sum, WeightModule.tensor, e, weightPow,
          blockDiagonal'_apply_ne _ _ _ hs, hs, diagonal_apply, Matrix.one_apply]
  exact h ▸ isomorphic_reindex _ _

open Polynomial in
/-- A tensor power of the fundamental module is a sum of irreducible modules of dimensions `d s`,
one of them of the largest dimension, and the Chebyshev polynomials of these add up to a power. -/
theorem exists_isomorphic_tensorPower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) : ∀ m : ℕ,
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (d : S → ℕ),
      Isomorphic (WeightModule.sum fun s => irreducible A (d s)) (tensorPower A m) ∧
        (∃ s₀, d s₀ = m + 1 ∧ ∀ s, s ≠ s₀ → d s ≤ m) ∧
        (X ^ m : ℤ[X]) = ∑ s, Chebyshev.S ℤ ((d s : ℤ) - 1)
  | 0 => by
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 1,
      ⟨of fun _ _ => 1, of fun _ _ => 1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ⟨(), rfl, by simp⟩, by simp⟩
    · rintro w ⟨_, j⟩ _
      simp [tensorPower, WeightModule.sum, irreducible]
    · ext w ⟨_, j⟩
      simp [Matrix.mul_apply, tensorPower, WeightModule.sum, irreducible, Fintype.sum_sigma,
        Fin.fin_one_eq_zero j]
    · ext w ⟨_, j⟩
      simp [Matrix.mul_apply, tensorPower, WeightModule.sum, irreducible, Fintype.sum_sigma,
        Fin.fin_one_eq_zero j]
    · ext w w'
      obtain rfl := Subsingleton.elim w w'
      simp [Matrix.mul_apply]
    · ext ⟨_, i⟩ ⟨_, j⟩
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      simp [Matrix.mul_apply]
  | m + 1 => by
    obtain ⟨S, hS, hS', d, hiso, ⟨s₀, h₀, h₁⟩, hX⟩ := exists_isomorphic_tensorPower hA m
    refine ⟨Σ _ : S, Bool, inferInstance, inferInstance, fun x => fusionDim (d x.1) x.2, ?_,
      ⟨⟨s₀, true⟩, by simp [fusionDim, h₀], ?_⟩, ?_⟩
    · exact (isomorphic_sum_sigma (T := fun _ : S => Bool)
        fun x => irreducible A (fusionDim (d x.1) x.2)).trans
        ((Isomorphic.sum fun s => isomorphic_fusion hA (d s)).trans
          ((isomorphic_sum_tensor A fundamental _).trans
            ((hiso.tensor_left A fundamental).trans (isomorphic_reindex (consWord m) _))))
    · rintro ⟨s, k⟩ hk
      by_cases hs : s = s₀
      · subst hs
        cases k
        · simp [fusionDim, h₀]
        · exact absurd rfl hk
      · have := h₁ s hs
        cases k <;> simp only [fusionDim, Bool.false_eq_true, if_false, if_true] <;>
          (try split_ifs) <;> omega
    · rw [pow_succ', hX, Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_bool]
      rcases Nat.eq_zero_or_pos (d s) with h | h
      · simp [fusionDim, h]
      · have h2 := Chebyshev.S_add_two ℤ ((d s : ℤ) - 2)
        rw [show (d s : ℤ) - 2 + 2 = (d s : ℤ) by ring,
          show (d s : ℤ) - 2 + 1 = (d s : ℤ) - 1 by ring] at h2
        simp only [fusionDim, if_true, Bool.false_eq_true, if_false, if_neg h.ne',
          Nat.cast_sub h, Nat.cast_one, Nat.cast_add]
        rw [show (d s : ℤ) + 1 - 1 = d s by ring, h2,
          show (d s : ℤ) - 1 - 1 = (d s : ℤ) - 2 by ring]
        ring

end Canon.QHolonomicity.WeightModule

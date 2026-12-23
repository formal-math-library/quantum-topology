/-
Seifert matrices with isometric forms are related by congruences and enlargements.
-/
import Canon.Lemmas.SEquivalence.Descent
import Canon.Lemmas.SEquivalence.Pairing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# From an isometry to a rational congruence

For a nonsingular Seifert matrix `W` every representative becomes constant, modulo the relations,
after multiplication by a power of `det W`, and also after a power of `z (1 - z)` for `z = W S⁻¹`,
which stands for the inverse of `1 - T`.  A constant that is a relation vanishes.  So an isometry
is a rational congruence of the matrices for which the lattice condition of the descent holds.

* `Matrix.eq_of_seifertRel_mul_eq`: the constant and linear relations.
* `Matrix.IsSEquivClosed.rel_of_hasSeifertIsometry`: isometric forms give related matrices.
-/

open LaurentPolynomial

namespace Matrix

variable {ι κ μ : Type} [Fintype κ]

/-- A power of the variable shifts coefficients. -/
theorem coeff_T_mul (n k : ℤ) (f : ℤ[T;T⁻¹]) : (T n * f).coeff k = f.coeff (k - n) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]
  | C_mul_T m a =>
    rw [mul_left_comm, ← T_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr (by omega) rfl rfl

/-- A constant factor scales coefficients. -/
theorem coeff_C_mul (a : ℤ) (f : ℤ[T;T⁻¹]) (k : ℤ) : (C a * f).coeff k = a * f.coeff k := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T m b =>
    rw [← mul_assoc, ← map_mul, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite, mul_zero]

/-- **A linear combination of relations.**  If `T A + B` consists of relations of a nonsingular
Seifert matrix, then `A = W Z` and `B = -Wᵀ Z` for a constant `Z`. -/
theorem eq_of_seifertRel_mul_eq [DecidableEq κ] {W : Matrix κ κ ℤ} (hW : W.det ≠ 0) [Fintype ι]
    {A B : Matrix κ ι ℤ} {Z : Matrix κ ι ℤ[T;T⁻¹]}
    (h : seifertRel W * Z = (T 1 : ℤ[T;T⁻¹]) • A.map C + B.map C) :
    ∃ Z₀, A = W * Z₀ ∧ B = -(W.transpose * Z₀) := by
  set co : ℤ → Matrix κ ι ℤ := fun k => of fun i j => (Z i j).coeff k with hco
  have heq : ∀ k : ℤ, W * co (k - 1) - W.transpose * co k =
      (if k = 1 then A else 0) + if k = 0 then B else 0 := by
    intro k
    ext i j
    have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff k) (congrFun (congrFun h i) j)
    simp only [mul_apply, seifertRel_apply, sub_mul, mul_assoc, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      coeff_T_mul, coeff_C_mul, add_apply, smul_apply, smul_eq_mul, map_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, C_apply, sub_eq_zero,
      Finset.sum_sub_distrib] at h'
    simp only [sub_apply, mul_apply, transpose_apply, hco, of_apply, add_apply]
    rw [h']
    by_cases h1 : k = 1 <;> by_cases h0 : k = 0 <;> simp [h1, h0]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k : ℤ, N < k.natAbs → co k = 0 := by
    refine ⟨∑ i, ∑ j, ∑ l ∈ (Z i j).coeff.support, l.natAbs, fun k hk => ?_⟩
    ext i j
    by_contra hne
    have h1 : k.natAbs ≤ ∑ l ∈ (Z i j).coeff.support, l.natAbs :=
      Finset.single_le_sum (fun l _ => Nat.zero_le l.natAbs) (Finsupp.mem_support_iff.2 hne)
    have h2 := h1.trans (Finset.single_le_sum (f := fun j =>
      ∑ l ∈ (Z i j).coeff.support, l.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have h3 := h2.trans (Finset.single_le_sum (f := fun i =>
      ∑ j, ∑ l ∈ (Z i j).coeff.support, l.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega
  have hcancel : ∀ (U : Matrix κ κ ℤ) (M : Matrix κ ι ℤ), U.det ≠ 0 → U * M = 0 → M = 0 := by
    intro U M hU hM
    have := congrArg (U.adjugate * ·) hM
    simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_zero] at this
    exact (smul_eq_zero.1 this).resolve_left hU
  have hpos : ∀ d : ℕ, ∀ k : ℤ, 1 ≤ k → (N : ℤ) < k + d → co k = 0 := by
    intro d
    induction d with
    | zero => exact fun k _ hk => hN k (by omega)
    | succ d ih =>
      intro k hk hkd
      have h1 := heq (k + 1)
      rw [add_sub_cancel_right, ih (k + 1) (by omega) (by omega), if_neg (by omega),
        if_neg (by omega), Matrix.mul_zero, sub_zero, add_zero] at h1
      exact hcancel _ _ hW h1
  have hneg : ∀ d : ℕ, ∀ k : ℤ, k ≤ -1 → (N : ℤ) < -k + d → co k = 0 := by
    intro d
    induction d with
    | zero => exact fun k _ hk => hN k (by omega)
    | succ d ih =>
      intro k hk hkd
      have h1 := heq k
      rw [ih (k - 1) (by omega) (by omega), if_neg (by omega),
        if_neg (by omega), Matrix.mul_zero, zero_sub, add_zero, neg_eq_zero] at h1
      exact hcancel _ _ (by rwa [det_transpose]) h1
  refine ⟨co 0, ?_, ?_⟩
  · have h1 := heq 1
    simpa [hpos (N + 1) 1 le_rfl (by omega)] using h1.symm
  · have h1 := heq 0
    simpa [hneg (N + 1) (-1) le_rfl (by omega)] using h1.symm

/-- A constant relation of a nonsingular Seifert matrix vanishes. -/
theorem eq_zero_of_seifertRel_mul_eq [DecidableEq κ] {W : Matrix κ κ ℤ} (hW : W.det ≠ 0)
    [Fintype ι] {B : Matrix κ ι ℤ} {Z : Matrix κ ι ℤ[T;T⁻¹]}
    (h : seifertRel W * Z = B.map C) : B = 0 := by
  obtain ⟨Z₀, hA, hB⟩ := eq_of_seifertRel_mul_eq hW (A := 0) (B := B) (Z := Z) (by simpa using h)
  have h0 : Z₀ = 0 := by
    have := congrArg (W.adjugate * ·) hA.symm
    simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_zero] at this
    exact (smul_eq_zero.1 this).resolve_left hW
  simpa [h0] using hB

variable [DecidableEq κ]

/-- A matrix that passes the relations does so with all its powers. -/
theorem map_pow_mul_seifertRel {W A A' : Matrix κ κ ℤ}
    (hA : A.map C * seifertRel W = seifertRel W * A'.map C) (j : ℕ) :
    (A ^ j).map C * seifertRel W = seifertRel W * (A' ^ j).map C := by
  induction j with
  | zero => simp [Matrix.map_one _ (map_zero (C : ℤ →+* ℤ[T;T⁻¹])) (map_one _)]
  | succ j ih =>
    rw [pow_succ, pow_succ, Matrix.map_mul (L := A ^ j), Matrix.map_mul (L := A' ^ j),
      Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- If both translates of `A` are constant modulo the relations, powers of `A` make every
representative constant. -/
theorem exists_pow_mul_eq_constant [Fintype ι] [DecidableEq ι] {W : Matrix κ κ ℤ}
    (A A' : Matrix κ κ ℤ) (hA : A.map C * seifertRel W = seifertRel W * A'.map C)
    (hT : ∀ e : ℤ, e = 1 ∨ e = -1 → ∃ (D : Matrix κ κ ℤ) (Y : Matrix κ κ ℤ[T;T⁻¹]),
      (T e : ℤ[T;T⁻¹]) • A.map C = D.map C + seifertRel W * Y)
    (X : Matrix κ ι ℤ[T;T⁻¹]) :
    ∃ N : ℕ, ∀ M, N ≤ M → ∃ (D : Matrix κ ι ℤ) (Y : Matrix κ ι ℤ[T;T⁻¹]),
      (A ^ M).map C * X = D.map C + seifertRel W * Y := by
  have hmon : ∀ k : ℤ, ∃ (N : ℕ) (D : Matrix κ κ ℤ) (Y : Matrix κ κ ℤ[T;T⁻¹]),
      (T k : ℤ[T;T⁻¹]) • (A ^ N).map C = D.map C + seifertRel W * Y := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      exact ⟨0, 1, 0, by simp [Matrix.map_one _ (map_zero (C : ℤ →+* ℤ[T;T⁻¹])) (map_one _)]⟩
    | succ i ih =>
      obtain ⟨N, D, Y, hD⟩ := ih
      obtain ⟨D₁, Y₁, h₁⟩ := hT 1 (Or.inl rfl)
      refine ⟨N + 1, D₁ * D, Y₁ * D.map C + (T 1 : ℤ[T;T⁻¹]) • (A'.map C * Y), ?_⟩
      rw [pow_succ', Matrix.map_mul, show ((i : ℤ) + 1) = 1 + i by ring, T_add, mul_smul,
        ← Matrix.mul_smul, hD, Matrix.mul_add, smul_add, ← Matrix.smul_mul, h₁, Matrix.add_mul,
        Matrix.map_mul, ← Matrix.mul_assoc (A.map C), hA, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_assoc, Matrix.mul_assoc, add_assoc]
    | pred i ih =>
      obtain ⟨N, D, Y, hD⟩ := ih
      obtain ⟨D₁, Y₁, h₁⟩ := hT (-1) (Or.inr rfl)
      refine ⟨N + 1, D₁ * D, Y₁ * D.map C + (T (-1) : ℤ[T;T⁻¹]) • (A'.map C * Y), ?_⟩
      rw [pow_succ', Matrix.map_mul, show (-(i : ℤ) - 1) = -1 + -i by ring, T_add, mul_smul,
        ← Matrix.mul_smul, hD, Matrix.mul_add, smul_add, ← Matrix.smul_mul, h₁, Matrix.add_mul,
        Matrix.map_mul, ← Matrix.mul_assoc (A.map C), hA, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_assoc, Matrix.mul_assoc, add_assoc]
  have hraise : ∀ (X : Matrix κ ι ℤ[T;T⁻¹]) (N : ℕ) (D : Matrix κ ι ℤ)
      (Y : Matrix κ ι ℤ[T;T⁻¹]), (A ^ N).map C * X = D.map C + seifertRel W * Y →
      ∀ M, N ≤ M → ∃ (D : Matrix κ ι ℤ) (Y : Matrix κ ι ℤ[T;T⁻¹]),
        (A ^ M).map C * X = D.map C + seifertRel W * Y := by
    intro X N D Y hD M hM
    obtain ⟨j, rfl⟩ : ∃ j, M = j + N := ⟨M - N, by omega⟩
    exact ⟨A ^ j * D, (A' ^ j).map C * Y, by
      rw [pow_add, Matrix.map_mul, Matrix.mul_assoc, hD, Matrix.mul_add, ← Matrix.mul_assoc,
        map_pow_mul_seifertRel hA,
        Matrix.mul_assoc, ← Matrix.map_mul]⟩
  -- representatives with this property form an additive submonoid
  let good : Matrix κ ι ℤ[T;T⁻¹] → Prop := fun X =>
    ∃ N : ℕ, ∀ M, N ≤ M → ∃ (D : Matrix κ ι ℤ) (Y : Matrix κ ι ℤ[T;T⁻¹]),
      (A ^ M).map C * X = D.map C + seifertRel W * Y
  have hzero : good 0 := ⟨0, fun M _ => ⟨0, 0, by simp⟩⟩
  have hadd : ∀ X X', good X → good X' → good (X + X') := by
    rintro X X' ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun M hM => ?_⟩
    obtain ⟨D, Y, hD⟩ := hN M (le_trans (le_max_left _ _) hM)
    obtain ⟨D', Y', hD'⟩ := hN' M (le_trans (le_max_right _ _) hM)
    exact ⟨D + D', Y + Y', by
      rw [Matrix.mul_add, hD, hD', Matrix.mul_add, Matrix.map_add _ (map_add _)]
      abel⟩
  rw [matrix_eq_sum_single X]
  refine Finset.sum_induction _ good hadd hzero fun i _ =>
    Finset.sum_induction _ good hadd hzero fun j _ => ?_
  induction X i j using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [single_add]
    exact hadd _ _ hp hq
  | C_mul_T n a =>
    obtain ⟨N, D, Y, hD⟩ := hmon n
    have hs : (single i j (C a * T n) : Matrix κ ι ℤ[T;T⁻¹]) =
        (T n : ℤ[T;T⁻¹]) • (single i j a).map C := by
      rw [map_single, smul_single, smul_eq_mul, mul_comm]
    refine ⟨N, hraise _ N (D * single i j a) (Y * (single i j a).map C) ?_⟩
    rw [hs, Matrix.mul_smul, ← Matrix.smul_mul, hD, Matrix.add_mul, Matrix.map_mul,
      Matrix.mul_assoc]

/-- The power of `det W` that makes a representative constant. -/
theorem exists_smul_eq_constant [Fintype ι] [DecidableEq ι] {W : Matrix κ κ ℤ} (hW : W.det ≠ 0)
    (X : Matrix κ ι ℤ[T;T⁻¹]) : ∃ (n : ℤ) (D : Matrix κ ι ℤ) (Y : Matrix κ ι ℤ[T;T⁻¹]),
      n ≠ 0 ∧ (C n : ℤ[T;T⁻¹]) • X = D.map C + seifertRel W * Y := by
  have hsmul : ∀ c : ℤ, (c • (1 : Matrix κ κ ℤ)).map C = (C c : ℤ[T;T⁻¹]) • 1 := by
    intro c
    rw [map_smul_of_mul (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
  have hWa : ∀ U : Matrix κ κ ℤ, U.map C * U.adjugate.map C =
      (C U.det : ℤ[T;T⁻¹]) • (1 : Matrix κ κ ℤ[T;T⁻¹]) := by
    intro U
    rw [← Matrix.map_mul, mul_adjugate, hsmul]
  obtain ⟨N, hN⟩ := exists_pow_mul_eq_constant (W := W) (W.det • (1 : Matrix κ κ ℤ))
    (W.det • (1 : Matrix κ κ ℤ))
    (by rw [hsmul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]) (by
      rintro e (rfl | rfl)
      · refine ⟨W.transpose * W.adjugate, W.adjugate.map C, ?_⟩
        rw [hsmul, ← hWa, seifertRel, Matrix.sub_mul, Matrix.smul_mul, Matrix.map_mul,
          add_sub_cancel]
      · refine ⟨W * W.transpose.adjugate, -(T (-1) : ℤ[T;T⁻¹]) • W.transpose.adjugate.map C, ?_⟩
        have h : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
        rw [hsmul, ← det_transpose W, ← hWa, seifertRel, neg_smul, Matrix.mul_neg,
          Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, smul_sub, smul_smul, h, one_smul,
          Matrix.map_mul]
        abel) X
  obtain ⟨D, Y, hD⟩ := hN N le_rfl
  refine ⟨W.det ^ N, D, Y, pow_ne_zero _ hW, ?_⟩
  rw [← hD, smul_pow, one_pow, hsmul, Matrix.smul_mul, Matrix.one_mul]

/-- Powers of `z (1 - z)` for `z = W S⁻¹` make representatives constant. -/
theorem exists_pow_mul_seifertInv_eq_constant [Fintype ι] [DecidableEq ι] {W Wi : Matrix κ κ ℤ}
    (hWi : (W - W.transpose) * Wi = 1) (X : Matrix κ ι ℤ[T;T⁻¹]) :
    ∃ (N : ℕ) (D : Matrix κ ι ℤ) (Y : Matrix κ ι ℤ[T;T⁻¹]),
      ((W * Wi * (1 - W * Wi)) ^ N).map C * X = D.map C + seifertRel W * Y ∧
      ((W * Wi * (1 - W * Wi)) ^ N).map C * seifertRel W =
        seifertRel W * ((Wi * W * (1 - Wi * W)) ^ N).map C := by
  set c : ℤ →+* ℤ[T;T⁻¹] := C
  have hWi' : Wi * (W - W.transpose) = 1 := mul_eq_one_comm.1 hWi
  have h₁ : W * Wi * W.transpose = W * Wi * W - W := by
    have h := congrArg (W * ·) hWi'
    rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc] at h
    exact (sub_sub_self _ _).symm.trans (congrArg (W * Wi * W - ·) h)
  have h₂ : W.transpose * Wi * W = W * Wi * W - W := by
    have h := congrArg (· * W) hWi
    rw [Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul] at h
    exact (sub_sub_self _ _).symm.trans (congrArg (W * Wi * W - ·) h)
  -- `z` passes the relations, and `(T - 1) z + 1` is one
  have hz : (W * Wi).map c * seifertRel W = seifertRel W * (Wi * W).map c := by
    rw [seifertRel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.mul_assoc W, ← Matrix.mul_assoc W.transpose, h₁, h₂]
  have hinv : (T 1 : ℤ[T;T⁻¹]) • (W * Wi).map c =
      (W * Wi).map c - 1 + seifertRel W * Wi.map c := by
    have h : (W * Wi).map c - (1 : Matrix κ κ ℤ[T;T⁻¹]) = (W.transpose * Wi).map c := by
      rw [← Matrix.map_one c (map_zero c) (map_one c), ← Matrix.map_sub _ (map_sub c), ← hWi,
        Matrix.sub_mul, sub_sub_cancel]
    rw [h, seifertRel, Matrix.sub_mul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul,
      add_sub_cancel]
  have hone : (1 - W * Wi).map c = 1 - (W * Wi).map c := by
    rw [Matrix.map_sub _ (map_sub c), Matrix.map_one c (map_zero c) (map_one c)]
  have hone' : (1 - Wi * W).map c = 1 - (Wi * W).map c := by
    rw [Matrix.map_sub _ (map_sub c), Matrix.map_one c (map_zero c) (map_one c)]
  have hz' : (1 - W * Wi).map c * seifertRel W = seifertRel W * (1 - Wi * W).map c := by
    rw [hone, hone', Matrix.sub_mul, Matrix.mul_sub, hz, Matrix.one_mul, Matrix.mul_one]
  have hA : (W * Wi * (1 - W * Wi)).map c * seifertRel W =
      seifertRel W * (Wi * W * (1 - Wi * W)).map c := by
    rw [Matrix.map_mul (L := W * Wi), Matrix.map_mul (L := Wi * W), Matrix.mul_assoc, hz',
      ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
  have hcomm : W * Wi * (1 - W * Wi) = (1 - W * Wi) * (W * Wi) := by noncomm_ring
  obtain ⟨N, hN⟩ := exists_pow_mul_eq_constant _ _ hA (by
    rintro e (rfl | rfl)
    · refine ⟨-((1 - W * Wi) * (1 - W * Wi)), (1 - Wi * W).map c * Wi.map c, ?_⟩
      rw [hcomm, Matrix.map_mul (L := 1 - W * Wi), ← Matrix.mul_smul, hinv, Matrix.mul_add,
        ← Matrix.mul_assoc _ (seifertRel W), hz', Matrix.mul_assoc,
        Matrix.map_neg _ (map_neg c), Matrix.map_mul (L := 1 - W * Wi), ← Matrix.mul_neg,
        show -(1 - W * Wi).map c = (W * Wi).map c - 1 by rw [hone, neg_sub]]
    · refine ⟨-(W * Wi * (W * Wi)), (T (-1) : ℤ[T;T⁻¹]) • (Wi.map c * (W * Wi).map c), ?_⟩
      have h : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
      have h1 : (1 - W * Wi).map c =
          seifertRel W * Wi.map c - (T 1 : ℤ[T;T⁻¹]) • (W * Wi).map c := by
        rw [hone, hinv]
        abel
      rw [hcomm, Matrix.map_mul (L := 1 - W * Wi), h1, Matrix.sub_mul, smul_sub, Matrix.smul_mul,
        smul_smul, h, one_smul, Matrix.map_neg _ (map_neg c), Matrix.map_mul (L := W * Wi),
        Matrix.mul_smul, ← Matrix.mul_assoc (seifertRel W)]
      abel) X
  obtain ⟨D, Y, hD⟩ := hN N le_rfl
  exact ⟨N, D, Y, hD, map_pow_mul_seifertRel hA N⟩

section

variable {K : Type} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K]
  [Fintype ι] [DecidableEq ι]

omit [IsFractionRing ℤ[T;T⁻¹] K] [Fintype κ] [DecidableEq κ] in
/-- The form of multiples of representatives. -/
theorem seifertFormPairing_smul (V : Matrix ι ι ℤ) (r s : ℤ[T;T⁻¹])
    (X : Matrix ι κ ℤ[T;T⁻¹]) (Y : Matrix ι μ ℤ[T;T⁻¹]) :
    seifertFormPairing K V (r • X) (s • Y) =
      (algebraMap _ K r * algebraMap _ K (invert s)) • seifertFormPairing K V X Y := by
  rw [seifertFormPairing, seifertFormPairing, map_smul_of_mul (map_mul invert),
    map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)),
    map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)), transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

namespace IsSEquivClosed

variable {R : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop}
  (hR : IsSEquivClosed R)

include hR in
/-- **Nonsingular matrices with isometric forms are related.** -/
theorem rel_of_hasSeifertIsometry_of_det_ne_zero {V Si : Matrix ι ι ℤ} {W Wi : Matrix κ κ ℤ}
    (hSi : (V - V.transpose) * Si = 1) (hWi : (W - W.transpose) * Wi = 1) (hV : V.det ≠ 0)
    (hW : W.det ≠ 0) (h : HasSeifertIsometry K V W) : R V W := by
  obtain ⟨X, X', ⟨A, hA⟩, -, ⟨E, hE⟩, -, U, hU⟩ := h
  have hVu : IsUnit (V - V.transpose).det :=
    IsUnit.of_mul_eq_one _ (by rw [← det_mul, hSi, det_one])
  have hWu : IsUnit (W - W.transpose).det :=
    IsUnit.of_mul_eq_one _ (by rw [← det_mul, hWi, det_one])
  obtain ⟨n, G₀, Y, hn, hG⟩ := exists_smul_eq_constant hW X
  obtain ⟨m, H, Y', hm, hH⟩ := exists_smul_eq_constant hV X'
  set c : ℤ →+* ℤ[T;T⁻¹] := C
  -- the matrix is rationally onto
  have hsurj : G₀ * H = (n * m) • (1 : Matrix κ κ ℤ) := by
    have h1 : ((c n : ℤ[T;T⁻¹]) * c m) • (1 + seifertRel W * E) =
        (G₀ * H).map c + seifertRel W * (Y * H.map c + (c n : ℤ[T;T⁻¹]) • (A * Y')) := by
      rw [← hE, mul_smul, ← Matrix.mul_smul, hH, Matrix.mul_add, smul_add, ← Matrix.smul_mul,
        hG, Matrix.add_mul, Matrix.map_mul, ← Matrix.mul_assoc X, hA, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, add_assoc]
    refine sub_eq_zero.1 (eq_zero_of_seifertRel_mul_eq hW
      (Z := ((c n : ℤ[T;T⁻¹]) * c m) • E - (Y * H.map c + (c n : ℤ[T;T⁻¹]) • (A * Y'))) ?_)
    rw [Matrix.map_sub _ (map_sub c), map_smul_of_mul (map_mul c),
      Matrix.map_one c (map_zero c) (map_one c), Matrix.mul_sub, Matrix.mul_smul, map_mul]
    rw [smul_add] at h1
    linear_combination (norm := abel) h1
  -- it respects the relations
  obtain ⟨Z, hGV, hGV'⟩ : ∃ Z, G₀ * V = W * Z ∧ G₀ * V.transpose = W.transpose * Z := by
    have h1 : seifertRel W * ((c n : ℤ[T;T⁻¹]) • A - Y * seifertRel V) =
        (T 1 : ℤ[T;T⁻¹]) • (G₀ * V).map c + (-(G₀ * V.transpose)).map c := by
      rw [Matrix.mul_sub, Matrix.mul_smul, ← hA, ← Matrix.smul_mul, hG, ← Matrix.mul_assoc,
        Matrix.add_mul, add_sub_cancel_right, seifertRel, Matrix.mul_sub, Matrix.mul_smul,
        ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_neg _ (map_neg c), sub_eq_add_neg]
    obtain ⟨Z, h2, h3⟩ := eq_of_seifertRel_mul_eq hW h1
    exact ⟨Z, h2, neg_inj.1 h3⟩
  -- it respects the forms
  have hGZ : G₀.transpose * Z = (n * n) • (1 : Matrix ι ι ℤ) := by
    have hn2 : seifertFormPairing K W ((c n : ℤ[T;T⁻¹]) • X) ((c n : ℤ[T;T⁻¹]) • X) =
        (algebraMap ℤ[T;T⁻¹] K (c n) * algebraMap ℤ[T;T⁻¹] K (c n)) •
          seifertFormPairing K W X X := by
      rw [seifertFormPairing_smul, invert_C]
    have hi : ∃ U' : Matrix ι ι ℤ[T;T⁻¹],
        (algebraMap ℤ[T;T⁻¹] K (c n) * algebraMap ℤ[T;T⁻¹] K (c n)) • seifertFormPairing K V 1 1 -
        seifertFormPairing K W (G₀.map c) (G₀.map c) = U'.map (algebraMap ℤ[T;T⁻¹] K) := by
      refine ⟨(c n * c n : ℤ[T;T⁻¹]) • U + (-(1 - T 1 : ℤ[T;T⁻¹]) •
        (Y.transpose * ((c n : ℤ[T;T⁻¹]) • X).map invert) +
          ((1 - T 1) * T (-1) : ℤ[T;T⁻¹]) • ((G₀.map c).transpose * Y.map invert)), ?_⟩
      rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
        map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)), map_mul, ← hU, smul_sub, ← hn2,
        ← seifertFormPairing_rel_left hWu Y, ← seifertFormPairing_rel_right hWu (G₀.map c)]
      nth_rewrite 1 [hG]
      rw [seifertFormPairing_add_left]
      nth_rewrite 1 [hG]
      rw [seifertFormPairing_add_right]
      abel
    obtain ⟨U', hU'⟩ := hi
    have hform : (G₀.map c).map (algebraMap ℤ[T;T⁻¹] K) * seifertForm K V =
        seifertForm K W * (Z.map c).map (algebraMap ℤ[T;T⁻¹] K) := by
      rw [seifertForm_eq, seifertForm_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, hGV, hGV']
    have hGbar : ((G₀.map c).map invert).map (algebraMap ℤ[T;T⁻¹] K) =
        (G₀.map c).map (algebraMap ℤ[T;T⁻¹] K) :=
      Matrix.ext fun i j => by simp [c]
    have h1 : ((1 - T 1 : ℤ[T;T⁻¹]) • ((n * n) • (1 : Matrix ι ι ℤ) - G₀.transpose * Z).map c).map
        (algebraMap ℤ[T;T⁻¹] K) =
          (U' * -(seifertRel V).transpose).map (algebraMap ℤ[T;T⁻¹] K) := by
      have h2 := congrArg (· * seifertForm K V) hU'
      simp only [seifertFormPairing, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.map_one _ (map_zero invert) (map_one invert),
        Matrix.map_one _ (map_zero (algebraMap ℤ[T;T⁻¹] K)) (map_one (algebraMap ℤ[T;T⁻¹] K)),
        transpose_one, Matrix.one_mul, Matrix.mul_one,
        nonsing_inv_mul _ (isUnit_det_seifertForm K hVu), hGbar, Matrix.mul_assoc, hform,
        nonsing_inv_mul_cancel_left _ _ (isUnit_det_seifertForm K hWu)] at h2
      rw [smul_smul, mul_comm _ (algebraMap ℤ[T;T⁻¹] K (1 - T 1))] at h2
      rw [map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)), Matrix.map_sub _ (map_sub c),
        Matrix.map_sub _ (map_sub (algebraMap ℤ[T;T⁻¹] K)), map_smul_of_mul (map_mul c),
        map_smul_of_mul (map_mul (algebraMap ℤ[T;T⁻¹] K)),
        Matrix.map_one c (map_zero c) (map_one c),
        Matrix.map_one _ (map_zero (algebraMap ℤ[T;T⁻¹] K))
          (map_one (algebraMap ℤ[T;T⁻¹] K)), smul_sub, smul_smul]
      simp only [Matrix.map_mul, Matrix.map_neg _ (map_neg (algebraMap ℤ[T;T⁻¹] K)),
        transpose_map, map_mul]
      exact h2.trans (by rw [seifertForm])
    have h2 := Matrix.map_injective (IsFractionRing.injective ℤ[T;T⁻¹] K) h1
    have h3 : seifertRel V * U'.transpose =
        (T 1 : ℤ[T;T⁻¹]) • ((n * n) • (1 : Matrix ι ι ℤ) - G₀.transpose * Z).transpose.map c +
          (-((n * n) • (1 : Matrix ι ι ℤ) - G₀.transpose * Z).transpose).map c := by
      have h4 := congrArg Matrix.transpose h2
      rw [transpose_smul, Matrix.mul_neg, transpose_neg, transpose_mul, transpose_transpose,
        ← transpose_map, sub_smul, one_smul] at h4
      rw [Matrix.map_neg _ (map_neg c), ← neg_neg (seifertRel V * _), ← h4]
      abel
    obtain ⟨Z₀, h5, h6⟩ := eq_of_seifertRel_mul_eq hV h3
    have h7 : Z₀ = 0 := by
      rw [← Matrix.one_mul Z₀, ← mul_eq_one_comm.1 hSi, Matrix.mul_assoc, Matrix.sub_mul,
        ← h5, ← neg_inj.1 h6, sub_self, Matrix.mul_zero]
    rw [h7, Matrix.mul_zero, transpose_eq_zero, sub_eq_zero] at h5
    exact h5.symm
  have hnm : n * m ≠ 0 := mul_ne_zero hn hm
  have hGG : Z * G₀.transpose = (n * n) • (1 : Matrix κ κ ℤ) := by
    have h1 : Z.transpose * G₀ = (n * n) • (1 : Matrix ι ι ℤ) := by
      rw [← transpose_transpose G₀, ← transpose_mul, hGZ, transpose_smul, transpose_one]
    have h2 : (n * m) • (G₀ * Z.transpose) = (n * m) • ((n * n) • (1 : Matrix κ κ ℤ)) := by
      calc (n * m) • (G₀ * Z.transpose) = G₀ * (Z.transpose * ((n * m) • (1 : Matrix κ κ ℤ))) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
        _ = G₀ * ((n * n) • H) := by
          rw [← hsurj, ← Matrix.mul_assoc Z.transpose, h1, Matrix.smul_mul, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_smul, hsurj, smul_comm]
    rw [← transpose_transpose Z, ← transpose_mul, smul_right_injective _ hnm h2, transpose_smul,
      transpose_one]
  -- the sizes agree
  have hsmul : ∀ {α β : Type} (a : ℤ) (M : Matrix α β ℤ),
      ratMat (a • M) = (a : ℚ) • ratMat M := fun a M => Matrix.ext fun i j => by simp [ratMat]
  obtain ⟨e⟩ : Nonempty (κ ≃ ι) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have hbij : Function.Bijective (toLin' (ratMat G₀)) := by
      refine ⟨fun x y hxy => ?_, fun y => ⟨(((n * m : ℤ) : ℚ)⁻¹ • ratMat H) *ᵥ y, ?_⟩⟩
      · have := congrArg (ratMat Z.transpose *ᵥ ·) hxy
        simp only [toLin'_apply, mulVec_mulVec, ← ratMat_mul] at this
        rw [← transpose_transpose G₀, ← transpose_mul, hGZ, transpose_smul, transpose_one, hsmul,
          ratMat_one, smul_mulVec, one_mulVec, smul_mulVec, one_mulVec] at this
        exact smul_right_injective _ (by exact_mod_cast mul_ne_zero hn hn) this
      · rw [toLin'_apply, mulVec_mulVec, Matrix.mul_smul, ← ratMat_mul, hsurj, hsmul, ratMat_one,
          smul_smul, inv_mul_cancel₀ (by exact_mod_cast hnm), one_smul, one_mulVec]
    simpa using (LinearEquiv.ofBijective _ hbij).finrank_eq.symm
  -- the lattice
  obtain ⟨N, D, Y₂, hD, hpass⟩ := exists_pow_mul_seifertInv_eq_constant hWi X
  have hlat : (W * Wi * (1 - W * Wi)) ^ N * G₀ = n • D := by
    refine sub_eq_zero.1 (eq_zero_of_seifertRel_mul_eq hW
      (Z := (c n : ℤ[T;T⁻¹]) • Y₂ - ((Wi * W * (1 - Wi * W)) ^ N).map c * Y) ?_)
    rw [Matrix.map_sub _ (map_sub c), Matrix.map_mul, map_smul_of_mul (map_mul c), Matrix.mul_sub,
      ← Matrix.mul_assoc, ← hpass, Matrix.mul_assoc, Matrix.mul_smul, eq_sub_of_add_eq' hD.symm,
      smul_sub, ← Matrix.mul_smul, hG, Matrix.mul_add]
    abel
  have htr : (Wi * W * (1 - Wi * W)).transpose = W * Wi * (1 - W * Wi) := by
    have hWiT : Wi.transpose = -Wi := by
      have h1 : (W - W.transpose) * -Wi.transpose = 1 := by
        have h2 := congrArg Matrix.transpose (mul_eq_one_comm.1 hWi)
        rw [transpose_mul, transpose_sub, transpose_transpose, transpose_one] at h2
        rw [Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, h2]
      rw [← neg_neg Wi.transpose, ← Matrix.one_mul (-Wi.transpose), ← mul_eq_one_comm.1 hWi,
        Matrix.mul_assoc, h1, Matrix.mul_one]
    have hz : (Wi * W).transpose = 1 - W * Wi := by
      rw [transpose_mul, hWiT, ← hWi, Matrix.sub_mul, Matrix.mul_neg, sub_right_comm, sub_self,
        zero_sub]
    rw [transpose_mul, transpose_sub, transpose_one, hz, sub_sub_cancel]
  -- reindex and descend
  set P : Matrix ι κ ℤ := (1 : Matrix ι ι ℤ).submatrix id e
  have hrel : R V (V.submatrix e e) := by
    have h := hR.congr V P ((1 : Matrix ι ι ℤ).submatrix e id)
      (by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id])
      (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
        submatrix_one_equiv])
    have hV' : P.transpose * V * P = V.submatrix e e := by
      ext i j
      simp [P, mul_apply, one_apply]
    rwa [hV'] at h
  refine hR.trans hrel (hR.rel_of_rat_congruent (Si := Si.submatrix e e) (Wi := Wi)
    (G := (((n : ℚ)⁻¹) • ratMat G₀).submatrix id e) ?_ hWi ?_ fun w => ⟨N, ?_⟩)
  · rw [transpose_submatrix, show V.submatrix e e - V.transpose.submatrix e e =
        (V - V.transpose).submatrix e e from rfl, submatrix_mul_equiv, hSi, submatrix_one_equiv]
  · rw [show ratMat (V.submatrix e e) = (ratMat V).submatrix e e from rfl, submatrix_mul_equiv,
      transpose_submatrix, submatrix_mul_equiv, submatrix_id_id, transpose_smul,
      ← ratMat_transpose, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← ratMat_mul,
      ← ratMat_mul, hGV, Matrix.mul_assoc W, hGG, Matrix.mul_smul, Matrix.mul_one, hsmul,
      smul_smul, smul_smul]
    rw [show (n : ℚ)⁻¹ * (n : ℚ)⁻¹ * ((n * n : ℤ) : ℚ) = 1 by
      push_cast
      field_simp, one_smul]
  · refine mem_integralPreimage.2 ⟨fun i => (D.transpose *ᵥ w) (e i), ?_⟩
    have hGt : ((n : ℚ)⁻¹ • ratMat G₀).transpose * ratMat ((Wi * W * (1 - Wi * W)) ^ N) =
        ratMat D.transpose := by
      rw [transpose_smul, ← ratMat_transpose, Matrix.smul_mul, ← ratMat_mul,
        ← transpose_transpose ((Wi * W * (1 - Wi * W)) ^ N), ← transpose_mul, transpose_pow, htr,
        hlat, transpose_smul, hsmul, smul_smul,
        inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), one_smul]
    rw [transpose_submatrix, ← ratMat_mulVec]
    funext i
    show ratVec (D.transpose *ᵥ w) (e i) = _
    rw [← ratMat_mulVec, ← hGt, ← mulVec_mulVec]
    rfl

include hR in
/-- **Admissible matrices with isometric forms are related.** -/
theorem rel_of_hasSeifertIsometry {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ}
    (hV : IsUnit (V - V.transpose).det) (hW : IsUnit (W - W.transpose).det)
    (h : HasSeifertIsometry K V W) : R V W := by
  classical
  have hI := isSEquivClosed_seifertIsometry (K := K)
  set I : ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι ι ℤ → Matrix κ κ ℤ → Prop :=
    fun ι κ _ _ V W => (IsUnit (V - V.transpose).det ↔ IsUnit (W - W.transpose).det) ∧
      (IsUnit (V - V.transpose).det → HasSeifertIsometry K V W)
  have hboth : IsSEquivClosed fun ι κ [Fintype ι] [Fintype κ] A B => R A B ∧ I A B :=
    { symm := fun h => ⟨hR.symm h.1, hI.symm h.2⟩
      trans := fun h h' => ⟨hR.trans h.1 h'.1, hI.trans h.2 h'.2⟩
      congr := fun A P Q h₁ h₂ => ⟨hR.congr A P Q h₁ h₂, hI.congr A P Q h₁ h₂⟩
      col := fun A ξ => ⟨hR.col A ξ, hI.col A ξ⟩
      row := fun A ξ => ⟨hR.row A ξ, hI.row A ξ⟩ }
  have hred : ∀ {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ),
      IsUnit (A - A.transpose).det → ∃ (k : ℕ) (A' Ai' : Matrix (Fin k) (Fin k) ℤ),
        (R A A' ∧ I A A') ∧ A'.det ≠ 0 ∧ (A' - A'.transpose) * Ai' = 1 := by
    intro α _ _ A hA
    set e := (Fintype.equivFin α).symm
    have hre := hboth.congr A ((1 : Matrix α α ℤ).submatrix id e)
      ((1 : Matrix α α ℤ).submatrix e id)
      (by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id])
      (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
        submatrix_one_equiv])
    obtain ⟨k, A', Ai', h₁, h₂, h₃⟩ := hboth.exists_det_ne_zero (A.submatrix e e)
      ((A - A.transpose)⁻¹.submatrix e e) (by
        rw [transpose_submatrix, show A.submatrix e e - A.transpose.submatrix e e =
            (A - A.transpose).submatrix e e from rfl, submatrix_mul_equiv, mul_nonsing_inv _ hA,
          submatrix_one_equiv])
    refine ⟨k, A', Ai', hboth.trans ?_ h₁, h₂, h₃⟩
    have hA' : ((1 : Matrix α α ℤ).submatrix id e).transpose * A *
        (1 : Matrix α α ℤ).submatrix id e = A.submatrix e e := by
      ext i j
      simp [mul_apply, one_apply]
    rwa [hA'] at hre
  obtain ⟨k, V', Vi', ⟨hV₁, hV₂⟩, hV₃, hV₄⟩ := hred V hV
  obtain ⟨l, W', Wi', ⟨hW₁, hW₂⟩, hW₃, hW₄⟩ := hred W hW
  have hVW : I V W := ⟨iff_of_true (by convert hV) (by convert hW), fun _ => by convert h⟩
  have h' : I V' W' := hI.trans (hI.trans (hI.symm hV₂) hVW) hW₂
  refine hR.trans hV₁ (hR.trans ?_ (hR.symm hW₁))
  refine hR.rel_of_hasSeifertIsometry_of_det_ne_zero hV₄ hW₄ hV₃ hW₃ (K := K) ?_
  convert h'.2 (IsUnit.of_mul_eq_one Vi'.det (by
    convert (det_mul _ _).symm.trans ((congrArg det hV₄).trans det_one)))

end IsSEquivClosed

end

end Matrix

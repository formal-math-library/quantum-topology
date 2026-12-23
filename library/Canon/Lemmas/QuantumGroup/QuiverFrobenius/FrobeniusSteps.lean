/-
Values at divided powers of products with powers of coefficients, and the iterated commutator step.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionCoeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Defs

/-!
# Powers of coefficients at divided powers

Along a family `h ν n` of elements with `Δ h ν n = ∑ u s t • h (l ν s t) s ⊗ h (r ν s t) t`, such as
`K_ν E^(n)`, the `m`-th power of a coefficient living in one degree lives in one degree.  A matrix
of convolution elements with values `1` in degree `0` and `Q` in degree `ℓ` conjugates matrices
through the divided powers of `M ↦ Q M - M Q`, in degrees divisible by `ℓ`.

* `QuantumGroup.QuiverFrobenius.IsDividedPowerFamily`: such a family.
* `QuantumGroup.QuiverFrobenius.IsDividedPowerFamily.formHom_pow_apply`: powers of a coefficient.
* `QuantumGroup.QuiverFrobenius.IsDividedPowerFamily.sandwich_eq_frobeniusStep`: values of `S M S'`.
* `QuantumGroup.QuiverFrobenius.IsDividedPowerFamily.eq_frobeniusStep_of_mul_eq`: values of `X` with
  `S X = M S`.
-/

noncomputable section

open Matrix WithConv Coalgebra Finset
open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {m n : Type*} [Fintype m]
  [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The map `M ↦ Q M - M Q'`. -/
def commStep (Q : Matrix m m k) (Q' : Matrix n n k) (M : Matrix m n A) : Matrix m n A :=
  Q.map (algebraMap k A) * M - M * Q'.map (algebraMap k A)

/-- The divided powers of `commStep`. -/
def dividedStep (Q : Matrix m m k) (Q' : Matrix n n k) (M : Matrix m n A) (j : ℕ) : Matrix m n A :=
  (j.factorial : k)⁻¹ • (commStep Q Q')^[j] M

/-- The value in degree `d` of a conjugation with step `Q`, `Q'` in degree `ℓ`. -/
def frobeniusStep (ℓ : ℕ) (Q : Matrix m m k) (Q' : Matrix n n k) (M : Matrix m n A) (d : ℕ) :
    Matrix m n A :=
  if ℓ ∣ d then dividedStep Q Q' M (d / ℓ) else 0

omit [DecidableEq m] [DecidableEq n] in
theorem map_commStep {B : Type*} [Ring B] [Algebra k B] (f : A →ₗ[k] B) (Q : Matrix m m k)
    (Q' : Matrix n n k) (M : Matrix m n A) :
    (commStep Q Q' M).map f = commStep Q Q' (M.map f) := by
  ext i j
  simp [commStep, Matrix.mul_apply, map_sum, ← Algebra.smul_def, ← Algebra.commutes]

omit [DecidableEq m] [DecidableEq n] in
theorem map_iterate_commStep {B : Type*} [Ring B] [Algebra k B] (f : A →ₗ[k] B)
    (Q : Matrix m m k) (Q' : Matrix n n k) (M : Matrix m n A) (j : ℕ) :
    ((commStep Q Q')^[j] M).map f = (commStep Q Q')^[j] (M.map f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_commStep, ih]

omit [DecidableEq m] [DecidableEq n] in
theorem map_dividedStep {B : Type*} [Ring B] [Algebra k B] (f : A →ₗ[k] B) (Q : Matrix m m k)
    (Q' : Matrix n n k) (M : Matrix m n A) (j : ℕ) :
    (dividedStep Q Q' M j).map f = dividedStep Q Q' (M.map f) j := by
  rw [dividedStep, dividedStep, ← map_iterate_commStep]
  ext a b
  simp

variable [CharZero k] {Q : Matrix m m k} {Q' : Matrix n n k}

omit [DecidableEq m] [DecidableEq n] [CharZero k] in
theorem dividedStep_zero (M : Matrix m n A) : dividedStep Q Q' M 0 = M := by simp [dividedStep]

omit [DecidableEq m] [DecidableEq n] [CharZero k] in
theorem dividedStep_one (M : Matrix m n A) :
    dividedStep Q Q' M 1 = Q.map (algebraMap k A) * M - M * Q'.map (algebraMap k A) := by
  simp [dividedStep, commStep]

omit [DecidableEq m] [DecidableEq n] [CharZero k] in
theorem iterate_commStep_two (hQ : Q * Q = 0) (hQ' : Q' * Q' = 0) (M : Matrix m n A) :
    (commStep Q Q')^[2] M =
      (-2 : k) • (Q.map (algebraMap k A) * M * Q'.map (algebraMap k A)) := by
  have h : Q.map (algebraMap k A) * Q.map (algebraMap k A) = 0 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_zero _ (map_zero _)]
  have h' : Q'.map (algebraMap k A) * Q'.map (algebraMap k A) = 0 := by
    rw [← Matrix.map_mul, hQ', Matrix.map_zero _ (map_zero _)]
  change commStep Q Q' (commStep Q Q' M) = _
  simp only [commStep, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  simp only [Matrix.mul_assoc, h', Matrix.mul_zero, neg_smul, two_smul]
  abel

omit [DecidableEq m] [DecidableEq n] in
theorem dividedStep_two (hQ : Q * Q = 0) (hQ' : Q' * Q' = 0) (M : Matrix m n A) :
    dividedStep Q Q' M 2 = -(Q.map (algebraMap k A) * M * Q'.map (algebraMap k A)) := by
  rw [dividedStep, iterate_commStep_two hQ hQ', smul_smul]
  norm_num [Nat.factorial]

omit [DecidableEq m] [DecidableEq n] [CharZero k] in
theorem dividedStep_eq_zero (hQ : Q * Q = 0) (hQ' : Q' * Q' = 0) (M : Matrix m n A) {j : ℕ}
    (hj : 3 ≤ j) : dividedStep Q Q' M j = 0 := by
  have h : Q.map (algebraMap k A) * Q.map (algebraMap k A) = 0 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_zero _ (map_zero _)]
  have h' : Q'.map (algebraMap k A) * Q'.map (algebraMap k A) = 0 := by
    rw [← Matrix.map_mul, hQ', Matrix.map_zero _ (map_zero _)]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h3 : (commStep Q Q')^[3] M = 0 := by
    change commStep Q Q' ((commStep Q Q')^[2] M) = 0
    rw [iterate_commStep_two hQ hQ', commStep, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ (Q'.map _) (Q'.map _), h']
    simp
  have h0 : ∀ i : ℕ, (commStep Q Q')^[i] (0 : Matrix m n A) = 0 := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]; simp [commStep]
  rw [dividedStep, add_comm 3 i, Function.iterate_add_apply, h3, h0, smul_zero]

variable {H : Type*} [Ring H] [Bialgebra k H] {ι : Type*}

/-- A family of elements indexed by degrees whose coproducts stay in the family. -/
structure IsDividedPowerFamily (ℓ : ℕ) (h : ι → ℕ → H) (u : ℕ → ℕ → k) (l r : ι → ℕ → ℕ → ι) :
    Prop where
  comul_eq : ∀ ν d, comul (R := k) (h ν d) =
    ∑ p ∈ antidiagonal d, (u p.1 p.2 • h (l ν p.1 p.2) p.1) ⊗ₜ h (r ν p.1 p.2) p.2
  counit_eq : ∀ ν d, counit (R := k) (h ν d) = if d = 0 then 1 else 0
  coeff_eq_one : ∀ s t, ℓ ∣ s ∨ ℓ ∣ t → u s t = 1
  left_zero : ∀ ν d, l ν d 0 = ν
  right_zero : ∀ ν d, r ν 0 d = ν

/-- A square matrix of the convolution algebra with value `1` in degree `0` and `Q` in degree
`ℓ`. -/
def HasStepValues (ℓ : ℕ) (h : ι → ℕ → H) (Q : Matrix m m k)
    (S : Matrix m m (WithConv (H →ₗ[k] A))) : Prop :=
  ∀ ν d i j, (S i j).ofConv (h ν d) =
    ((if d = 0 then (1 : Matrix m m k) else 0) + if d = ℓ then Q else 0) i j • (1 : A)

namespace IsDividedPowerFamily

variable {ℓ : ℕ} {h : ι → ℕ → H} {u : ℕ → ℕ → k} {l r : ι → ℕ → ℕ → ι}

omit [CharZero k] in
theorem mul_apply (hh : IsDividedPowerFamily ℓ h u l r) (φ ψ : WithConv (H →ₗ[k] A)) (ν : ι) (d : ℕ) :
    (φ * ψ).ofConv (h ν d) = ∑ p ∈ antidiagonal d,
      u p.1 p.2 • (φ.ofConv (h (l ν p.1 p.2) p.1) * ψ.ofConv (h (r ν p.1 p.2) p.2)) := by
  rw [LinearMap.convMul_apply, hh.comul_eq]
  simp [map_sum]

omit [CharZero k] in
/-- The powers of a coefficient that lives in degree `e` live in degree `m * e`. -/
theorem formHom_pow_apply (hh : IsDividedPowerFamily ℓ h u l r) (f : H →ₗ[k] k) (χ : ι → k) (e : ℕ)
    (hf : ∀ ν d, f (h ν d) = if d = e then χ ν else 0)
    (hχ : ∀ ν a, u e (a * e) * (χ (l ν e (a * e)) * χ (r ν e (a * e)) ^ a) = χ ν ^ (a + 1))
    (a : ℕ) (ν : ι) (d : ℕ) :
    ((formHom f : WithConv (H →ₗ[k] A)) ^ a).ofConv (h ν d) =
      (if d = a * e then χ ν ^ a else 0) • (1 : A) := by
  induction a generalizing ν d with
  | zero => simp [hh.counit_eq]
  | succ a ih =>
    rw [pow_succ', hh.mul_apply, Finset.sum_congr rfl fun p _ => show _ =
      (u p.1 p.2 * ((if p.1 = e then χ (l ν p.1 p.2) else 0) *
        if p.2 = a * e then χ (r ν p.1 p.2) ^ a else 0)) • (1 : A) by
      rw [formHom_apply, hf, ih, smul_mul_smul_comm, mul_one, smul_smul], ← Finset.sum_smul]
    congr 1
    by_cases hd : d = (a + 1) * e
    · subst hd
      rw [if_pos rfl, Finset.sum_eq_single (e, a * e)]
      · rw [if_pos rfl, if_pos rfl, hχ]
      · intro p _ hp
        by_cases h1 : p.1 = e
        · rw [if_neg fun h2 => hp (Prod.ext h1 h2)]; simp
        · rw [if_neg h1]; simp
      · intro hp
        exact absurd (mem_antidiagonal.mpr (by ring)) hp
    · rw [if_neg hd]
      refine Finset.sum_eq_zero fun p hp => ?_
      split_ifs with h1 h2
      · exact absurd (by rw [← mem_antidiagonal.mp hp, h1, h2]; ring) hd
      all_goals simp

omit [CharZero k] [Fintype n] [DecidableEq n] in
/-- Multiplying by a matrix with step values on the left. -/
theorem map_mul_eval_left (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0)
    {S : Matrix m m (WithConv (H →ₗ[k] A))} (hS : HasStepValues ℓ h Q S)
    (X : Matrix m n (WithConv (H →ₗ[k] A))) (ν : ι) (d : ℕ) :
    (S * X).map (fun φ => φ.ofConv (h ν d)) = X.map (fun φ => φ.ofConv (h ν d)) +
      if ℓ ≤ d then Q.map (algebraMap k A) *
        X.map (fun φ => φ.ofConv (h (r ν ℓ (d - ℓ)) (d - ℓ))) else 0 := by
  ext i j
  have e : ∀ a, (S i a * X a j).ofConv (h ν d) = (1 : Matrix m m k) i a • (X a j).ofConv (h ν d) +
      if ℓ ≤ d then Q i a • (X a j).ofConv (h (r ν ℓ (d - ℓ)) (d - ℓ)) else 0 := fun a => by
    rw [hh.mul_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have key : ∀ s ∈ range (d + 1), u s (d - s) • ((S i a).ofConv (h (l ν s (d - s)) s) *
        (X a j).ofConv (h (r ν s (d - s)) (d - s))) =
        (if s = 0 then (1 : Matrix m m k) i a • (X a j).ofConv (h ν d) else 0) +
          if s = ℓ then Q i a • (X a j).ofConv (h (r ν ℓ (d - ℓ)) (d - ℓ)) else 0 := fun s hs => by
      rw [hS, smul_one_mul, smul_smul]
      rcases eq_or_ne s 0 with rfl | h0
      · simp [hh.coeff_eq_one 0 d (.inl (dvd_zero ℓ)), hh.right_zero, Ne.symm hℓ]
      rcases eq_or_ne s ℓ with rfl | h1
      · simp [hh.coeff_eq_one s (d - s) (.inl dvd_rfl), hℓ]
      · simp [h0, h1]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  simp only [Matrix.map_apply, Matrix.mul_apply, ofConv_sum, LinearMap.sum_apply, e,
    Finset.sum_add_distrib, Matrix.add_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> simp [Matrix.mul_apply, Algebra.smul_def]

omit [CharZero k] [Fintype m] [DecidableEq m] in
/-- Multiplying by a matrix with step values on the right. -/
theorem map_mul_eval_right (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0)
    {S : Matrix n n (WithConv (H →ₗ[k] A))} (hS : HasStepValues ℓ h Q' S)
    (X : Matrix m n (WithConv (H →ₗ[k] A))) (ν : ι) (d : ℕ) :
    (X * S).map (fun φ => φ.ofConv (h ν d)) = X.map (fun φ => φ.ofConv (h ν d)) +
      if ℓ ≤ d then X.map (fun φ => φ.ofConv (h (l ν (d - ℓ) ℓ) (d - ℓ))) *
        Q'.map (algebraMap k A) else 0 := by
  ext i j
  have e : ∀ a, (X i a * S a j).ofConv (h ν d) = (1 : Matrix n n k) a j • (X i a).ofConv (h ν d) +
      if ℓ ≤ d then Q' a j • (X i a).ofConv (h (l ν (d - ℓ) ℓ) (d - ℓ)) else 0 := fun a => by
    rw [hh.mul_apply, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have key : ∀ s ∈ range (d + 1), u (d - s) s • ((X i a).ofConv (h (l ν (d - s) s) (d - s)) *
        (S a j).ofConv (h (r ν (d - s) s) s)) =
        (if s = 0 then (1 : Matrix n n k) a j • (X i a).ofConv (h ν d) else 0) +
          if s = ℓ then Q' a j • (X i a).ofConv (h (l ν (d - ℓ) ℓ) (d - ℓ)) else 0 := fun s hs => by
      rw [hS, mul_smul_one, smul_smul]
      rcases eq_or_ne s 0 with rfl | h0
      · simp [hh.coeff_eq_one d 0 (.inr (dvd_zero ℓ)), hh.left_zero, Ne.symm hℓ]
      rcases eq_or_ne s ℓ with rfl | h1
      · simp [hh.coeff_eq_one (d - s) s (.inr dvd_rfl), hℓ]
      · simp [h0, h1]
    simp only [Prod.swap_prod_mk]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  simp only [Matrix.map_apply, Matrix.mul_apply, ofConv_sum, LinearMap.sum_apply, e,
    Finset.sum_add_distrib, Matrix.add_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> simp [Matrix.mul_apply, Algebra.smul_def, Algebra.commutes]

omit [CharZero k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem map_constHom_eval (hh : IsDividedPowerFamily ℓ h u l r) (M : Matrix m n A) (ν : ι) (d : ℕ) :
    (M.map (constHom : A →ₐ[k] WithConv (H →ₗ[k] A))).map (fun φ => φ.ofConv (h ν d)) =
      if d = 0 then M else 0 := by
  ext i j
  split_ifs <;> simp_all [hh.counit_eq]

/-- The values of `S M S'`: the divided powers of the step in the degrees divisible by `ℓ`. -/
theorem sandwich_eq_frobeniusStep (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0)
    {S : Matrix m m (WithConv (H →ₗ[k] A))} {S' : Matrix n n (WithConv (H →ₗ[k] A))}
    (hS : HasStepValues ℓ h Q S) (hS' : HasStepValues ℓ h (-Q') S')
    (hQ : Q * Q = 0) (hQ' : Q' * Q' = 0) (M : Matrix m n A) (ν : ι) (d : ℕ) :
    ((S * (M.map constHom * S') : Matrix m n (WithConv (H →ₗ[k] A)))).map
      (fun φ => φ.ofConv (h ν d)) = frobeniusStep ℓ Q Q' M d := by
  simp only [hh.map_mul_eval_left hℓ hS, hh.map_mul_eval_right hℓ hS', hh.map_constHom_eval,
    Matrix.map_neg _ (map_neg (algebraMap k A)), frobeniusStep]
  rcases em (ℓ ∣ d) with ⟨j, rfl⟩ | hd
  · rw [if_pos (dvd_mul_right ℓ j), Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hℓ)]
    rcases j with _ | _ | _ | j
    · simp [dividedStep_zero, hℓ]
    · simp [dividedStep_one, hℓ, sub_eq_neg_add]
    · have h2 : ℓ * 2 - ℓ = ℓ := by omega
      simp [dividedStep_two hQ hQ', hℓ, h2, Matrix.mul_assoc, show ℓ ≤ ℓ * 2 by omega]
    · have h3 : ℓ * (j + 3) = ℓ * j + ℓ + ℓ + ℓ := by ring
      have h4 : ℓ * (j + 1 + 1 + 1) - ℓ ≠ 0 := by rw [h3]; omega
      have h5 : ℓ * (j + 1 + 1 + 1) - ℓ - ℓ ≠ 0 := by rw [h3]; omega
      simp [dividedStep_eq_zero hQ hQ' M (show 3 ≤ j + 1 + 1 + 1 by omega), hℓ, h4, h5]
  · rw [if_neg hd]
    have h0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero ℓ)
    rcases le_or_gt ℓ d with hle | hlt
    · have h1 : d - ℓ ≠ 0 := fun h1 => hd ⟨1, by omega⟩
      have h2 : d - ℓ - ℓ = 0 → ¬ℓ ≤ d - ℓ := fun h2 hle' => hd ⟨2, by omega⟩
      simp [h0, h1, hle]
      split_ifs with hle' h3
      · exact absurd hle' (h2 h3)
      all_goals simp
    · simp [h0, not_le.mpr hlt]

/-- The values of `X` with `S X = M S`: the divided powers of the step in the degrees divisible
by `ℓ`. -/
theorem eq_frobeniusStep_of_mul_eq {S : Matrix m m (WithConv (H →ₗ[k] A))}
    (hh : IsDividedPowerFamily ℓ h u l r) (hℓ : ℓ ≠ 0) (hS : HasStepValues ℓ h (-Q) S) (hQ : Q * Q = 0)
    {M : Matrix m m A} {X : Matrix m m (WithConv (H →ₗ[k] A))}
    (hX : S * X = M.map constHom * S) (ν : ι) (d : ℕ) :
    X.map (fun φ => φ.ofConv (h ν d)) = frobeniusStep ℓ Q Q M d := by
  induction d using Nat.strong_induction_on generalizing ν with
  | _ d ih =>
    have e := congrArg (fun Y : Matrix m m _ => Y.map fun φ => φ.ofConv (h ν d)) hX
    simp only [hh.map_mul_eval_left hℓ hS, hh.map_mul_eval_right hℓ hS, hh.map_constHom_eval,
      Matrix.map_neg _ (map_neg (algebraMap k A))] at e
    rw [eq_sub_of_add_eq e]
    rcases lt_or_ge d ℓ with hlt | hle
    · simp only [not_le.mpr hlt, if_false, add_zero, sub_zero, frobeniusStep]
      rcases eq_or_ne d 0 with rfl | h0
      · simp [dividedStep_zero]
      · rw [if_neg h0, if_neg fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hlt)]
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [if_pos (Nat.le_add_right ℓ b), if_pos (Nat.le_add_right ℓ b), Nat.add_sub_cancel_left,
        ih b (by omega), if_neg (by omega), zero_add, frobeniusStep, frobeniusStep]
      simp only [Nat.dvd_add_self_left]
      rcases em (ℓ ∣ b) with ⟨j, rfl⟩ | hd
      · rw [if_pos (dvd_mul_right ℓ j), if_pos (dvd_mul_right ℓ j),
          show ℓ + ℓ * j = ℓ * (j + 1) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ),
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ)]
        rcases j with _ | _ | _ | j
        · simp [dividedStep_zero, dividedStep_one, sub_eq_neg_add, add_comm]
        · simp [dividedStep_one, dividedStep_two hQ hQ, hℓ, Matrix.mul_sub, ← Matrix.mul_assoc,
            ← Matrix.map_mul, hQ]
        · simp [dividedStep_two hQ hQ, dividedStep_eq_zero hQ hQ M (show 3 ≤ 3 by rfl), hℓ,
            ← Matrix.mul_assoc, ← Matrix.map_mul, hQ]
        · simp [dividedStep_eq_zero hQ hQ M (show 3 ≤ j + 1 + 1 + 1 by omega), hℓ,
            dividedStep_eq_zero hQ hQ M (show 3 ≤ j + 1 + 1 + 1 + 1 by omega)]
      · have hb : b ≠ 0 := by rintro rfl; exact hd (dvd_zero ℓ)
        simp [hd, hb]

end IsDividedPowerFamily

end QuantumGroup.QuiverFrobenius

end

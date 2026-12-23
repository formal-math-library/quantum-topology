import Canon.Lemmas.Subfactor.Chirality.Classification
import Canon.Lemmas.Subfactor.Chirality.ForkWalks
import Canon.Lemmas.Subfactor.Chirality.TypeA
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# The lattices of the pointed Dynkin diagrams `A_n`, `D_{2 n}`, `E₆`, `E₈`

A λ-lattice has the dimensions of a pointed graph when `A 0 k` has as many dimensions as there
are closed walks of length `2 k` at the base. With the modulus of the diagram there is one such
lattice for `A_n` and for `D_{2 n}`, and there are at most two for `E₆` and `E₈`, a lattice and
its conjugate, which differ.

## Main results

* `LambdaLattice.isomorphic_of_walkCount_dynkinTypeA`,
  `LambdaLattice.isomorphic_of_walkCount_dynkinTypeD`: uniqueness.
* `LambdaLattice.classification_of_walkCount_dynkinTypeE`: two conjugate lattices.
-/

open Module Polynomial PointedGraph
open scoped Real

universe u v

namespace LambdaLattice

variable {𝔄 : Type u} {𝔅 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- The value of `S (h - 1)` at `2 cos (π / h)` is zero. -/
theorem eval_S_eq_zero {h : ℕ} (hh : 2 ≤ h) :
    (Chebyshev.S ℝ ((h - 1 : ℕ) : ℤ)).eval (2 * Real.cos (π / h)) = 0 := by
  have key := Chebyshev.S_two_mul_real_cos (π / h) ((h - 1 : ℕ) : ℤ)
  have hpos : 0 < Real.sin (π / h) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      (div_lt_self Real.pi_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two hh))
  have he : (((h - 1 : ℕ) : ℤ) : ℝ) + 1 = (h : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [he, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), Real.sin_pi] at key
  exact (mul_eq_zero.1 key).resolve_right hpos.ne'

/-- The dimensions of a fork with no vertex beyond it. -/
theorem hasCriticalDims_fork {n : ℕ} (hn : 2 ≤ n)
    (hd : L.modulus = 2 * Real.cos (π / (2 * n + 2 : ℕ)))
    (hlt : ∀ k < n, finrank ℂ (L.alg 0 k) = catalan k)
    (hself : finrank ℂ (L.alg 0 n) = catalan n + 1)
    (hsucc : finrank ℂ (L.alg 0 (n + 1)) ≤ catalan (n + 1) + 2 * n) :
    L.HasCriticalDims n (2 * n) := by
  have hne : ∀ j : ℕ, j + 1 < 2 * n + 2 → (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0 := fun j hj => by
    rw [hd]; exact TemperleyLiebB.ChebyshevValues.eval_S_real_ne_zero _ _ hj
  refine ⟨hn, Nat.le_succ _, fun j hj => hne j (by omega), hne _ (by omega), hlt, hself, hsucc,
    Or.inl ?_⟩
  set θ : ℝ := π / (2 * n + 2 : ℕ) with hθ
  have hsin : Real.sin θ ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    exact div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < 2 * n + 2 by omega))
  have k1 := Chebyshev.S_two_mul_real_cos θ (n : ℤ)
  have k2 := Chebyshev.S_two_mul_real_cos θ ((n - 1 : ℕ) : ℤ)
  have e1 : (((n : ℕ) : ℤ) : ℝ) + 1 = (n : ℝ) + 1 := by push_cast; ring
  have e2 : (((n - 1 : ℕ) : ℤ) : ℝ) + 1 = (n : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  have h1 : ((n : ℝ) + 1) * θ = π / 2 := by rw [hθ]; push_cast; field_simp
  have h2 : (n : ℝ) * θ = π / 2 - θ := by rw [← h1]; ring
  rw [e1, h1, Real.sin_pi_div_two] at k1
  rw [e2, h2, Real.sin_pi_div_two_sub] at k2
  rw [hd]
  refine mul_right_cancel₀ hsin ?_
  linear_combination (2 * Real.cos θ) * k1 - 2 * k2

/-- The dimensions of `E₆` at the end of a long arm. -/
theorem hasCriticalDims_typeE6 (hd : L.modulus = 2 * Real.cos (π / (12 : ℕ)))
    (hlt : ∀ k < 3, finrank ℂ (L.alg 0 k) = catalan k)
    (hself : finrank ℂ (L.alg 0 3) = catalan 3 + 1)
    (hsucc : finrank ℂ (L.alg 0 (3 + 1)) ≤ catalan (3 + 1) + 7) : L.HasCriticalDims 3 7 := by
  have hne : ∀ j : ℕ, j + 1 < 12 → (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0 := fun j hj => by
    rw [hd]; exact TemperleyLiebB.ChebyshevValues.eval_S_real_ne_zero _ _ hj
  refine ⟨by omega, le_rfl, fun j hj => hne j (by omega), hne _ (by omega), hlt, hself, hsucc,
    Or.inr ?_⟩
  have h0 := Subfactor.ArmAngle.two_cos_pi_div_twelve
  rw [show (π / 12 : ℝ) = π / (12 : ℕ) by norm_num, ← hd] at h0
  set d := L.modulus
  have s2 : (Chebyshev.S ℝ ((2 : ℕ) : ℤ)).eval d = d ^ 2 - 1 := by
    rw [show ((2 : ℕ) : ℤ) = 0 + 2 by rfl, Chebyshev.S_add_two]
    simp
    ring
  have s3 : (Chebyshev.S ℝ ((3 : ℕ) : ℤ)).eval d = d ^ 3 - 2 * d := by
    rw [show ((3 : ℕ) : ℤ) = 1 + 2 by rfl, Chebyshev.S_add_two,
      show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl]
    simp only [eval_sub, eval_mul, eval_X, s2, Chebyshev.S_one]
    ring
  rw [show (3 - 1 : ℕ) = 2 by rfl, s2, s3]
  linear_combination (d ^ 2 - 1) * h0

/-- The dimensions of `E₈` at the end of the long arm. -/
theorem hasCriticalDims_typeE8 (hd : L.modulus = 2 * Real.cos (π / (30 : ℕ)))
    (hlt : ∀ k < 5, finrank ℂ (L.alg 0 k) = catalan k)
    (hself : finrank ℂ (L.alg 0 5) = catalan 5 + 1)
    (hsucc : finrank ℂ (L.alg 0 (5 + 1)) ≤ catalan (5 + 1) + 11) : L.HasCriticalDims 5 11 := by
  have hne : ∀ j : ℕ, j + 1 < 30 → (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0 := fun j hj => by
    rw [hd]; exact TemperleyLiebB.ChebyshevValues.eval_S_real_ne_zero _ _ hj
  refine ⟨by omega, le_rfl, fun j hj => hne j (by omega), hne _ (by omega), hlt, hself, hsucc,
    Or.inr ?_⟩
  have h0 := Subfactor.ArmAngle.two_cos_pi_div_thirty
  rw [show (π / 30 : ℝ) = π / (30 : ℕ) by norm_num, ← hd] at h0
  set d := L.modulus
  have s2 : (Chebyshev.S ℝ ((2 : ℕ) : ℤ)).eval d = d ^ 2 - 1 := by
    rw [show ((2 : ℕ) : ℤ) = 0 + 2 by rfl, Chebyshev.S_add_two]
    simp
    ring
  have s3 : (Chebyshev.S ℝ ((3 : ℕ) : ℤ)).eval d = d ^ 3 - 2 * d := by
    rw [show ((3 : ℕ) : ℤ) = 1 + 2 by rfl, Chebyshev.S_add_two,
      show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl]
    simp only [eval_sub, eval_mul, eval_X, s2, Chebyshev.S_one]
    ring
  have s4 : (Chebyshev.S ℝ ((4 : ℕ) : ℤ)).eval d = d ^ 4 - 3 * d ^ 2 + 1 := by
    rw [show ((4 : ℕ) : ℤ) = 2 + 2 by rfl, Chebyshev.S_add_two,
      show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl]
    simp only [eval_sub, eval_mul, eval_X, s2, s3]
    ring
  have s5 : (Chebyshev.S ℝ ((5 : ℕ) : ℤ)).eval d = d ^ 5 - 4 * d ^ 3 + 3 * d := by
    rw [show ((5 : ℕ) : ℤ) = 3 + 2 by rfl, Chebyshev.S_add_two,
      show (3 : ℤ) + 1 = ((4 : ℕ) : ℤ) by rfl, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl]
    simp only [eval_sub, eval_mul, eval_X, s3, s4]
    ring
  rw [show (5 - 1 : ℕ) = 4 by rfl, s4, s5]
  linear_combination h0

/-- **Uniqueness for `A_n`.** -/
theorem isomorphic_of_walkCount_dynkinTypeA {n : ℕ} (hn : 2 ≤ n)
    (hd : L.modulus = 2 * Real.cos (π / (n + 1 : ℕ))) (hd' : L'.modulus = L.modulus)
    (hdim : ∀ k, finrank ℂ (L.alg 0 k) =
      (dynkinTypeA n).walkCount (2 * k) (dynkinTypeA n).base)
    (hdim' : ∀ k, finrank ℂ (L'.alg 0 k) =
      (dynkinTypeA n).walkCount (2 * k) (dynkinTypeA n).base) :
    L.Isomorphic L' := by
  obtain ⟨e, he, hadj⟩ := Subfactor.dynkinTypeA_isomorphic_threeArm n
  have hw : ∀ k < n, (dynkinTypeA n).walkCount (2 * k) (dynkinTypeA n).base = catalan k := by
    intro k hk
    rw [← (dynkinTypeA n).walkCount_congr _ e he hadj _ _, he]
    exact Subfactor.walkCount_threeArm_eq_catalan (by omega)
  refine isomorphic_of_finrank_eq_catalan (K := n) hd'.symm (fun j hj => ?_) ?_
    (fun k hk => (hdim k).trans (hw k hk)) fun k hk => (hdim' k).trans (hw k hk)
  · rw [hd]; exact TemperleyLiebB.ChebyshevValues.eval_S_real_ne_zero _ _ (by omega)
  · rw [hd]
    exact eval_S_eq_zero (h := n + 1) (by omega)

/-- **Uniqueness for `D_{2 n}`.** -/
theorem isomorphic_of_walkCount_dynkinTypeD {n : ℕ} (hn : 2 ≤ n)
    (hd : L.modulus = 2 * Real.cos (π / (4 * n - 2 : ℕ))) (hd' : L'.modulus = L.modulus)
    (hdim : ∀ k, finrank ℂ (L.alg 0 k) =
      (dynkinTypeD (2 * n)).walkCount (2 * k) (dynkinTypeD (2 * n)).base)
    (hdim' : ∀ k, finrank ℂ (L'.alg 0 k) =
      (dynkinTypeD (2 * n)).walkCount (2 * k) (dynkinTypeD (2 * n)).base) :
    L.Isomorphic L' := by
  set p := 2 * n - 3 with hp
  have h1 : ∀ k < p + 1, (dynkinTypeD (2 * n)).walkCount (2 * k) (dynkinTypeD (2 * n)).base =
      catalan k := fun k hk => Subfactor.walkCount_threeArm_eq_catalan (by omega)
  have h2 : (dynkinTypeD (2 * n)).walkCount (2 * (p + 1)) (dynkinTypeD (2 * n)).base =
      catalan (p + 1) + 1 := Subfactor.walkCount_threeArm_fork le_rfl le_rfl
  have h3 : (dynkinTypeD (2 * n)).walkCount (2 * (p + 1 + 1)) (dynkinTypeD (2 * n)).base ≤
      catalan (p + 1 + 1) + 2 * (p + 1) :=
    le_of_eq (Subfactor.walkCount_threeArm_fork_succ (p := p) (q := 1) (r := 1) (by omega) le_rfl
      le_rfl)
  have hh : 4 * n - 2 = 2 * (p + 1) + 2 := by omega
  rw [hh] at hd
  have H := hasCriticalDims_fork (L := L) (n := p + 1) (by omega) hd
    (fun k hk => (hdim k).trans (h1 k hk)) ((hdim _).trans h2) ((hdim _).trans_le h3)
  have H' := hasCriticalDims_fork (L := L') (n := p + 1) (by omega) (hd'.trans hd)
    (fun k hk => (hdim' k).trans (h1 k hk)) ((hdim' _).trans h2) ((hdim' _).trans_le h3)
  obtain ⟨q, hq0, hqq, hdq, hpow⟩ :=
    exists_root_of_modulus_eq (h := 2 * (p + 1) + 2) (by omega) hd
  refine H.isomorphic_of_pow_eq_neg_one H' hd'.symm hq0 hqq hdq ?_
  rw [hpow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), Complex.exp_pi_mul_I]

/-- **Two conjugate lattices for `E₆` and `E₈`.** -/
theorem classification_of_walkCount_dynkinTypeE {n h : ℕ} (hn : n = 6 ∧ h = 12 ∨ n = 8 ∧ h = 30)
    (hd : L.modulus = 2 * Real.cos (π / h))
    (hdim : ∀ k, finrank ℂ (L.alg 0 k) =
      (dynkinTypeE n).walkCount (2 * k) (dynkinTypeE n).base) :
    ¬ L.Isomorphic L.conjugate ∧ ∀ {ℭ : Type v} [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ]
      [StarModule ℂ ℭ] (L'' : LambdaLattice ℭ), L''.modulus = L.modulus →
      (∀ k, finrank ℂ (L''.alg 0 k) =
        (dynkinTypeE n).walkCount (2 * k) (dynkinTypeE n).base) →
      L''.Isomorphic L ∨ L''.Isomorphic L.conjugate := by
  obtain ⟨p, hp⟩ : ∃ p, p = n - 4 := ⟨_, rfl⟩
  have h1 : ∀ k < p + 1, (dynkinTypeE n).walkCount (2 * k) (dynkinTypeE n).base = catalan k :=
    fun k hk => Subfactor.walkCount_threeArm_eq_catalan (by omega)
  have h2 : (dynkinTypeE n).walkCount (2 * (p + 1)) (dynkinTypeE n).base =
      catalan (p + 1) + 1 := by
    subst hp; exact Subfactor.walkCount_threeArm_fork one_le_two le_rfl
  have h3 : (dynkinTypeE n).walkCount (2 * (p + 1 + 1)) (dynkinTypeE n).base ≤
      catalan (p + 1 + 1) + (2 * (p + 1) + 1) := by
    subst hp
    refine le_of_eq ((Subfactor.walkCount_threeArm_fork_succ (p := n - 4) (q := 2) (r := 1)
      (by omega) one_le_two le_rfl).trans ?_)
    rw [if_pos le_rfl, if_neg (by omega), add_zero, Nat.add_assoc]
  obtain ⟨q, hq0, hqq, hdq, hpow⟩ := exists_root_of_modulus_eq (h := h) (by omega) hd
  have hsin : ∀ {θ : ℝ}, 0 < θ → θ < π →
      Complex.exp ((θ : ℝ) * Complex.I) ≠ (Complex.exp ((θ : ℝ) * Complex.I))⁻¹ := by
    intro θ h0 hπ e
    rw [← Complex.exp_neg] at e
    have e1 := congrArg Complex.im e
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg] at e1
    linarith [Real.sin_pos_of_pos_of_lt_pi h0 hπ]
  have hne : q ^ (2 * (p + 1) + 2) ≠ (q ^ (2 * (p + 1) + 2))⁻¹ := by
    rw [hpow]
    refine hsin (mul_pos (by positivity) (div_pos Real.pi_pos (Nat.cast_pos.2 (by omega)))) ?_
    rw [mul_div, div_lt_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm π]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 (by omega)) Real.pi_pos
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hp
  · have H := hasCriticalDims_typeE6 hd (fun k hk => (hdim k).trans (h1 k hk))
      ((hdim _).trans h2) ((hdim _).trans_le h3)
    refine ⟨H.not_isomorphic_conjugate hq0 hqq hdq hne, fun L'' hd'' hdim'' => ?_⟩
    exact H.isomorphic_or_isomorphic_conjugate (hasCriticalDims_typeE6 (hd''.trans hd)
      (fun k hk => (hdim'' k).trans (h1 k hk)) ((hdim'' _).trans h2) ((hdim'' _).trans_le h3))
      hd''.symm hq0 hqq hdq
  · have H := hasCriticalDims_typeE8 hd (fun k hk => (hdim k).trans (h1 k hk))
      ((hdim _).trans h2) ((hdim _).trans_le h3)
    refine ⟨H.not_isomorphic_conjugate hq0 hqq hdq hne, fun L'' hd'' hdim'' => ?_⟩
    exact H.isomorphic_or_isomorphic_conjugate (hasCriticalDims_typeE8 (hd''.trans hd)
      (fun k hk => (hdim'' k).trans (h1 k hk)) ((hdim'' _).trans h2) ((hdim'' _).trans_le h3))
      hd''.symm hq0 hqq hdq

end LambdaLattice

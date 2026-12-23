import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.LowRank.Basic
import Canon.Lemmas.LowRank.ClassEquationArith
import Canon.Lemmas.ModularData.ClassEquation

/-!
# Modular data of low rank: some Galois permutation moves the unit

Let `N, S, d, θ` be modular data with Galois symmetry (`ModularData.IsCongruenceData`) on at
least two and at most five labels, in which the unit is the only invertible label.  Then some
field automorphism of `ℂ` has a Galois permutation that moves the unit
(`ModularData.IsCongruenceData.exists_galois_one_ne_one`).

Indeed, if every Galois permutation fixes the unit, then every field automorphism fixes the
dimensions, so these are integers (`exists_intCast_eq_dim_of_galois_one`).  The global dimension
is then at least the sum of the squares of the Frobenius–Perron dimensions `f x`, which bound
the dimensions, so `d x ^ 2 = f x ^ 2` for all labels (`sq_fp_eq_sq_dim_of_galois_one`).  A label
`x` other than the unit is not invertible, so `f x ^ 2 ≥ 2`, and the squares `d x ^ 2 ≥ 4`
divide their sum, the global dimension.  This equation has no solution on at most five labels
(`ModularData.not_forall_sq_dvd_sum_sq`).
-/

namespace ModularData.IsCongruenceData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- If every field automorphism of `ℂ` has a Galois permutation that fixes the unit, then the
dimensions are integers. -/
theorem exists_intCast_eq_dim_of_galois_one (h : IsCongruenceData N dual one S d θ D γ)
    (hfix : ∀ σ : ℂ ≃+* ℂ, ∃ (π : Equiv.Perm I) (ε : I → ℂ),
      (∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) ∧ π one = one) (x : I) :
    ∃ n : ℤ, d x = n := by
  refine Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv (h.isIntegral_dim x)
    fun σ => ?_
  obtain ⟨π, ε, hS, hπ⟩ := hfix σ
  rw [h.galois_dim_eq_div hS x, hπ, h.pre.hone, h.pre.hd1, div_one]

/-- If every field automorphism of `ℂ` has a Galois permutation that fixes the unit, then the
squares of the dimensions are the squares of the Frobenius–Perron dimensions. -/
theorem sq_fp_eq_sq_dim_of_galois_one (h : IsCongruenceData N dual one S d θ D γ)
    (hfix : ∀ σ : ℂ ≃+* ℂ, ∃ (π : Equiv.Perm I) (ε : I → ℂ),
      (∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) ∧ π one = one)
    {f : I → ℝ} (hf1 : ∀ x, 1 ≤ f x) (hf : ∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z)
    (x : I) : (f x : ℂ) ^ 2 = d x ^ 2 := by
  choose n hn using h.exists_intCast_eq_dim_of_galois_one hfix
  obtain ⟨j, -, hj⟩ := h.exists_fp_label hf1 hf
  -- the equation `∑ n ^ 2 = n j ^ 2 * ∑ f ^ 2` between real numbers
  have hreal : ∑ y, (n y : ℝ) ^ 2 = (n j : ℝ) ^ 2 * ∑ y, f y ^ 2 := by
    have h1 : ((∑ y, (n y : ℝ) ^ 2 : ℝ) : ℂ) = (((n j : ℝ) ^ 2 * ∑ y, f y ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← hn j, ← hj, h.sq]
      exact sum_congr rfl fun y _ => by rw [hn y]
    exact Complex.ofReal_injective h1
  have hnj : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
    have h0 : n j ≠ 0 := fun h0 => h.pre.hd j (by rw [hn j, h0, Int.cast_zero])
    have h1 : (1 : ℤ) ≤ n j ^ 2 := by
      have := sq_pos_iff.2 h0
      linarith
    exact_mod_cast h1
  -- the dimensions are bounded by the Frobenius–Perron dimensions
  have hle : ∀ y, (n y : ℝ) ^ 2 ≤ f y ^ 2 := fun y => by
    have h1 := h.norm_dim_le hf1 hf y
    rw [hn y, Complex.norm_intCast] at h1
    have h2 : (n y : ℝ) ^ 2 = |(n y : ℝ)| ^ 2 := (sq_abs _).symm
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum : ∑ y, f y ^ 2 ≤ ∑ y, (n y : ℝ) ^ 2 := by
    rw [hreal]
    have h0 : (0 : ℝ) ≤ ∑ y, f y ^ 2 := sum_nonneg fun y _ => sq_nonneg _
    nlinarith
  have heq : f x ^ 2 = (n x : ℝ) ^ 2 := by
    by_contra hne
    have hlt : (n x : ℝ) ^ 2 < f x ^ 2 := lt_of_le_of_ne (hle x) (Ne.symm hne)
    have : ∑ y, (n y : ℝ) ^ 2 < ∑ y, f y ^ 2 :=
      sum_lt_sum (fun y _ => hle y) ⟨x, mem_univ x, hlt⟩
    linarith
  rw [hn x]
  exact_mod_cast heq

/-- On at least two and at most five labels of which only the unit is invertible, it is not the
case that every field automorphism of `ℂ` has a Galois permutation that fixes the unit. -/
theorem not_forall_galois_one (h : IsCongruenceData N dual one S d θ D γ)
    (h2 : 2 ≤ Fintype.card I) (h5 : Fintype.card I ≤ 5)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) :
    ¬ ∀ σ : ℂ ≃+* ℂ, ∃ (π : Equiv.Perm I) (ε : I → ℂ),
      (∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) ∧ π one = one := by
  intro hfix
  choose n hn using h.exists_intCast_eq_dim_of_galois_one hfix
  obtain ⟨f, hf1, hf⟩ := h.fp
  have hfn : ∀ x, f x ^ 2 = (n x : ℝ) ^ 2 := fun x => by
    have h1 := h.sq_fp_eq_sq_dim_of_galois_one hfix hf1 hf x
    rw [hn x] at h1
    exact_mod_cast h1
  have hndual : ∀ x, n (dual x) = n x := fun x => by
    have h1 := h.pre.hddual x
    rw [hn x, hn (dual x)] at h1
    exact_mod_cast h1
  have hfdual : ∀ x, f (dual x) = f x := fun x => by
    have h1 : f (dual x) ^ 2 = f x ^ 2 := by rw [hfn, hfn, hndual]
    have h2 := hf1 x
    have h3 := hf1 (dual x)
    nlinarith
  -- the class equation for the absolute values of the dimensions
  refine not_forall_sq_dvd_sum_sq one (fun x => (n x).natAbs) h2 h5 ?_ ?_ ?_
  · have h1 := h.pre.hd1
    rw [hn one] at h1
    have h2 : n one = 1 := by exact_mod_cast h1
    show (n one).natAbs = 1
    rw [h2]
    rfl
  · intro x hx
    obtain ⟨z, hz, hNz⟩ := hninv x hx
    -- the product of `x` and its dual contains the unit and another label
    have h1 : (2 : ℝ) ≤ f x * f (dual x) := by
      rw [hf x (dual x)]
      have h3 : ∑ w ∈ ({one, z} : Finset I), (N x (dual x) w : ℝ) * f w ≤
          ∑ w, (N x (dual x) w : ℝ) * f w :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hf1 w))
      rw [sum_pair (Ne.symm hz), h.pre.hN1 x, Nat.cast_one, one_mul] at h3
      have h4 : (1 : ℝ) ≤ (N x (dual x) z : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hNz
      have h5 := hf1 one
      have h6 := hf1 z
      nlinarith
    rw [hfdual x, ← pow_two, hfn x] at h1
    have h2 : (2 : ℤ) ≤ n x ^ 2 := by exact_mod_cast h1
    show 2 ≤ (n x).natAbs
    by_contra hlt
    have h3 : (n x).natAbs ≤ 1 := by omega
    have h4 : n x ^ 2 = ((n x).natAbs : ℤ) ^ 2 := (Int.natAbs_sq (n x)).symm
    have h5 : ((n x).natAbs : ℤ) ≤ 1 := by exact_mod_cast h3
    have h6 : (0 : ℤ) ≤ ((n x).natAbs : ℤ) := Int.natCast_nonneg _
    nlinarith
  · intro x
    have hcast : ∀ y, (((n y).natAbs ^ 2 : ℕ) : ℂ) = d y ^ 2 := fun y => by
      have h4 : (((n y).natAbs ^ 2 : ℕ) : ℤ) = n y ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      rw [hn y, ← Int.cast_pow, ← h4, Int.cast_natCast]
    have hpos : 0 < (n x).natAbs ^ 2 := by
      have h0 : n x ≠ 0 := fun h0 => h.pre.hd x (by rw [hn x, h0, Int.cast_zero])
      exact pow_pos (Int.natAbs_pos.2 h0) 2
    refine dvd_of_natCast_mul_eq_natCast hpos (h.isIntegral_sq_div_dim_sq x) ?_
    rw [hcast x, Nat.cast_sum, mul_div_cancel₀ _ (pow_ne_zero 2 (h.pre.hd x)), h.sq]
    exact sum_congr rfl fun y _ => (hcast y).symm

/-- **Some Galois permutation moves the unit.**  For modular data with Galois symmetry on at
least two and at most five labels of which only the unit is invertible, some field automorphism
of `ℂ` has a Galois permutation, with its signs, that moves the unit. -/
theorem exists_galois_one_ne_one (h : IsCongruenceData N dual one S d θ D γ)
    (h2 : 2 ≤ Fintype.card I) (h5 : Fintype.card I ≤ 5)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) :
    ∃ (σ : ℂ ≃+* ℂ) (π : Equiv.Perm I) (ε : I → ℂ), (∀ x, ε x = 1 ∨ ε x = -1) ∧
      (∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) ∧
      (∀ x, σ (σ (θ x / γ)) = θ (π x) / γ) ∧ π one ≠ one := by
  by_contra hcon
  refine h.not_forall_galois_one h2 h5 hninv fun σ => ?_
  obtain ⟨π, ε, hε, hS, hθ⟩ := h.galois σ
  refine ⟨π, ε, hS, ?_⟩
  by_contra hne
  exact hcon ⟨σ, π, ε, hε, hS, hθ, hne⟩

end ModularData.IsCongruenceData

/-
The sign character of a fusion rule whose dimension function is not integral.
-/
import Canon.Lemmas.ModularData.ComplexCharacter
import Canon.Lemmas.ModularData.Kronecker

/-!
# The sign character of a weakly integral fusion rule

Let `d` be a positive real function on a finite set of labels that is multiplicative for the
structure constants `N` of a fusion rule, with values that are algebraic integers, and suppose
that the sum of the squares `d x ^ 2` is a natural number.  If `d x₀` is not an integer for some
label `x₀`, there is a function `ε` from the labels to `{1, -1}`, multiplicative on the fusion
rule, with `ε x₀ = -1` (`ModularData.exists_sign_of_forall_ne_intCast`).

The proof: every conjugate character `χ'` of `d` is bounded by `d` in absolute value and has
the same sum of squares, so `χ' x ^ 2 = d x ^ 2` for every label; as `d x₀` is not rational, a
conjugate character takes the value `-d x₀` at `x₀`, and `ε = χ' / d`.
-/

namespace ModularData

open Finset Polynomial

/-- A complex number algebraic over `ℚ` that is the only complex root of its minimal polynomial
is rational. -/
private theorem exists_ratCast_eq_of_forall_root_eq {α : ℂ} (hα : IsIntegral ℚ α)
    (h : ∀ r : ℂ, aeval r (minpoly ℚ α) = 0 → r = α) : ∃ q : ℚ, α = q := by
  have hsep : (minpoly ℚ α).Separable := (minpoly.irreducible hα).separable
  have hcard := card_rootSet_eq_natDegree (K := ℂ) hsep (IsAlgClosed.splits _)
  have hle : Fintype.card ((minpoly ℚ α).rootSet ℂ) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Subtype.ext
      ((h a.1 ((mem_rootSet.mp a.2).2)).trans (h b.1 ((mem_rootSet.mp b.2).2)).symm)
  have hdeg : (minpoly ℚ α).natDegree = 1 :=
    le_antisymm (hcard ▸ hle) (minpoly.natDegree_pos hα)
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  exact ⟨q, hq.symm⟩

/-- A real number that is an algebraic integer and rational is an integer. -/
private theorem exists_intCast_eq_of_isIntegral {d : ℝ} (hd : IsIntegral ℤ d) {q : ℚ}
    (hq : (d : ℂ) = q) : ∃ m : ℤ, d = m := by
  have h1 : d = (q : ℝ) := by exact_mod_cast hq
  have h2 : IsIntegral ℤ (algebraMap ℚ ℝ q) := by
    rw [eq_ratCast, ← h1]
    exact hd
  rw [isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective] at h2
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  refine ⟨m, ?_⟩
  rw [h1, ← hm]
  simp

/-- **The sign character.** Let `d` be a positive real function, multiplicative for the
structure constants `N`, whose values are algebraic integers and whose squares have a natural
number as their sum. If `d x₀` is not an integer, there is a function `ε` with values `1` and
`-1`, multiplicative on the fusion rule, with `ε x₀ = -1`. -/
theorem exists_sign_of_forall_ne_intCast {I : Type*} [Fintype I] {N : I → I → I → ℕ}
    {d : I → ℝ} (hd : ∀ x y, d x * d y = ∑ z, (N x y z : ℝ) * d z) (hpos : ∀ x, 0 < d x)
    (hint : ∀ x, IsIntegral ℤ (d x)) {n : ℕ} (hn : ∑ x, d x ^ 2 = n) {x₀ : I}
    (hx₀ : ∀ m : ℤ, d x₀ ≠ m) :
    ∃ ε : I → ℤˣ, ε x₀ = -1 ∧ ∀ x y z, N x y z ≠ 0 → ε z = ε x * ε y := by
  classical
  have hχ : ∀ x y, (d x : ℂ) * d y = ∑ z, (N x y z : ℂ) * (d z : ℂ) := fun x y => by
    exact_mod_cast congrArg Complex.ofReal (hd x y)
  have hχ0 : (fun x => (d x : ℂ)) ≠ 0 := fun h0 =>
    (hpos x₀).ne' (by simpa using congrFun h0 x₀)
  have hα : IsIntegral ℚ ((d x₀ : ℝ) : ℂ) :=
    ((hint x₀).algebraMap (B := ℂ)).tower_top
  -- a conjugate of `d x₀` other than `d x₀`
  obtain ⟨r, hr, hrne⟩ :
      ∃ r : ℂ, aeval r (minpoly ℚ ((d x₀ : ℝ) : ℂ)) = 0 ∧ r ≠ (d x₀ : ℂ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq⟩ := exists_ratCast_eq_of_forall_root_eq hα hcon
    obtain ⟨m, hm⟩ := exists_intCast_eq_of_isIntegral (hint x₀) hq
    exact hx₀ m hm
  obtain ⟨χ', hχ', hrel, hval⟩ := exists_mul_eq_sum_of_aeval_minpoly hχ hχ0
    (MvPolynomial.X x₀) (r := r) (by rw [MvPolynomial.aeval_X]; exact hr)
  rw [MvPolynomial.aeval_X] at hval
  -- the conjugate character is bounded by `d` and has the same sum of squares
  have hle : ∀ x, ‖χ' x‖ ≤ d x := norm_le_of_mul_eq_sum hd hpos hχ'
  have hnC : ∑ x, (d x : ℂ) ^ 2 = n := by
    have h1 := congrArg Complex.ofReal hn
    push_cast at h1
    exact h1
  have hsum : ∑ x, χ' x ^ 2 = n := by
    have h1 := hrel (∑ x, MvPolynomial.X x ^ 2 - MvPolynomial.C (n : ℚ)) (by
      simp only [map_sub, map_sum, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rw [sub_eq_zero, hnC]
      simp)
    simp only [map_sub, map_sum, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h1
    rw [sub_eq_zero] at h1
    simpa using h1
  have hsq : ∀ x, χ' x ^ 2 = (d x : ℂ) ^ 2 := by
    have hnorm : ∀ x, ‖χ' x ^ 2‖ ≤ d x ^ 2 := fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle x) 2
    have hterm : ∀ x ∈ univ, (χ' x ^ 2).re ≤ d x ^ 2 := fun x _ =>
      (Complex.re_le_norm _).trans (hnorm x)
    have hs : ∑ x, (χ' x ^ 2).re = ∑ x, d x ^ 2 := by
      rw [hn, ← Complex.re_sum, hsum, Complex.natCast_re]
    intro x
    have h1 := (sum_eq_sum_iff_of_le hterm).mp hs x (mem_univ x)
    have him : (χ' x ^ 2).im = 0 := by
      have h3 := Complex.sq_norm_sub_sq_re (χ' x ^ 2)
      have h4 : ‖χ' x ^ 2‖ ^ 2 ≤ (d x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2
      rw [h1] at h3
      have h5 : (χ' x ^ 2).im ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h5 (sq_nonneg _))
    have e : (d x : ℂ) ^ 2 = ((d x ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e]
    exact Complex.ext (by rw [Complex.ofReal_re]; exact h1) (by rw [Complex.ofReal_im]; exact him)
  have hpm : ∀ x, χ' x = d x ∨ χ' x = -(d x : ℂ) := fun x =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq x)
  -- the sign
  obtain ⟨ε, hε⟩ : ∃ ε : I → ℤˣ, ∀ x, χ' x = (((ε x : ℤ) : ℝ) * d x : ℝ) :=
    ⟨fun x => if χ' x = d x then 1 else -1, fun x => by
      by_cases h : χ' x = d x
      · simp only [if_pos h]
        rw [h]
        simp
      · simp only [if_neg h]
        rw [(hpm x).resolve_left h]
        simp⟩
  refine ⟨ε, ?_, fun x y z hz => ?_⟩
  · rcases Int.units_eq_one_or (ε x₀) with h1 | h1
    · exfalso
      refine hrne ?_
      rw [hval, hε x₀, h1]
      simp
    · exact h1
  · -- the real form of the multiplicativity of the conjugate character
    have hmul : ((ε x : ℤ) : ℝ) * d x * (((ε y : ℤ) : ℝ) * d y) =
        ∑ w, (N x y w : ℝ) * (((ε w : ℤ) : ℝ) * d w) := by
      have h1 := hχ' x y
      simp only [hε] at h1
      exact_mod_cast h1
    have hkey :
        ∑ w, (N x y w : ℝ) * d w * ((((ε x * ε y : ℤˣ) : ℤ) : ℝ) - ((ε w : ℤ) : ℝ)) = 0 := by
      have h2 : ∑ w, (N x y w : ℝ) * d w * ((((ε x * ε y : ℤˣ) : ℤ) : ℝ) - ((ε w : ℤ) : ℝ)) =
          (((ε x * ε y : ℤˣ) : ℤ) : ℝ) * ∑ w, (N x y w : ℝ) * d w -
            ∑ w, (N x y w : ℝ) * (((ε w : ℤ) : ℝ) * d w) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [h2, ← hmul, ← hd x y]
      push_cast
      ring
    have hNd : (0 : ℝ) < (N x y z : ℝ) * d z :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) (hpos z)
    have hz0 : (N x y z : ℝ) * d z *
        ((((ε x * ε y : ℤˣ) : ℤ) : ℝ) - ((ε z : ℤ) : ℝ)) = 0 := by
      rcases Int.units_eq_one_or (ε x * ε y) with h1 | h1
      · refine (sum_eq_zero_iff_of_nonneg fun w _ => ?_).mp hkey z (mem_univ z)
        refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpos w).le) ?_
        rw [h1]
        rcases Int.units_eq_one_or (ε w) with h2 | h2 <;> rw [h2] <;> norm_num
      · refine (sum_eq_zero_iff_of_nonpos fun w _ => ?_).mp hkey z (mem_univ z)
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (hpos w).le) ?_
        rw [h1]
        rcases Int.units_eq_one_or (ε w) with h2 | h2 <;> rw [h2] <;> norm_num
    have h3 : (((ε x * ε y : ℤˣ) : ℤ) : ℝ) = ((ε z : ℤ) : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left hNd.ne')
    exact (Units.ext (Int.cast_injective h3)).symm

end ModularData

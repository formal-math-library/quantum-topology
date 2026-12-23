import Canon.Lemmas.ModularData.PseudoUnitary

/-!
# Pseudo-unitarity for a real character with an integral sum of squares

The theorem `ModularData.IsCenterData.sq_eq_natCast_sq_complex` (a braided spherical fusion
category with a multiplicative function `F` with positive integral values is pseudo-unitary:
`d x ^ 2 = F x ^ 2`) holds for a positive real multiplicative function `F` as soon as the sum
of the squares of its values is a natural number: the Frobenius–Perron dimension of a weakly
integral braided fusion category (Etingof, Nikshych and Ostrik, *On fusion categories*,
Proposition 8.24).

The proof is the one of the integral case.  By Ostrik's theorem
(`codegree_ne_zero_and_isIntegral_div_codegree`) the quotient of `D = ∑ x, d x ^ 2` by
`Δ = ∑ x, F x ^ 2` is an algebraic integer; as `Δ` is a natural number, this quotient is the
value at `d` of a polynomial with rational coefficients, so each of its conjugates is
`∑ x, d' x ^ 2 / Δ` for a conjugate `d'` of the character `d`, a real number in `(0, 1]`
(`IsCenterData.exists_ofReal_eq_and_sq_le_of_real`).  Hence `D = Δ`, and each `d x ^ 2`, at
most `F x ^ 2`, is `F x ^ 2`.
-/

namespace ModularData

open Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {F : I → ℝ}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J}
variable {Fm : J → I → ℕ} {g : I → J}

/-- A complex multiplicative function for the fusion rule of centre data that takes the value
`1` at the unit label and equal values on dual labels is real, and its squares are bounded by
the squares of a multiplicative function `F` with positive real values. -/
theorem IsCenterData.exists_ofReal_eq_and_sq_le_of_real {d : I → ℂ} {S : Matrix J J ℂ}
    {dJ : J → ℂ} (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g)
    (hF : ∀ x y, F x * F y = ∑ z, (N x y z : ℝ) * F z) (hF0 : ∀ x, 0 < F x)
    {χ : I → ℂ} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ1 : χ one = 1)
    (hχdual : ∀ x, χ (dual x) = χ x) (x : I) :
    ∃ s : ℝ, χ x = s ∧ s ^ 2 ≤ F x ^ 2 := by
  have hχ0 : χ ≠ 0 := fun h0 => by
    have h1 := congrFun h0 one
    rw [hχ1] at h1
    exact one_ne_zero h1
  have hconj := conj_apply_eq_apply_dual h.hdual h.hfrob h.hcomm hχ hχ0 x
  rw [hχdual] at hconj
  have hre : ((χ x).re : ℂ) = χ x := Complex.conj_eq_iff_re.mp hconj
  have hle := norm_le_of_mul_eq_sum (δ := F) hF hF0 hχ x
  rw [← hre, Complex.norm_real, Real.norm_eq_abs] at hle
  exact ⟨(χ x).re, hre.symm, sq_le_sq' (neg_le_of_abs_le hle) (le_of_abs_le hle)⟩

/-- **Pseudo-unitarity over the complex numbers, for a real character.** For complex centre
data and a multiplicative function `F` on the labels with positive real values, invariant under
the duality, whose squares have a natural number as their sum, the square of the dimension of
every label `x` is `F x ^ 2`. -/
theorem IsCenterData.sq_eq_ofReal_sq_complex {d : I → ℂ} {S : Matrix J J ℂ} {dJ : J → ℂ}
    (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g)
    (hF : ∀ x y, F x * F y = ∑ z, (N x y z : ℝ) * F z) (hF1 : F one = 1) (hF0 : ∀ x, 0 < F x)
    (hFdual : ∀ x, F (dual x) = F x) {n : ℕ} (hn : ∑ x, F x ^ 2 = n) (x : I) :
    d x ^ 2 = (F x : ℂ) ^ 2 := by
  -- the codegree `Δ = n` of `F` and Ostrik's theorem
  have hχ : ∀ x y, (F x : ℂ) * (F y : ℂ) = ∑ z, (N x y z : ℂ) * (F z : ℂ) := fun x y => by
    exact_mod_cast hF x y
  have hχ1 : (F one : ℂ) = 1 := by rw [hF1, Complex.ofReal_one]
  obtain ⟨-, hint⟩ := codegree_ne_zero_and_isIntegral_div_codegree h.hdual h.hfrob h.hcomm
    h.hdet h.hdualJ h.hM1 h.hfrobJ h.hcommJ h.hS h.hsymm h.hone h.hSdual h.hdJ h.hdJdual h.hdJ1
    h.hFone h.hFone' h.hFdual h.hFmul h.hFind h.sum_dJ_sq (χ := fun x => (F x : ℂ)) hχ hχ1
  have hΔpos : (0 : ℝ) < ∑ x, F x ^ 2 :=
    sum_pos (fun x _ => pow_pos (hF0 x) 2) ⟨one, mem_univ one⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := hn ▸ hΔpos
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hΔ : ∑ x, (F x : ℂ) * (F (dual x) : ℂ) = (n : ℂ) := by
    have h1 := congrArg (Complex.ofReal) hn
    push_cast at h1
    rw [← h1]
    exact sum_congr rfl fun x _ => by rw [hFdual, sq]
  rw [hΔ] at hint
  -- the quotient `D / Δ` as the value of a rational polynomial at `d`
  set P : MvPolynomial I ℚ :=
    MvPolynomial.C ((n : ℚ))⁻¹ * ∑ x, MvPolynomial.X x ^ 2 with hP
  have haeval : ∀ χ' : I → ℂ, MvPolynomial.aeval χ' P = (∑ x, χ' x ^ 2) / (n : ℂ) :=
    fun χ' => by
      rw [hP, map_mul, MvPolynomial.aeval_C, map_sum, div_eq_inv_mul]
      congr 1
      · rw [eq_ratCast]
        push_cast
        rfl
      · exact sum_congr rfl fun x _ => by rw [map_pow, MvPolynomial.aeval_X]
  have hd0 : d ≠ 0 := fun h0 => by
    have h1 := congrFun h0 one
    rw [h.hd1] at h1
    exact one_ne_zero h1
  -- every conjugate of `D / Δ` is a real number in `(0, 1]`
  have hu : MvPolynomial.aeval d P = 1 := by
    apply eq_one_of_isIntegral_of_forall_aeval
    · rw [haeval]
      exact hint
    · intro r hr
      obtain ⟨d', hd', hrel, rfl⟩ := exists_mul_eq_sum_of_aeval_minpoly h.hd hd0 P hr
      have hd'1 : d' one = 1 := by
        have h1 := hrel (MvPolynomial.X one - 1) (by simp [h.hd1])
        simpa [sub_eq_zero] using h1
      have hd'dual : ∀ x, d' (dual x) = d' x := fun x => by
        have h1 := hrel (MvPolynomial.X (dual x) - MvPolynomial.X x) (by simp [h.hddual])
        simpa [sub_eq_zero] using h1
      choose s hs hsle using fun x =>
        h.exists_ofReal_eq_and_sq_le_of_real hF hF0 hd' hd'1 hd'dual x
      have hs1 : s one = 1 := by
        have h1 := hs one
        rw [hd'1] at h1
        exact_mod_cast h1.symm
      refine ⟨(∑ x, s x ^ 2) / (n : ℝ), div_pos ?_ hnpos,
        (div_le_one hnpos).mpr (hn ▸ sum_le_sum fun x _ => hsle x), ?_⟩
      · refine sum_pos' (fun x _ => sq_nonneg _) ⟨one, mem_univ one, ?_⟩
        rw [hs1]
        norm_num
      · rw [haeval]
        push_cast
        congr 1
        exact sum_congr rfl fun x _ => by rw [hs x]
  -- hence `D = Δ`, and the real numbers `d x`, bounded by `F x`, have the squares `F x ^ 2`
  rw [haeval, div_eq_one_iff_eq hn0] at hu
  choose s hs hsle using fun x =>
    h.exists_ofReal_eq_and_sq_le_of_real hF hF0 h.hd h.hd1 h.hddual x
  have hsum : ∑ x, (F x ^ 2 - s x ^ 2) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero, hn]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_natCast, ← hu]
    push_cast
    exact sum_congr rfl fun x _ => by rw [hs x]
  have hx := (sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (hsle x)).mp hsum x
    (mem_univ x)
  rw [sub_eq_zero] at hx
  rw [hs x]
  exact_mod_cast hx.symm

end ModularData

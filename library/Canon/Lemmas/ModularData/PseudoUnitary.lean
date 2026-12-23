import Canon.Lemmas.ModularData.CenterData
import Canon.Lemmas.ModularData.ComplexCharacter
import Canon.Lemmas.ModularData.Kronecker

/-!
# Pseudo-unitarity: dimensions of a braided fusion category with an integral character

Let `N` be the fusion rule of a braided spherical fusion category with dimension function `d`,
with the numerical data of its Drinfeld centre (`ModularData.IsCenterData`) over a field of
characteristic zero, and let `F` be a multiplicative function on the labels with positive
integral values (the Frobenius–Perron dimension of an integral fusion category).  Then
`d x ^ 2 = F x ^ 2` for every label `x` (`IsCenterData.sq_eq_natCast_sq`), and the labels at
which `d x = F x` are closed under the fusion rule (`isFusionClosed_eq_natCast`).

This is Proposition 8.24 of Etingof, Nikshych and Ostrik, *On fusion categories* (a fusion
category with integral Frobenius–Perron dimension is pseudo-unitary), for braided categories.
By Ostrik's theorem (`codegree_ne_zero_and_isIntegral_div_codegree`) the quotient of
`D = ∑ x, d x ^ 2` by `Δ = ∑ x, F x ^ 2` is an algebraic integer.  Every conjugate of `D / Δ`
is `∑ x, d' x ^ 2 / Δ` for a conjugate `d'` of the character `d`
(`exists_mul_eq_sum_of_aeval_minpoly`), which is real and bounded by `F`
(`norm_le_of_mul_eq_sum`): a real number in `(0, 1]`.  Hence `D = Δ`
(`eq_one_of_isIntegral_of_forall_aeval`) and each `d x ^ 2`, at most `F x ^ 2`, is `F x ^ 2`.
The source applies the bound to the Galois conjugates of the category; here the conjugates of
the numbers suffice.
-/

namespace ModularData

open Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {F : I → ℕ}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J}
variable {Fm : J → I → ℕ} {g : I → J}

/-- A complex multiplicative function for the fusion rule of centre data that takes the value
`1` at the unit label and equal values on dual labels is real, and its squares are bounded by
the squares of a positive multiplicative function `F` with natural values. -/
theorem IsCenterData.exists_ofReal_eq_and_sq_le {d : I → ℂ} {S : Matrix J J ℂ} {dJ : J → ℂ}
    (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g)
    (hF : ∀ x y, F x * F y = ∑ z, N x y z * F z) (hF0 : ∀ x, F x ≠ 0)
    {χ : I → ℂ} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ1 : χ one = 1)
    (hχdual : ∀ x, χ (dual x) = χ x) (x : I) :
    ∃ s : ℝ, χ x = s ∧ s ^ 2 ≤ (F x : ℝ) ^ 2 := by
  have hχ0 : χ ≠ 0 := fun h0 => by
    have h1 := congrFun h0 one
    rw [hχ1] at h1
    exact one_ne_zero h1
  have hconj := conj_apply_eq_apply_dual h.hdual h.hfrob h.hcomm hχ hχ0 x
  rw [hχdual] at hconj
  have hre : ((χ x).re : ℂ) = χ x := Complex.conj_eq_iff_re.mp hconj
  have hδ : ∀ x y, (F x : ℝ) * (F y : ℝ) = ∑ z, (N x y z : ℝ) * (F z : ℝ) := fun x y => by
    exact_mod_cast hF x y
  have hδpos : ∀ x, (0 : ℝ) < (F x : ℝ) := fun x => by
    exact_mod_cast Nat.pos_of_ne_zero (hF0 x)
  have hle := norm_le_of_mul_eq_sum (δ := fun x => (F x : ℝ)) hδ hδpos hχ x
  rw [← hre, Complex.norm_real, Real.norm_eq_abs] at hle
  exact ⟨(χ x).re, hre.symm, sq_le_sq' (neg_le_of_abs_le hle) (le_of_abs_le hle)⟩

/-- **Pseudo-unitarity over the complex numbers.** -/
theorem IsCenterData.sq_eq_natCast_sq_complex {d : I → ℂ} {S : Matrix J J ℂ} {dJ : J → ℂ}
    (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g)
    (hF : ∀ x y, F x * F y = ∑ z, N x y z * F z) (hF1 : F one = 1) (hF0 : ∀ x, F x ≠ 0)
    (hFdual : ∀ x, F (dual x) = F x) (x : I) :
    d x ^ 2 = (F x : ℂ) ^ 2 := by
  -- the codegree `Δ` of `F` and Ostrik's theorem
  have hχ : ∀ x y, (F x : ℂ) * (F y : ℂ) = ∑ z, (N x y z : ℂ) * (F z : ℂ) := fun x y => by
    exact_mod_cast hF x y
  have hχ1 : (F one : ℂ) = 1 := by rw [hF1, Nat.cast_one]
  obtain ⟨-, hint⟩ := codegree_ne_zero_and_isIntegral_div_codegree h.hdual h.hfrob h.hcomm
    h.hdet h.hdualJ h.hM1 h.hfrobJ h.hcommJ h.hS h.hsymm h.hone h.hSdual h.hdJ h.hdJdual h.hdJ1
    h.hFone h.hFone' h.hFdual h.hFmul h.hFind h.sum_dJ_sq (χ := fun x => (F x : ℂ)) hχ hχ1
  have hΔpos : (0 : ℝ) < ∑ x, (F x : ℝ) ^ 2 :=
    sum_pos (fun x _ => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (hF0 x)) 2)
      ⟨one, mem_univ one⟩
  have hΔ : ∑ x, (F x : ℂ) * (F (dual x) : ℂ) = ((∑ x, (F x : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun x _ => by rw [hFdual, sq]
  rw [hΔ] at hint
  -- the quotient `D / Δ` as the value of a rational polynomial at `d`
  set P : MvPolynomial I ℚ :=
    MvPolynomial.C (∑ x, (F x : ℚ) ^ 2)⁻¹ * ∑ x, MvPolynomial.X x ^ 2 with hP
  have haeval : ∀ χ' : I → ℂ, MvPolynomial.aeval χ' P =
      (∑ x, χ' x ^ 2) / ((∑ x, (F x : ℝ) ^ 2 : ℝ) : ℂ) := fun χ' => by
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
        h.exists_ofReal_eq_and_sq_le hF hF0 hd' hd'1 hd'dual x
      have hs1 : s one = 1 := by
        have h1 := hs one
        rw [hd'1] at h1
        exact_mod_cast h1.symm
      refine ⟨(∑ x, s x ^ 2) / ∑ x, (F x : ℝ) ^ 2, div_pos ?_ hΔpos,
        (div_le_one hΔpos).mpr (sum_le_sum fun x _ => hsle x), ?_⟩
      · refine sum_pos' (fun x _ => sq_nonneg _) ⟨one, mem_univ one, ?_⟩
        rw [hs1]
        norm_num
      · rw [haeval]
        push_cast
        congr 1
        exact sum_congr rfl fun x _ => by rw [hs x]
  -- hence `D = Δ`, and the real numbers `d x`, bounded by `F x`, have the squares `F x ^ 2`
  rw [haeval, div_eq_one_iff_eq (by exact_mod_cast hΔpos.ne')] at hu
  choose s hs hsle using fun x =>
    h.exists_ofReal_eq_and_sq_le hF hF0 h.hd h.hd1 h.hddual x
  have hsum : ∑ x, ((F x : ℝ) ^ 2 - s x ^ 2) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    apply Complex.ofReal_injective
    rw [← hu]
    push_cast
    exact sum_congr rfl fun x _ => by rw [hs x]
  have hx := (sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (hsle x)).mp hsum x
    (mem_univ x)
  rw [sub_eq_zero] at hx
  rw [hs x]
  exact_mod_cast hx.symm

variable {k : Type*} [Field k] [CharZero k] {d : I → k} {S : Matrix J J k} {dJ : J → k}

/-- **Pseudo-unitarity.** For centre data over a field of characteristic zero and a
multiplicative function `F` on the labels with positive integral values, invariant under the
duality, the square of the dimension of every label `x` is `F x ^ 2`. -/
theorem IsCenterData.sq_eq_natCast_sq
    (h : IsCenterData N dual one d M dualJ oneJ S dJ Fm g)
    (hF : ∀ x y, F x * F y = ∑ z, N x y z * F z) (hF1 : F one = 1) (hF0 : ∀ x, F x ≠ 0)
    (hFdual : ∀ x, F (dual x) = F x) (x : I) :
    d x ^ 2 = (F x : k) ^ 2 := by
  obtain ⟨K, φ, d₀, S₀, dJ₀, hd₀, -, -, h'⟩ := h.exists_complex
  have h1 := h'.sq_eq_natCast_sq_complex hF hF1 hF0 hFdual x
  have h2 : d₀ x ^ 2 = (F x : K) ^ 2 := by
    apply φ.injective
    rw [map_pow, map_pow, map_natCast]
    exact h1
  have h3 := congrArg (algebraMap K k) h2
  rw [map_pow, map_pow, map_natCast] at h3
  rw [← hd₀ x]
  exact h3

omit [DecidableEq I] in
/-- If two multiplicative functions on the labels of a fusion rule, `d` with values in a field
of characteristic zero and `F` with positive integral values, have the same squares, then the
labels at which they agree are closed under the fusion rule. -/
theorem isFusionClosed_eq_natCast {d : I → k}
    (hd : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z) (hd1 : d one = 1)
    (hddual : ∀ x, d (dual x) = d x)
    (hF : ∀ x y, F x * F y = ∑ z, N x y z * F z) (hF1 : F one = 1) (hF0 : ∀ x, F x ≠ 0)
    (hFdual : ∀ x, F (dual x) = F x) (hsq : ∀ x, d x ^ 2 = (F x : k) ^ 2) :
    IsFusionClosed N dual one fun x => d x = F x := by
  classical
  refine ⟨by simp [hd1, hF1], fun x hx => by rw [hddual, hFdual]; exact hx,
    fun x y z hx hy hz => ?_⟩
  have hcases : ∀ w, d w = F w ∨ d w = -(F w : k) := fun w =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (hsq w)
  let e : I → ℕ := fun w => if d w = F w then 0 else 2 * F w
  have he : ∀ w, (F w : k) - d w = (e w : k) := by
    intro w
    by_cases hw : d w = F w
    · simp [e, hw]
    · have h' := (hcases w).resolve_left hw
      simp only [e, if_neg hw, h']
      push_cast
      ring
  have hFk : (F x : k) * F y = ∑ w, (N x y w : k) * (F w : k) := by
    have h' := congrArg (Nat.cast : ℕ → k) (hF x y)
    push_cast at h'
    exact h'
  have hsum : ((∑ w, N x y w * e w : ℕ) : k) = 0 := by
    push_cast
    calc ∑ w, (N x y w : k) * (e w : k)
        = ∑ w, ((N x y w : k) * (F w : k) - (N x y w : k) * d w) :=
          sum_congr rfl fun w _ => by rw [← he w]; ring
      _ = (F x : k) * F y - d x * d y := by rw [sum_sub_distrib, ← hd x y, ← hFk]
      _ = 0 := by rw [hx, hy]; ring
  have hsum' : ∑ w, N x y w * e w = 0 := by exact_mod_cast hsum
  have hz' : N x y z * e z = 0 := (sum_eq_zero_iff.mp hsum') z (mem_univ z)
  have hez : e z = 0 := (Nat.mul_eq_zero.mp hz').resolve_left hz
  by_contra hne
  simp only [e, if_neg hne] at hez
  exact hF0 z (by omega)

end ModularData

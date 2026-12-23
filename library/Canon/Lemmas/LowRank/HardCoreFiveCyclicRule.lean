import Canon.Lemmas.LowRank.ElevenFourier
import Canon.Lemmas.LowRank.HardCoreFiveCyclic

/-!
# Modular data of rank five with a transitive Galois action: the fusion rule

Let the powers of one Galois permutation of modular data with Galois symmetry on five labels
carry the unit to every label.  The coordinates modulo eleven of
`ModularData.IsCongruenceData.exists_eleven_coordinates` turn the squares `(S one x / D) ^ 2`
into a solution of the finite Fourier problem of `ZMod.eleven_fourier`, so that the dimensions
are, up to signs, the quantum integers `[2 j + 1]` at a primitive `11`-th root of unity `t`.
The field automorphisms carry the dimensions to all the characters of the fusion rule, and the
quantum integers multiply by the truncated Clebsch–Gordan rule; hence the fusion rule is that
of the integer spins of `SU(2)` at level `9`.

* `ModularData.IsCongruenceData.natCast_N_eq_of_div_dim_eq`: a fusion rule is found from its
  characters.
* `ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_four_of_eleven`: the fusion rule from
  the coordinates modulo eleven.
* `ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_four_of_transitive`: the fusion rule
  of modular data of rank five with a transitive Galois action.
-/

namespace ModularData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The fusion rule is found from the characters: if, up to signs `ε` and a relabelling `e`,
every row of the `S`-matrix divided by its dimension is a function `w j` on another set of
labels whose products expand with the coefficients `M`, then the fusion rule is `M` with the
signs. -/
theorem IsCongruenceData.natCast_N_eq_of_div_dim_eq (h : IsCongruenceData N dual one S d θ D γ)
    {J : Type*} [Fintype J] (e : I ≃ J) (M : J → J → J → ℂ) {ε : I → ℂ}
    (hε : ∀ x, ε x * ε x = 1) (w : I → J → ℂ) (hw : ∀ j x, S j x / d j = ε x * w j (e x))
    (hM : ∀ j a b, w j a * w j b = ∑ c, M a b c * w j c) (x y z : I) :
    (N x y z : ℂ) = ε x * ε y * ε z * M (e x) (e y) (e z) := by
  set c : I → ℂ := fun z => (N x y z : ℂ) - ε x * ε y * ε z * M (e x) (e y) (e z) with hc
  have h0 : S.mulVec c = 0 := by
    funext j
    have h1 := h.div_dim_mul_div_dim j x y
    rw [hw j x, hw j y] at h1
    have h2 : ε x * w j (e x) * (ε y * w j (e y))
        = ∑ z, ε x * ε y * ε z * M (e x) (e y) (e z) * (S j z / d j) := by
      rw [mul_mul_mul_comm, hM, mul_sum, ← e.sum_comp]
      refine sum_congr rfl fun z _ => ?_
      rw [hw j z]
      linear_combination (-(ε x * ε y * M (e x) (e y) (e z) * w j (e z))) * hε z
    have h3 : ∑ z, c z * (S j z / d j) = 0 := by
      simp only [hc, sub_mul, sum_sub_distrib]
      rw [← h1, h2, sub_self]
    have h4 : ∑ z, c z * (S j z / d j) = (∑ z, S j z * c z) / d j := by
      rw [sum_div]
      exact sum_congr rfl fun z _ => by ring
    rw [h4, div_eq_zero_iff, or_iff_left (h.pre.hd j)] at h3
    simpa [Matrix.mulVec, dotProduct] using h3
  have h5 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero h.det.ne_zero h0) z
  simp only [hc, Pi.zero_apply, sub_eq_zero] at h5
  exact h5

/-- The quantum integers `[2 j + 1]`, for `j = 0, …, 4`, as polynomials in `t = q ^ 2`, where
`t ^ 11 = 1`. -/
private def qOdd (t : ℂ) : Fin 5 → ℂ :=
  ![1, 1 + t + t ^ 10, 1 + t + t ^ 2 + t ^ 9 + t ^ 10,
    1 + t + t ^ 2 + t ^ 3 + t ^ 8 + t ^ 9 + t ^ 10,
    1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 7 + t ^ 8 + t ^ 9 + t ^ 10]

/-- A field automorphism `τ` takes the quantum integers at `t` to the quantum integers at `τ t`. -/
private theorem map_qOdd (τ : ℂ ≃+* ℂ) (t : ℂ) (j : Fin 5) : τ (qOdd t j) = qOdd (τ t) j := by
  fin_cases j <;> simp [qOdd]

/-- The quantum integers `[2 j + 1]` at a primitive `11`-th root of unity multiply by the fusion
rule of the integer spins of `SU(2)` at level `9`. -/
private theorem qOdd_mul {t : ℂ}
    (ht : 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7 + t ^ 8 + t ^ 9 + t ^ 10 = 0)
    (a b : Fin 5) : qOdd t a * qOdd t b = ∑ c, (psu2Rule 4 a b c : ℂ) * qOdd t c := by
  fin_cases a <;> fin_cases b <;> simp [qOdd, psu2Rule, Fin.sum_univ_five]
  · linear_combination (-2 + 2 * t - t ^ 9 + t ^ 10) * ht
  · linear_combination (-2 + t + t ^ 2 - t ^ 8 + t ^ 10) * ht
  · linear_combination (-2 + t + t ^ 3 - t ^ 7 + t ^ 10) * ht
  · linear_combination (-1 + t + t ^ 4 - t ^ 6 + t ^ 10) * ht
  · linear_combination (-2 + t + t ^ 2 - t ^ 8 + t ^ 10) * ht
  · linear_combination (-4 + 2 * t + 2 * t ^ 2 - t ^ 7 - t ^ 8 + t ^ 9 + t ^ 10) * ht
  · linear_combination (-3 + t + 2 * t ^ 2 + t ^ 3 - t ^ 6 - t ^ 7 + t ^ 9 + t ^ 10) * ht
  · linear_combination (-1 + t + t ^ 2 + t ^ 3 + t ^ 4 - t ^ 5 - t ^ 6 + t ^ 9 + t ^ 10) * ht
  · linear_combination (-2 + t + t ^ 3 - t ^ 7 + t ^ 10) * ht
  · linear_combination (-3 + t + 2 * t ^ 2 + t ^ 3 - t ^ 6 - t ^ 7 + t ^ 9 + t ^ 10) * ht
  · linear_combination (-3 + 2 * t + 2 * t ^ 2 + 2 * t ^ 3 - t ^ 5 - t ^ 6 - t ^ 7 + t ^ 8 + t ^ 9
      + t ^ 10) * ht
  · linear_combination (-1 + t + 2 * t ^ 2 + 2 * t ^ 3 - t ^ 5 - t ^ 6 + t ^ 8 + t ^ 9
      + t ^ 10) * ht
  · linear_combination (-1 + t + t ^ 4 - t ^ 6 + t ^ 10) * ht
  · linear_combination (-1 + t + t ^ 2 + t ^ 3 + t ^ 4 - t ^ 5 - t ^ 6 + t ^ 9 + t ^ 10) * ht
  · linear_combination (-1 + t + 2 * t ^ 2 + 2 * t ^ 3 - t ^ 5 - t ^ 6 + t ^ 8 + t ^ 9
      + t ^ 10) * ht
  · linear_combination (-1 + 2 * t + 2 * t ^ 2 + t ^ 3 + t ^ 4 - t ^ 5 - t ^ 6 + t ^ 7 + t ^ 8
      + t ^ 9 + t ^ 10) * ht

/-- The square of the quantum integer `[2 j + 1]`, in terms of `t = q ^ 2`. -/
private theorem qOdd_sq {t : ℂ} (ht : t ^ 11 = 1) (j : Fin 5) :
    qOdd t j ^ 2 * (2 - t - t ^ 10) = 2 - t ^ (2 * j.1 + 1) - t ^ (11 - (2 * j.1 + 1)) := by
  fin_cases j <;> simp [qOdd]
  · linear_combination (-3 * t - t ^ 8 - 3 * t ^ 10 - t ^ 19) * ht
  · linear_combination (-3 * t - 4 * t ^ 2 - t ^ 3 - t ^ 6 - 4 * t ^ 9 - 5 * t ^ 10 - 2 * t ^ 11
      - t ^ 17 - 2 * t ^ 18 - t ^ 19) * ht
  · linear_combination (-3 * t - 4 * t ^ 2 - 5 * t ^ 3 - 3 * t ^ 4 - t ^ 5 - 4 * t ^ 8 - 6 * t ^ 9
      - 7 * t ^ 10 - 4 * t ^ 11 - 2 * t ^ 12 - t ^ 15 - 2 * t ^ 16 - 3 * t ^ 17 - 2 * t ^ 18
      - t ^ 19) * ht
  · linear_combination (-3 * t - 5 * t ^ 2 - 5 * t ^ 3 - 6 * t ^ 4 - 3 * t ^ 5 - 2 * t ^ 6
      - 5 * t ^ 7 - 6 * t ^ 8 - 8 * t ^ 9 - 9 * t ^ 10 - 6 * t ^ 11 - 4 * t ^ 12 - 3 * t ^ 13
      - 2 * t ^ 14 - 3 * t ^ 15 - 4 * t ^ 16 - 3 * t ^ 17 - 2 * t ^ 18 - t ^ 19) * ht

/-- For `ζ ^ 11 = 1` the power of `ζ` whose exponent is the representative in `0, …, 10` of the
residue of `n` is `ζ ^ n`. -/
private theorem pow_val_natCast {ζ : ℂ} (hζ : ζ ^ 11 = 1) (n : ℕ) :
    ζ ^ (n : ZMod 11).val = ζ ^ n := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]

/-- Eleven is a prime number. -/
private theorem fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

attribute [local instance] fact_prime_eleven

/-- Modular data of rank five in the coordinates modulo eleven of
`ModularData.IsCongruenceData.exists_eleven_coordinates` have the fusion rule of the integer
spins of `SU(2)` at level `9`. -/
theorem IsCongruenceData.fusionRuleEquiv_psu2Rule_four_of_eleven
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 5) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 11) {r : I → ZMod 11} (hr1 : r one = 1) (hr : Function.Injective r)
    (hsq : ∀ x, ∃ v : ZMod 11, v ≠ 0 ∧ r x = v ^ 2)
    (hG : ∀ u : ZMod 11, u ≠ 0 → ∃ τ : ℂ ≃+* ℂ, τ ζ = ζ ^ u.val ∧
      ∀ x, r (h.perm τ x) = u ^ 2 * r x)
    (hP : ∀ u : ZMod 11, u ≠ 0 → ∀ x, r x = u ^ 2 →
      (∑ y, (S one y / D) ^ 2 * ζ ^ (r y * u⁻¹).val) ^ 2 = ζ ^ (-4 * u).val * (S one x / D) ^ 2) :
    FusionRuleEquiv N (psu2Rule 4) := by
  classical
  obtain ⟨p, hp0, hp, -⟩ := h.exists_pos_eq_sq_div
  have hζ11 : ζ ^ 11 = 1 := hζ.pow_eq_one
  -- the labels are numbered by the odd numbers `1, 3, 5, 7, 9`, whose squares are the nonzero
  -- squares modulo eleven
  have key : ∀ v : ZMod 11, v ≠ 0 → ∃ j : Fin 5, v ^ 2 = ((2 * j.1 + 1 : ℕ) : ZMod 11) ^ 2 := by
    decide
  have hsqinj : Function.Injective fun j : Fin 5 => ((2 * j.1 + 1 : ℕ) : ZMod 11) ^ 2 := by
    decide
  have hex : ∀ x, ∃ j : Fin 5, r x = ((2 * j.1 + 1 : ℕ) : ZMod 11) ^ 2 := fun x => by
    obtain ⟨v, hv, hx⟩ := hsq x
    obtain ⟨j, hj⟩ := key v hv
    exact ⟨j, hx.trans hj⟩
  choose e' he' using hex
  have he'inj : Function.Injective e' := fun x y hxy => hr (by rw [he' x, he' y, hxy])
  have he'bij : Function.Bijective e' :=
    (Fintype.bijective_iff_injective_and_card e').2 ⟨he'inj, by rw [hcard, Fintype.card_fin]⟩
  set e : I ≃ Fin 5 := Equiv.ofBijective e' he'bij with he_def
  have he : ∀ x, r x = ((2 * (e x).1 + 1 : ℕ) : ZMod 11) ^ 2 := he'
  have he1 : e one = 0 := hsqinj (by
    show ((2 * (e one).1 + 1 : ℕ) : ZMod 11) ^ 2 = ((2 * (0 : Fin 5).1 + 1 : ℕ) : ZMod 11) ^ 2
    rw [← he one, hr1]
    decide)
  have hne0 : ∀ x, r x ≠ 0 := fun x => by
    obtain ⟨v, hv, hx⟩ := hsq x
    rw [hx]
    exact pow_ne_zero 2 hv
  -- the push-forward of the squares `(S one x / D) ^ 2` to `ZMod 11`
  set φ : ZMod 11 → ℝ := fun y => ∑ x, if r x = y then p x else 0 with hφ
  have hφr : ∀ x, φ (r x) = p x := fun x => by
    simp only [hφ, hr.eq_iff]
    rw [sum_ite_eq' univ x p, if_pos (mem_univ x)]
  have hφ0 : ∀ y, (∀ x, r x ≠ y) → φ y = 0 := fun y hy => by
    simp only [hφ]
    exact sum_eq_zero fun x _ => if_neg (hy x)
  have hφsum : ∀ g : ZMod 11 → ℂ, ∑ y, (φ y : ℂ) * g y = ∑ x, (p x : ℂ) * g (r x) := fun g => by
    simp only [hφ, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (r x)]
    · rw [if_pos rfl]
    · intro y _ hy
      rw [if_neg (Ne.symm hy), Complex.ofReal_zero, zero_mul]
    · intro hx
      exact absurd (mem_univ _) hx
  have hF := ZMod.eleven_fourier hζ (φ := φ)
    (fun y hy => hφ0 y fun x hx => hy (by
      obtain ⟨v, -, hv⟩ := hsq x
      exact ⟨v, by rw [← hx, hv]; ring⟩))
    (hφ0 0 hne0)
    (fun y => sum_nonneg fun x _ => by split_ifs <;> [exact (hp0 x).le; exact le_rfl])
    (fun h0 => (hp0 one).ne' (by rw [← hφr one, h0]; rfl))
    (fun u hu => by
      obtain ⟨j, hj⟩ := key u hu
      have hx : r (e.symm j) = u ^ 2 := by rw [he, e.apply_symm_apply, hj]
      rw [hφsum, ← hx, hφr, ← hp, ← hP u hu _ hx]
      congr 1
      exact sum_congr rfl fun y _ => by rw [hp, div_eq_mul_inv])
  -- the dimensions are the quantum integers up to signs
  set t : ℂ := ζ ^ 4 with ht
  have ht11 : t ^ 11 = 1 := by rw [ht, ← pow_mul, mul_comm, pow_mul, hζ11, one_pow]
  have htΦ : 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7 + t ^ 8 + t ^ 9 + t ^ 10
      = 0 := by
    have h1 := (hζ.pow_of_coprime 4 (by norm_num)).geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ] using h1
  have hpx : ∀ x, (11 : ℂ) * p x = 2 - t ^ (2 * (e x).1 + 1) - t ^ (11 - (2 * (e x).1 + 1)) :=
    fun x => by
    have h1 := hF ((2 * (e x).1 + 1 : ℕ) : ZMod 11)
    rw [← he x, hφr] at h1
    have h2 : (4 : ZMod 11) * ((2 * (e x).1 + 1 : ℕ) : ZMod 11)
        = ((4 * (2 * (e x).1 + 1) : ℕ) : ZMod 11) := by push_cast; ring
    have h3 : -((4 * (2 * (e x).1 + 1) : ℕ) : ZMod 11)
        = ((4 * (11 - (2 * (e x).1 + 1)) : ℕ) : ZMod 11) := by
      have h11 : (11 : ZMod 11) = 0 := by decide
      rw [Nat.cast_mul 4 (11 - _), Nat.cast_sub (by have := (e x).2; omega)]
      push_cast
      rw [h11]
      ring
    rw [h2, h3, pow_val_natCast hζ11, pow_val_natCast hζ11, pow_mul, pow_mul] at h1
    exact h1
  have hone : ∀ x, S one x = d x := fun x => by rw [h.pre.hsymm, h.pre.hone]
  have hDne := h.D_ne_zero
  have hdsq : ∀ x, d x ^ 2 = qOdd t (e x) ^ 2 := fun x => by
    have h1 := hpx x
    have h2 := hpx one
    rw [← qOdd_sq ht11] at h1
    rw [he1] at h2
    simp only [Fin.val_zero, mul_zero, zero_add, pow_one] at h2
    norm_num at h2
    rw [← hp, hone] at h1 h2
    rw [h.pre.hd1] at h2
    have h3 : (11 : ℂ) * (d x / D) ^ 2 = qOdd t (e x) ^ 2 * (11 * (1 / D) ^ 2) := by
      rw [h1, h2]
    field_simp at h3
    linear_combination h3
  set ε : I → ℂ := fun x => if d x = qOdd t (e x) then 1 else -1 with hε_def
  have hdε : ∀ x, d x = ε x * qOdd t (e x) := fun x => by
    simp only [hε_def]
    split_ifs with h1
    · rw [one_mul, h1]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hdsq x) with h2 | h2
      · exact absurd h2 h1
      · rw [h2]; ring
  have hε : ∀ x, ε x * ε x = 1 := fun x => by
    simp only [hε_def]
    split_ifs <;> norm_num
  have hεσ : ∀ (τ : ℂ ≃+* ℂ) (x : I), τ (ε x) = ε x := fun τ x => by
    simp only [hε_def]
    split_ifs <;> simp
  -- every character is a Galois conjugate of the dimension
  have hτ : ∀ j, ∃ τ : ℂ ≃+* ℂ, h.perm τ one = j := fun j => by
    obtain ⟨v, hv, hj⟩ := hsq j
    obtain ⟨τ, -, hτ⟩ := hG v hv
    exact ⟨τ, hr (by rw [hτ, hr1, mul_one, hj])⟩
  choose τ hτ using hτ
  have hw : ∀ j x, S j x / d j = ε x * qOdd (τ j t) (e x) := fun j x => by
    have h1 := h.galois_dim_eq_div (h.galois_perm (τ j)) x
    rw [hτ j] at h1
    rw [h.pre.hsymm j x, ← h1, hdε x, map_mul, hεσ, map_qOdd]
  have hM : ∀ j a b, qOdd (τ j t) a * qOdd (τ j t) b
      = ∑ c, (psu2Rule 4 a b c : ℂ) * qOdd (τ j t) c := fun j a b => by
    refine qOdd_mul ?_ a b
    have h1 := congrArg (τ j) htΦ
    simpa using h1
  refine ⟨e, fun x y z => ?_⟩
  have h1 := h.natCast_N_eq_of_div_dim_eq e (fun a b c => (psu2Rule 4 a b c : ℂ)) hε
    (fun j => qOdd (τ j t)) hw hM x y z
  have h2 : psu2Rule 4 (e x) (e y) (e z) = 0 ∨ psu2Rule 4 (e x) (e y) (e z) = 1 := by
    unfold psu2Rule
    split_ifs <;> simp
  rcases h2 with h2 | h2
  · rw [h2] at h1 ⊢
    simpa using h1
  · rw [h2] at h1 ⊢
    have h3 : (ε x * ε y * ε z) * (ε x * ε y * ε z) = 1 := by
      linear_combination ε y * ε y * ε z * ε z * hε x + ε z * ε z * hε y + hε z
    rcases mul_self_eq_one_iff.1 h3 with h4 | h4
    · rw [h4] at h1
      exact_mod_cast h1
    · rw [h4] at h1
      have h5 : ((N x y z + 1 : ℕ) : ℂ) = 0 := by push_cast; rw [h1]; norm_num
      exact absurd (Nat.cast_eq_zero.1 h5) (Nat.succ_ne_zero _)

/-- Modular data with Galois symmetry on five labels, such that the powers of one Galois
permutation carry the unit to every label, have the fusion rule of the integer spins of `SU(2)`
at level `9`. -/
theorem IsCongruenceData.fusionRuleEquiv_psu2Rule_four_of_transitive
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 5) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x, ∃ k : ℕ, (h.perm σ ^ k) one = x) : FusionRuleEquiv N (psu2Rule 4) := by
  obtain ⟨ζ, r, hζ, hr1, hr, hsq, -, hG, hP⟩ := h.exists_eleven_coordinates hcard σ hσ
  exact h.fusionRuleEquiv_psu2Rule_four_of_eleven hcard hζ hr1 hr hsq hG hP

end ModularData

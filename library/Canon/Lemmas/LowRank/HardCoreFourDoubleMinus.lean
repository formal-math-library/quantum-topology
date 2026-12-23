import Canon.Lemmas.LowRank.HardCoreFourDouble
import Canon.Lemmas.LowRank.InvolutionTwist

/-!
# Modular data of rank four with a Galois double transposition: the entry `-1`

Let `N`, `S`, `d`, `θ` be congruence data on four self-dual labels, and let a field automorphism
`σ` have a Galois permutation `π` that exchanges the unit with a label `x` and the two other
labels `a`, `b` with each other.  The entry `S x x` is then `1` or `-1`.  The first case is
`ModularData.IsCongruenceData.false_of_card_eq_four_of_double_transposition_of_S_eq_one`; this
file treats the second: the data are not prime
(`ModularData.IsCongruenceData.false_of_card_eq_four_of_double_transposition_of_S_eq_neg_one`).

With `β = ± 1` the rows of `S` are `(1, d x, d a, d b)`, `(d x, -1, β d b, -β d a)`,
`(d a, β d b, g, k)` and `(d b, -β d a, k, -g)`.  Write `x x = 1 + p x + q a + r b`.

* If `q = r = 0`, the set `{1, x}` is closed under fusion and the block of `S` on it has
  determinant `-1 - (d x)² ≠ 0`: the data are not prime.  If one of `q`, `r` vanishes and the
  other does not, the rows, which are orthogonal and are characters of the fusion rule, give
  `(d a)² = -1` or `(d b)² = -1`; but the dimensions are real.
* `d b ≠ ± d a`: otherwise `d x` is rational, while `σ (d x) = -1 / d x`.
* Every Galois permutation commutes with `π`, so it is one of eight permutations.  Four of them
  force `d b = ± d a` or `g = ± 1`, and `g = ± 1` gives `q = 0` or `r = 0`.  So every Galois
  permutation is `1`, `π` or a square root of `π`, and
  `ModularData.IsCongruenceData.theta_perm_trichotomy` applies: `π` fixes the twists, or their
  squares, or their fifth powers.
* The square of `σ` fixes `S`, changes the sign of `D`, and maps `θ y` to `θ (π y) / θ x` and
  `γ` to `γ / θ x`.  The balancing equation at `(x, x)` and its image give
  `q d a (θ x θ b - θ a) + r d b (θ x θ a - θ b) = 0`.
* `θ x = 1` and `θ b = θ a` cannot both hold: the Gauss sum `γ³ D` would be fixed by the square
  of `σ`, which changes its sign.  And `q d a ≠ ± r d b`: the numbers `d b / d a` and
  `d a / d b` are algebraic integers, so that `q = r` and `d b = ± d a`.
* This leaves two cases.  If `θ x = -1` and `θ b = - θ a`, the balancing equation shows that
  `θ a` is real; then the Gauss sum is real, `γ⁶ = 1`, and the square of `σ` fixes `γ³ = ± 1`,
  which it maps to `- γ³`.  If `θ x` is a primitive fifth root of unity and `θ b / θ a` is its
  square or its cube, then with `c = 1 + θ x + θ x⁴`, a root of `X² - X - 1` and a unit,
  `r d b = c q d a` or `q d a = c r d b`; integrality gives `q = r`, the rows of `S` give
  `(4 + β p) (1 - β p) = 2 q²` or `(4 - β p) (1 + β p) = 2 q²`, and these equations have no
  solutions in natural numbers with `q ≠ 0`.
-/

namespace ModularData

open Finset Matrix

/-- A natural number divides another when their quotient is an algebraic integer. -/
private theorem natCast_dvd_of_isIntegral_div {q r : ℕ} (hr : r ≠ 0)
    (h : IsIntegral ℤ ((q : ℂ) / r)) : r ∣ q := by
  have e : ((q : ℂ) / r) = algebraMap ℚ ℂ ((q : ℚ) / r) := by simp
  rw [e, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective,
    IsIntegrallyClosed.isIntegral_iff] at h
  obtain ⟨n, hn⟩ := h
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have h1 : (q : ℚ) = n * r := by
    rw [eq_div_iff hr'] at hn
    rw [← hn]
    simp
  have h2 : (q : ℤ) = n * r := by exact_mod_cast h1
  exact Int.natCast_dvd_natCast.mp ⟨n, by rw [h2, mul_comm]⟩

/-- Two natural numbers are equal when `r ρ = c q` and `q ρ' = c' r` for algebraic integers
`ρ`, `ρ'` and inverse algebraic integers `c`, `c'`. -/
private theorem natCast_eq_of_isIntegral {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) {c c' ρ ρ' : ℂ}
    (hcc : c * c' = 1) (hc : IsIntegral ℤ c) (hc' : IsIntegral ℤ c') (hρ : IsIntegral ℤ ρ)
    (hρ' : IsIntegral ℤ ρ') (h1 : r * ρ = c * q) (h2 : q * ρ' = c' * r) : q = r := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have e1 : (q : ℂ) / r = c' * ρ := by
    rw [div_eq_iff hr']
    linear_combination (-c') * h1 - q * hcc
  have e2 : (r : ℂ) / q = c * ρ' := by
    rw [div_eq_iff hq']
    linear_combination (-c) * h2 - r * hcc
  exact Nat.dvd_antisymm (natCast_dvd_of_isIntegral_div hq (e2 ▸ hc.mul hρ'))
    (natCast_dvd_of_isIntegral_div hr (e1 ▸ hc'.mul hρ))

/-- The equation `(4 + s p) (1 - s p) = 2 q²` has no solution in natural numbers with
`q ≠ 0` and `s = ± 1`. -/
private theorem false_of_mul_eq_two_mul_sq {p q : ℕ} (hq : q ≠ 0) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (h : (4 + (p : ℂ) * s) * (1 - p * s) = 2 * (q : ℂ) ^ 2) : False := by
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hp0 : (0 : ℤ) ≤ p := by positivity
  rcases hs with rfl | rfl
  · have h' : ((4 : ℤ) + p) * (1 - p) = 2 * (q : ℤ) ^ 2 := by
      have : ((4 : ℂ) + p) * (1 - p) = 2 * (q : ℂ) ^ 2 := by linear_combination h
      exact_mod_cast this
    have hp3 : (p : ℤ) ≤ 0 := by nlinarith
    have hp' : (p : ℤ) = 0 := le_antisymm hp3 hp0
    rw [hp'] at h'
    have hq2 : (q : ℤ) ≤ 1 := by nlinarith
    have hq' : (q : ℤ) = 1 := le_antisymm hq2 hq1
    rw [hq'] at h'
    norm_num at h'
  · have h' : ((4 : ℤ) - p) * (1 + p) = 2 * (q : ℤ) ^ 2 := by
      have : ((4 : ℂ) - p) * (1 + p) = 2 * (q : ℂ) ^ 2 := by linear_combination h
      exact_mod_cast this
    have hp3 : (p : ℤ) ≤ 3 := by nlinarith
    have hq2 : (q : ℤ) ≤ 2 := by nlinarith
    have hp4 : p ≤ 3 := by exact_mod_cast hp3
    have hq4 : q ≤ 2 := by exact_mod_cast hq2
    interval_cases p <;> interval_cases q <;> norm_num at h'

/-- For the rows `(1, d₁, d₂, d₃)`, `(d₁, -1, β d₃, -β d₂)`, `(d₂, β d₃, g, k)`,
`(d₃, -β d₂, k, -g)` with `β = ± 1` and the product `x x = 1 + p x + r b` of the second label
with itself, in which the fourth label occurs and the third does not: orthogonality of the
first row to the last two and the character equations of the rows give `d₂ ^ 2 = -1`. -/
private theorem sq_eq_neg_one_of_first_absent {d1 d2 d3 g k β p r : ℂ} (hβ : β * β = 1)
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (hr : r ≠ 0) (hd : 1 + d1 ^ 2 ≠ 0)
    (O02 : d2 + β * d1 * d3 + g * d2 + k * d3 = 0)
    (O03 : d3 - β * d1 * d2 + k * d2 - g * d3 = 0)
    (C0 : d1 ^ 2 = 1 + p * d1 + r * d3)
    (C1 : 1 = d1 * (d1 - p - r * β * d2))
    (C3 : d2 ^ 2 = d3 * (d3 - p * β * d2 - r * g)) : d2 ^ 2 = -1 := by
  have e1 : d3 = β * d1 * d2 := by grind
  subst e1
  have e2 : k = g * β * d1 := by grind
  subst e2
  have e3 : g = -1 := by grind
  subst e3
  grind

/-- For the rows `(1, d₁, d₂, d₃)`, `(d₁, -1, β d₃, -β d₂)`, `(d₂, β d₃, g, k)`,
`(d₃, -β d₂, k, -g)` with `β = ± 1` and the product `x x = 1 + p x + q a` of the second label
with itself, in which the third label occurs and the fourth does not: orthogonality of the
first row to the last two and the character equations of the rows give `d₃ ^ 2 = -1`. -/
private theorem sq_eq_neg_one_of_second_absent {d1 d2 d3 g k β p q : ℂ} (hβ : β * β = 1)
    (h1 : d1 ≠ 0) (h3 : d3 ≠ 0) (hq : q ≠ 0) (hd : 1 + d1 ^ 2 ≠ 0)
    (O02 : d2 + β * d1 * d3 + g * d2 + k * d3 = 0)
    (O03 : d3 - β * d1 * d2 + k * d2 - g * d3 = 0)
    (C0 : d1 ^ 2 = 1 + p * d1 + q * d2)
    (C1 : 1 = d1 * (d1 - p + q * β * d3))
    (C2 : d3 ^ 2 = d2 * (d2 + p * β * d3 + q * g)) : d3 ^ 2 = -1 := by
  have e1 : d2 = -β * d1 * d3 := by grind
  subst e1
  have e2 : k = g * β * d1 := by grind
  subst e2
  have e3 : g = 1 := by grind
  subst e3
  grind

/-- For the rows `(1, d₁, d₂, d₃)`, `(d₁, -1, β d₃, -β d₂)` with `β = ± 1`, `d₃ = κ d₂` and
`κ = ± 1`, and the product `x x = 1 + p x + q a + r b`: the character equations of the two rows
give a linear equation for `d₁` with integer coefficients. -/
private theorem mul_sub_eq_of_eq_mul {d1 d2 d3 β κ p q r : ℂ} (hβ : β * β = 1)
    (hκ : κ * κ = 1) (h2 : d2 ≠ 0) (hd3 : d3 = κ * d2)
    (C0 : d1 ^ 2 = 1 + p * d1 + q * d2 + r * d3)
    (C1 : 1 = d1 * (d1 - p + q * β * d3 - r * β * d2)) :
    d1 * (q - κ * r) = -β * κ * (q + κ * r) := by
  subst hd3
  grind

/-- For the rows `(1, d₁, d₂, d₃)`, `(d₁, -1, β d₃, -β d₂)`, `(d₂, β d₃, 1, k)`,
`(d₃, -β d₂, k, -1)` with `β = ± 1` and the product `x x = 1 + p x + q a + r b`: orthogonality
of the first row to the last two and the character equations of the first two rows give
`r = 0`. -/
private theorem eq_zero_of_corner_eq_one {d1 d2 d3 k β p q r : ℂ} (hβ : β * β = 1) (h2 : d2 ≠ 0)
    (h3 : d3 ≠ 0) (hd : 1 + d1 ^ 2 ≠ 0)
    (O02 : d2 + β * d1 * d3 + 1 * d2 + k * d3 = 0)
    (O03 : d3 - β * d1 * d2 + k * d2 - 1 * d3 = 0)
    (C0 : d1 ^ 2 = 1 + p * d1 + q * d2 + r * d3)
    (C1 : 1 = d1 * (d1 - p + q * β * d3 - r * β * d2)) : r = 0 := by
  have e1 : k = β * d1 := by grind
  subst e1
  have e2 : d2 = -β * d1 * d3 := by grind
  subst e2
  grind

/-- For the rows `(1, d₁, d₂, d₃)`, `(d₁, -1, β d₃, -β d₂)`, `(d₂, β d₃, -1, k)`,
`(d₃, -β d₂, k, 1)` with `β = ± 1` and the product `x x = 1 + p x + q a + r b`: orthogonality
of the first row to the last two and the character equations of the first two rows give
`q = 0`. -/
private theorem eq_zero_of_corner_eq_neg_one {d1 d2 d3 k β p q r : ℂ} (hβ : β * β = 1) (h2 : d2 ≠ 0)
    (h3 : d3 ≠ 0) (hd : 1 + d1 ^ 2 ≠ 0)
    (O02 : d2 + β * d1 * d3 + (-1) * d2 + k * d3 = 0)
    (O03 : d3 - β * d1 * d2 + k * d2 - (-1) * d3 = 0)
    (C0 : d1 ^ 2 = 1 + p * d1 + q * d2 + r * d3)
    (C1 : 1 = d1 * (d1 - p + q * β * d3 - r * β * d2)) : q = 0 := by
  have e1 : k = -β * d1 := by grind
  subst e1
  have e2 : d3 = β * d1 * d2 := by grind
  subst e2
  grind

/-- For the rows `(1, d₁, d₂, d₃)`, `(d₁, -1, β d₃, -β d₂)`, `(d₂, β d₃, g, k)`,
`(d₃, -β d₂, k, -g)` with `β = ± 1`, `d₃ = c d₂` for a root `c` of `X ^ 2 - X - 1`, and the
product `x x = 1 + p x + q a + q b`: orthogonality and the character equations give
`d₁ = -β (2 c + 1)`, `g = 2 c + 1`, `k = 1`, `d₂ (1 - β p) = 2 q c` and
`(2 c + 1) (4 + β p) = q c ^ 2 d₂`, hence `(4 + β p) (1 - β p) = 2 q ^ 2`. -/
private theorem mul_eq_two_mul_sq_of_golden {d1 d2 d3 g k β c p q : ℂ} (hβ : β * β = 1)
    (hc : c ^ 2 = c + 1) (h2 : d2 ≠ 0) (hq : q ≠ 0) (hd3 : d3 = c * d2)
    (O02 : d2 + β * d1 * d3 + g * d2 + k * d3 = 0)
    (O03 : d3 - β * d1 * d2 + k * d2 - g * d3 = 0)
    (C0 : d1 ^ 2 = 1 + p * d1 + q * d2 + q * d3)
    (C1 : 1 = d1 * (d1 - p + q * β * d3 - q * β * d2))
    (C2 : d3 ^ 2 = d2 * (d2 + p * β * d3 + q * g + q * k)) :
    (4 + p * β) * (1 - p * β) = 2 * q ^ 2 := by
  subst hd3
  have s1 : d1 = -β * (2 * c + 1) := by grind
  subst s1
  have s2 : g = 2 * c + 1 := by grind
  have s2' : k = 1 := by grind
  subst s2 s2'
  have s3 : d2 * (1 - p * β) = 2 * q * c := by grind
  have s4 : (2 * c + 1) * (4 + p * β) = q * c ^ 2 * d2 := by grind
  grind

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Congruence data on four self-dual labels for which some field automorphism exchanges the
unit with a label `x` and the two other labels with each other, with `S x x = -1`, are not
prime. -/
theorem false_of_card_eq_four_of_double_transposition_of_S_eq_neg_one
    (h : IsCongruenceData N dual one S d θ D γ) (hp : IsPrimeData N one S)
    (hcard : Fintype.card I = 4) (hsd : ∀ x, dual x = x)
    {σ : ℂ ≃+* ℂ} {π : Equiv.Perm I} {ε : I → ℂ} (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hσ : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) {x a b : I} (hx : x ≠ one)
    (ha : a ≠ one) (hb : b ≠ one) (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b)
    (hπ1 : π one = x) (hπx : π x = one) (hπa : π a = b) (hπb : π b = a) (hxx : S x x = -1) :
    False := by
  have hsum : ∀ f : I → ℂ, ∑ v, f v = f one + f x + f a + f b :=
    sum_eq_of_card_eq_four hcard hx ha hb hax hbx hab
  have hfour : ∀ z, z = one ∨ z = x ∨ z = a ∨ z = b :=
    eq_or_eq_of_card_eq_four hcard hx ha hb hax hbx hab
  have hD := h.D_ne_zero
  have h1 := h.pre.hd x
  have h2 := h.pre.hd a
  have h3 := h.pre.hd b
  -- the dimensions are real
  have hre : ∀ y, 1 + d y ^ 2 ≠ 0 := fun y h0 => by
    have hre : d y = ((d y).re : ℂ) := (Complex.conj_eq_iff_re.mp (h.conj_dim y)).symm
    rw [hre] at h0
    have h0' : (1 : ℝ) + (d y).re ^ 2 = 0 := by exact_mod_cast h0
    nlinarith [sq_nonneg (d y).re]
  -- the signs
  have e00 : ε one * ε one = 1 := by rcases hε one with e | e <;> rw [e] <;> norm_num
  have eaa : ε a * ε a = 1 := by rcases hε a with e | e <;> rw [e] <;> norm_num
  have g1 := h.galois_S_one hε hσ x
  rw [hπ1, hπx, h.pre.hd1, hxx, mul_one] at g1
  have g2 := h.galois_S_one hε hσ a
  rw [hπ1, hπa] at g2
  have g3 := h.galois_S_one hε hσ b
  rw [hπ1, hπb] at g3
  have g4 := h.galois_symm hσ a x
  rw [hπx, hπa, h.pre.hone, h.pre.hsymm b x, g3] at g4
  have g5 := h.galois_symm hσ a b
  rw [hπb, hπa] at g5
  have eab : ε a * ε b = -1 := by
    have h' : (ε x - ε a * (ε one * ε b)) * d a = 0 := by linear_combination g4
    have h'' : ε x = ε a * (ε one * ε b) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h2)
    rw [h''] at g1
    linear_combination -g1 - (ε a * ε b) * e00
  have eb : ε b = -ε a := by linear_combination ε a * eab - ε b * eaa
  -- the entries of the `S`-matrix
  obtain ⟨β, hβ, hββ, hxa, hxb⟩ : ∃ β : ℂ, (β = 1 ∨ β = -1) ∧ β * β = 1 ∧ S x a = β * d b ∧
      S x b = -β * d a := by
    refine ⟨ε one * ε a, ?_, by linear_combination ε a * ε a * e00 + eaa, g2, by
      rw [g3, eb]; ring⟩
    rcases hε one with e | e <;> rcases hε a with e' | e' <;> rw [e, e'] <;> norm_num
  have hbb : S b b = -S a a := by
    rw [eb] at g5
    linear_combination -ε a * g5 - (S b b + S a a) * eaa
  have hS1 : ∀ y, S one y = d y := fun y => by rw [h.pre.hsymm, h.pre.hone]
  have hax' : S a x = β * d b := by rw [h.pre.hsymm, hxa]
  have hbx' : S b x = -β * d a := by rw [h.pre.hsymm, hxb]
  have hba : S b a = S a b := h.pre.hsymm b a
  -- orthogonality of the rows
  have O02 : d a + β * d x * d b + S a a * d a + S a b * d b = 0 := by
    have R := h.sum_S_mul_S one a
    rw [hsum, hsd, if_neg ha.symm] at R
    simp only [hS1, hxa, hba, h.pre.hd1, one_mul] at R
    linear_combination R
  have O03 : d b - β * d x * d a + S a b * d a - S a a * d b = 0 := by
    have R := h.sum_S_mul_S one b
    rw [hsum, hsd, if_neg hb.symm] at R
    simp only [hS1, hxb, hbb, h.pre.hd1, one_mul] at R
    linear_combination R
  -- the rows are characters: the products with `x x`
  have hN1 : N x x one = 1 := by
    have := h.pre.hN1 x
    rwa [hsd] at this
  have C : ∀ j, S j x * S j x = d j * (S j one + N x x x * S j x + N x x a * S j a
      + N x x b * S j b) := fun j => by
    have := h.pre.hS j x x
    rw [hsum, hN1, Nat.cast_one, one_mul] at this
    exact this
  have C0 : d x ^ 2 = 1 + N x x x * d x + N x x a * d a + N x x b * d b := by
    have := C one
    simp only [hS1, h.pre.hd1, one_mul] at this
    linear_combination this
  have C1 : 1 = d x * (d x - N x x x + N x x a * β * d b - N x x b * β * d a) := by
    have := C x
    simp only [hxx, hxa, hxb, h.pre.hone] at this
    linear_combination this
  have C2 : d b ^ 2 = d a * (d a + N x x x * β * d b + N x x a * S a a + N x x b * S a b) := by
    have := C a
    simp only [hax', h.pre.hone] at this
    linear_combination this - (d b ^ 2) * hββ
  have C3 : d a ^ 2 = d b * (d b - N x x x * β * d a + N x x a * S a b - N x x b * S a a) := by
    have := C b
    simp only [hbx', h.pre.hone, hba, hbb] at this
    linear_combination this - (d a ^ 2) * hββ
  -- the labels `a` and `b` occur in the square of `x`
  have hq : N x x a ≠ 0 := by
    intro hq0
    by_cases hr0 : N x x b = 0
    · -- the set `{one, x}` is closed under fusion and its block is invertible
      have hK : ∀ i j l : I, i ∈ ({one, x} : Finset I) → j ∈ ({one, x} : Finset I) →
          N i j l ≠ 0 → l ∈ ({one, x} : Finset I) := by
        intro i j l hi hj hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj ⊢
        have hone : ∀ y, N one y l ≠ 0 → l = y := fun y hy => by
          by_contra hne
          exact hy (by rw [h.N_one_left, if_neg (Ne.symm hne)])
        rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] at hl
        · exact Or.inl (hone one hl)
        · exact Or.inr (hone x hl)
        · rw [h.pre.hcomm] at hl
          exact Or.inr (hone x hl)
        · rcases hfour l with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hq0 hl
          · exact absurd hr0 hl
      have hdet : (Matrix.of fun i j : ({one, x} : Finset I) => S i j).det ≠ 0 := by
        rw [det_block_pair S hx.symm, hS1, hS1, h.pre.hone, h.pre.hd1, hxx]
        intro h0
        exact hre x (by linear_combination -h0)
      rcases hp {one, x} (by simp) hK (isUnit_iff_ne_zero.mpr hdet) with h' | h'
      · exact hx (h' x (by simp))
      · have := h' a
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e
        · exact ha e
        · exact hax e
    · rw [hq0] at C0 C1
      refine hre a (?_ : 1 + d a ^ 2 = 0)
      have := sq_eq_neg_one_of_first_absent (p := N x x x) (r := N x x b) hββ h1 h2
        (Nat.cast_ne_zero.mpr hr0) (hre x) O02 O03 (by linear_combination C0)
        (by linear_combination C1) (by rw [hq0] at C3; linear_combination C3)
      linear_combination this
  have hr : N x x b ≠ 0 := by
    intro hr0
    rw [hr0] at C0 C1
    refine hre b (?_ : 1 + d b ^ 2 = 0)
    have := sq_eq_neg_one_of_second_absent (p := N x x x) (q := N x x a) hββ h1 h3
      (Nat.cast_ne_zero.mpr hq) (hre x) O02 O03 (by linear_combination C0)
      (by linear_combination C1) (by rw [hr0] at C2; linear_combination C2)
    linear_combination this
  have hq' : (N x x a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hr' : (N x x b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hfix : ∀ z : ℂ, z = 1 ∨ z = -1 → σ z = z := fun z hz => by
    rcases hz with rfl | rfl <;> simp
  -- the dimensions of `a` and `b` have different squares
  have hA : ∀ κ : ℂ, κ = 1 ∨ κ = -1 → d b ≠ κ * d a := by
    intro κ hκ hd3
    have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
    have key := mul_sub_eq_of_eq_mul hββ hκκ h2 hd3 C0 C1
    have hσd := h.galois_dim_eq_div hσ x
    rw [hπ1, hxx] at hσd
    have hσkey := congrArg σ key
    simp only [map_mul, map_sub, map_add, map_neg, map_natCast, hfix β hβ, hfix κ hκ] at hσkey
    have h' : (σ (d x) - d x) * (N x x a - κ * N x x b) = 0 := by linear_combination hσkey - key
    rcases mul_eq_zero.mp h' with e | e
    · rw [hσd] at e
      refine hre x ?_
      field_simp at e
      linear_combination -e
    · have e' : (N x x a : ℂ) = κ * N x x b := by linear_combination e
      rw [e'] at key
      have : (κ * N x x b : ℂ) = 0 := by
        have hβ0 : β ≠ 0 := by rcases hβ with rfl | rfl <;> norm_num
        have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
        have h'' : β * κ * (2 * (κ * N x x b)) = 0 := by linear_combination key
        have := (mul_eq_zero.mp h'').resolve_left (mul_ne_zero hβ0 hκ0)
        linear_combination this / 2
      rw [← e'] at this
      exact hq' this
  have hg1 : S a a ≠ 1 := by
    intro hg
    rw [hg] at O02 O03
    exact hr' (eq_zero_of_corner_eq_one (k := S a b) hββ h2 h3 (hre x)
      (by linear_combination O02) (by linear_combination O03) C0 C1)
  have hg2 : S a a ≠ -1 := by
    intro hg
    rw [hg] at O02 O03
    exact hq' (eq_zero_of_corner_eq_neg_one (k := S a b) hββ h2 h3 (hre x)
      (by linear_combination O02) (by linear_combination O03) C0 C1)
  -- the square of `σ` changes the sign of `D` and fixes the `S`-matrix
  have hππ : ∀ y, π (π y) = y := fun y => by
    rcases hfour y with rfl | rfl | rfl | rfl
    · rw [hπ1, hπx]
    · rw [hπx, hπ1]
    · rw [hπa, hπb]
    · rw [hπb, hπa]
  have hεε : ∀ y, ε y * ε (π y) = -1 := fun y => by
    rcases hfour y with rfl | rfl | rfl | rfl
    · rw [hπ1]; exact g1.symm
    · rw [hπx, mul_comm]; exact g1.symm
    · rw [hπa]; exact eab
    · rw [hπb, mul_comm]; exact eab
  have hτS : ∀ u v, σ (σ (S u v / D)) = -(S u v / D) := fun u v => by
    rw [galois_mul hσ hε hσ, hεε, hππ, neg_one_mul]
  have hτD : σ (σ D) = -D := by
    have := hτS one one
    rw [hS1, h.pre.hd1, one_div, map_inv₀, map_inv₀] at this
    rw [← inv_inv (σ (σ D)), this, inv_neg, inv_inv]
  have hτ : ∀ u v, σ (σ (S u v)) = S u v := fun u v => by
    have h' : S u v = S u v / D * D := by field_simp
    rw [h', map_mul, map_mul, hτS, hτD]
    ring
  have hτd : ∀ y, σ (σ (d y)) = d y := fun y => by rw [← h.pre.hone y, hτ]
  -- the square of `σ` on the twists
  have hT : ∀ y, σ (σ (θ y / γ)) = θ (π y) / γ := fun y => by
    have := h.galois_perm_twist σ y
    rwa [h.perm_eq hσ] at this
  have hτθ : ∀ y, σ (σ (θ y)) = θ (π y) / θ x := fun y => by
    have := h.galois_theta hT y
    rwa [hπ1] at this
  have hτγ : σ (σ γ) = γ / θ x := by
    have := h.galois_gamma hT
    rwa [hπ1] at this
  have hθx := h.pre.hθ0 x
  have hθa := h.pre.hθ0 a
  -- the balancing equation at `(x, x)` and its image
  have B : -(θ x ^ 2) = 1 + N x x x * (θ x * d x) + N x x a * (θ a * d a)
      + N x x b * (θ b * d b) := by
    have := h.pre.hθ x x
    rw [hsum, hN1, Nat.cast_one, one_mul, h.pre.hθ1, h.pre.hd1, hxx] at this
    linear_combination this
  have B' : -1 = θ x ^ 2 + N x x x * (θ x * d x) + N x x a * (θ x * θ b * d a)
      + N x x b * (θ x * θ a * d b) := by
    have := congrArg (fun z => σ (σ z)) B
    simp only [map_neg, map_pow, map_add, map_mul, map_one, map_natCast, hτθ, hτd, hπx, hπa,
      hπb, h.pre.hθ1] at this
    field_simp at this
    linear_combination this
  have E : N x x a * d a * (θ x * θ b - θ a) + N x x b * d b * (θ x * θ a - θ b) = 0 := by
    linear_combination B - B'
  -- every Galois permutation is the identity, `π` or a square root of `π`
  have hπσ := h.perm_eq hσ
  have hperm : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ = 1 ∨ h.perm ψ = π ∨ h.perm ψ ^ 2 = π := by
    intro ψ
    have hcomm : ∀ y, π (h.perm ψ y) = h.perm ψ (π y) := fun y => by
      have := h.perm_comm σ ψ
      rw [hπσ] at this
      exact Equiv.Perm.congr_fun this y
    have hs : ∀ y, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ S (h.perm ψ one) y = s * d (h.perm ψ y) :=
      fun y => ⟨h.sign ψ one * h.sign ψ y, by
        rcases h.sign_eq_one_or ψ one with e | e <;> rcases h.sign_eq_one_or ψ y with e' | e' <;>
          rw [e, e'] <;> norm_num,
        h.galois_S_one (h.sign_eq_one_or ψ) (h.galois_perm ψ) y⟩
    have hρx : h.perm ψ x = π (h.perm ψ one) := by rw [hcomm, hπ1]
    have hρb : h.perm ψ b = π (h.perm ψ a) := by rw [hcomm, hπa]
    have hinj := (h.perm ψ).injective
    rcases hfour (h.perm ψ one) with e1 | e1 | e1 | e1 <;>
      rcases hfour (h.perm ψ a) with e2 | e2 | e2 | e2 <;> rw [e1] at hρx <;> rw [e2] at hρb
    · exact absurd (hinj (e2.trans e1.symm)) ha
    · rw [hπ1] at hρx
      exact absurd (hinj (e2.trans hρx.symm)) hax
    · rw [hπ1] at hρx
      rw [hπa] at hρb
      refine Or.inl (Equiv.ext fun y => ?_)
      rcases hfour y with rfl | rfl | rfl | rfl
      · exact e1
      · exact hρx
      · exact e2
      · exact hρb
    · obtain ⟨s, hs1, hs2⟩ := hs a
      rw [e1, e2, hS1] at hs2
      refine absurd ?_ (hA s hs1)
      have hss : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      linear_combination (-s) * hs2 - d b * hss
    · rw [hπx] at hρx
      exact absurd (hinj (e2.trans hρx.symm)) hax
    · exact absurd (hinj (e2.trans e1.symm)) ha
    · obtain ⟨s, hs1, hs2⟩ := hs a
      rw [e1, e2, hxa] at hs2
      refine absurd ?_ (hA (β * s) ?_)
      · linear_combination β * hs2 - d b * hββ
      · rcases hβ with rfl | rfl <;> rcases hs1 with rfl | rfl <;> norm_num
    · rw [hπx] at hρx
      rw [hπb] at hρb
      refine Or.inr (Or.inl (Equiv.ext fun y => ?_))
      rcases hfour y with rfl | rfl | rfl | rfl
      · rw [e1, hπ1]
      · rw [hρx, hπx]
      · rw [e2, hπa]
      · rw [hρb, hπb]
    · obtain ⟨s, hs1, hs2⟩ := hs a
      rw [e1, e2, h.pre.hd1, mul_one] at hs2
      rcases hs1 with rfl | rfl
      · exact absurd hs2 hg1
      · exact absurd hs2 hg2
    · rw [hπa] at hρx
      rw [hπx] at hρb
      refine Or.inr (Or.inr (Equiv.ext fun y => ?_))
      rw [pow_two, Equiv.Perm.mul_apply]
      rcases hfour y with rfl | rfl | rfl | rfl
      · rw [e1, e2, hπ1]
      · rw [hρx, hρb, hπx]
      · rw [e2, hρx, hπa]
      · rw [hρb, e1, hπb]
    · exact absurd (hinj (e2.trans e1.symm)) ha
    · rw [hπa] at hρx
      exact absurd (hinj (e2.trans hρx.symm)) hax
    · rw [hπb] at hρx
      rw [hπ1] at hρb
      refine Or.inr (Or.inr (Equiv.ext fun y => ?_))
      rw [pow_two, Equiv.Perm.mul_apply]
      rcases hfour y with rfl | rfl | rfl | rfl
      · rw [e1, hρb, hπ1]
      · rw [hρx, e2, hπx]
      · rw [e2, e1, hπa]
      · rw [hρb, hρx, hπb]
    · rw [hπb] at hρx
      rw [hπx] at hρb
      obtain ⟨s, hs1, hs2⟩ := hs b
      rw [e1, hρb, h.pre.hd1, mul_one, hbb] at hs2
      rcases hs1 with rfl | rfl
      · exact absurd (by linear_combination -hs2) hg2
      · exact absurd (by linear_combination -hs2) hg1
    · rw [hπb] at hρx
      exact absurd (hinj (e2.trans hρx.symm)) hax
    · exact absurd (hinj (e2.trans e1.symm)) ha
  have hπ2 : π ^ 2 = 1 := Equiv.ext fun y => by
    rw [pow_two, Equiv.Perm.mul_apply, hππ, Equiv.Perm.one_apply]
  have htri := h.theta_perm_trichotomy σ (by rw [hπσ]; exact hπ2) (by rw [hπσ]; exact hperm)
  rw [hπσ] at htri
  -- the Gauss sum
  have hcube : γ ^ 3 * D = 1 + d x ^ 2 * θ x + d a ^ 2 * θ a + d b ^ 2 * θ b := by
    have := h.cube
    rw [hsum, h.pre.hd1, h.pre.hθ1] at this
    linear_combination this
  have hγD : γ ^ 3 * D ≠ 0 := mul_ne_zero (pow_ne_zero 3 h.gamma_ne_zero) hD
  -- the permutation `π` moves a twist
  have hfix1 : ¬(θ x = 1 ∧ θ b = θ a) := by
    rintro ⟨e1, e2⟩
    have := congrArg (fun z => σ (σ z)) hcube
    simp only [map_mul, map_pow, map_add, map_one, hτγ, hτD, hτd, hτθ, hπa, e1, e2,
      div_one] at this
    rw [e1, e2] at hcube
    exact hγD (by linear_combination (1 / 2 : ℂ) * hcube - (1 / 2 : ℂ) * this)
  -- the quotients of the dimensions of `a` and `b` are algebraic integers
  have hβi : IsIntegral ℤ β := by
    rcases hβ with rfl | rfl
    · exact isIntegral_one
    · exact isIntegral_one.neg
  have hρ : IsIntegral ℤ (d b / d a) := by
    have := h.isIntegral_div_dim a x
    rw [hax'] at this
    have h' : d b / d a = β * (β * d b / d a) := by
      field_simp
      linear_combination (-1 : ℂ) * hββ
    rw [h']
    exact hβi.mul this
  have hρ' : IsIntegral ℤ (d a / d b) := by
    have := h.isIntegral_div_dim b x
    rw [hbx'] at this
    have h' : d a / d b = -β * (-β * d a / d b) := by
      field_simp
      linear_combination (-1 : ℂ) * hββ
    rw [h']
    exact hβi.neg.mul this
  have hQ : ∀ κ : ℂ, κ = 1 ∨ κ = -1 → (N x x a : ℂ) * d a ≠ κ * N x x b * d b := by
    intro κ hκ e
    have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
    have hκi : IsIntegral ℤ κ := by
      rcases hκ with rfl | rfl
      · exact isIntegral_one
      · exact isIntegral_one.neg
    have hqr : N x x a = N x x b := by
      refine natCast_eq_of_isIntegral hq hr hκκ hκi hκi hρ hρ' ?_ ?_
      · field_simp
        linear_combination (-κ) * e - (N x x b * d b) * hκκ
      · field_simp
        linear_combination e
    rw [hqr] at e
    have h' : (N x x b : ℂ) * (d a - κ * d b) = 0 := by linear_combination e
    have := (mul_eq_zero.mp h').resolve_left hr'
    exact hA κ hκ (by linear_combination (-κ) * this - d b * hκκ)
  rcases htri with t | t | t
  · -- `π` fixes the twists
    refine hfix1 ⟨?_, ?_⟩
    · have := t one
      rwa [hπ1, h.pre.hθ1] at this
    · have := t a
      rwa [hπa] at this
  · -- `π` fixes the squares of the twists
    have t1 := t one
    rw [hπ1, h.pre.hθ1, one_pow] at t1
    have t2 := t a
    rw [hπa] at t2
    rcases eq_or_eq_neg_of_sq_eq_sq (θ x) 1 (by rw [t1, one_pow]) with e1 | e1 <;>
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ t2 with e2 | e2
    · exact hfix1 ⟨e1, e2⟩
    · rw [e1, e2] at E
      refine hQ 1 (Or.inl rfl) ?_
      have h' : θ a * (N x x a * d a - N x x b * d b) = 0 := by linear_combination E / (-2)
      have := (mul_eq_zero.mp h').resolve_left hθa
      linear_combination this
    · rw [e1, e2] at E
      refine hQ (-1) (Or.inr rfl) ?_
      have h' : θ a * (N x x a * d a + N x x b * d b) = 0 := by linear_combination E / (-2)
      have := (mul_eq_zero.mp h').resolve_left hθa
      linear_combination this
    · -- `θ x = -1` and `θ b = - θ a`: the twists are real
      rw [e1, e2] at B
      have hB : θ a * (N x x a * d a - N x x b * d b) = N x x x * d x - 2 := by
        linear_combination (-1 : ℂ) * B
      by_cases hz : (N x x a : ℂ) * d a - N x x b * d b = 0
      · exact hQ 1 (Or.inl rfl) (by linear_combination hz)
      · have hconj := congrArg (starRingEnd ℂ) hB
        simp only [map_mul, map_sub, map_natCast, map_ofNat, h.conj_dim] at hconj
        have hθr : (starRingEnd ℂ) (θ a) = θ a := by
          have h' : ((starRingEnd ℂ) (θ a) - θ a) * (N x x a * d a - N x x b * d b) = 0 := by
            linear_combination hconj - hB
          exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hz)
        rw [e1, e2] at hcube
        have hc := congrArg (starRingEnd ℂ) hcube
        simp only [map_mul, map_pow, map_add, map_neg, map_one, h.conj_gamma, h.conj_D,
          h.conj_dim, hθr] at hc
        have hγ := h.gamma_ne_zero
        have h6 : (γ ^ 3) ^ 2 = 1 := by
          have h' : γ⁻¹ ^ 3 * D = γ ^ 3 * D := by rw [hc, hcube]
          have h'' := mul_right_cancel₀ hD h'
          field_simp at h''
          linear_combination -h''
        have hτ3 : σ (σ (γ ^ 3)) = -γ ^ 3 := by
          rw [map_pow, map_pow, hτγ, e1]
          ring
        rcases eq_or_eq_neg_of_sq_eq_sq (γ ^ 3) 1 (by rw [h6, one_pow]) with e3 | e3
        · rw [e3] at hτ3
          norm_num at hτ3
        · rw [e3] at hτ3
          norm_num at hτ3
  · -- `π` fixes the fifth powers of the twists
    have t1 := t one
    rw [hπ1, h.pre.hθ1, one_pow] at t1
    have t2 := t a
    rw [hπa] at t2
    by_cases e1 : θ x = 1
    · rw [e1] at E
      have h' : (θ b - θ a) * (N x x a * d a - N x x b * d b) = 0 := by linear_combination E
      rcases mul_eq_zero.mp h' with e2 | e2
      · exact hfix1 ⟨e1, sub_eq_zero.mp e2⟩
      · exact hQ 1 (Or.inl rfl) (by linear_combination e2)
    · -- `θ x` is a primitive fifth root of unity
      have hprim : IsPrimitiveRoot (θ x) 5 := by
        have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        have := orderOf_eq_prime t1 e1
        rw [← this]
        exact IsPrimitiveRoot.orderOf (θ x)
      have hη : (θ b / θ a) ^ 5 = 1 := by rw [div_pow, t2, div_self (pow_ne_zero 5 hθa)]
      obtain ⟨i, hi, hiη⟩ := hprim.eq_pow_of_pow_eq_one hη
      have hb' : θ b = θ x ^ i * θ a := by rw [hiη, div_mul_cancel₀ _ hθa]
      have hΦ : 1 + θ x + θ x ^ 2 + θ x ^ 3 + θ x ^ 4 = 0 := by
        have h' : (θ x - 1) * (1 + θ x + θ x ^ 2 + θ x ^ 3 + θ x ^ 4) = 0 := by
          linear_combination t1
        exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr e1)
      have hsq : θ x ^ 2 ≠ 1 := fun h2' =>
        e1 (by linear_combination t1 - (θ x ^ 3 + θ x) * h2')
      -- the golden ratio
      obtain ⟨c, hc⟩ : ∃ c : ℂ, c = 1 + θ x + θ x ^ 4 := ⟨_, rfl⟩
      have hcc : c ^ 2 = c + 1 := by
        rw [hc]
        linear_combination hΦ + (θ x ^ 3 + 2) * t1
      have hθi : IsIntegral ℤ (θ x) :=
        IsIntegral.of_pow (by norm_num : 0 < 5) (t1 ▸ isIntegral_one)
      have hci : IsIntegral ℤ c := hc ▸ (isIntegral_one.add hθi).add (hθi.pow 4)
      have hci' : IsIntegral ℤ (c - 1) := hci.sub isIntegral_one
      have hcc' : c * (c - 1) = 1 := by linear_combination hcc
      rw [hb'] at E
      interval_cases i
      · refine hQ (-1) (Or.inr rfl) ?_
        have h' : θ a * (θ x - 1) * (N x x a * d a + N x x b * d b) = 0 := by
          linear_combination E
        have := (mul_eq_zero.mp h').resolve_left (mul_ne_zero hθa (sub_ne_zero.mpr e1))
        linear_combination this
      · have h' : (N x x a : ℂ) * d a * θ a * (θ x ^ 2 - 1) = 0 := by linear_combination E
        exact hsq (sub_eq_zero.mp
          ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (mul_ne_zero hq' h2) hθa)))
      · -- `θ b = θ x ^ 2 * θ a`
        have hX0 : (N x x a : ℂ) * d a * (θ x ^ 2 + θ x + 1) - N x x b * d b * θ x = 0 := by
          have h' : θ a * (θ x - 1) * (N x x a * d a * (θ x ^ 2 + θ x + 1)
              - N x x b * d b * θ x) = 0 := by linear_combination E
          exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hθa (sub_ne_zero.mpr e1))
        have hX : (N x x b : ℂ) * d b = c * (N x x a * d a) := by
          linear_combination (-θ x ^ 4) * hX0
            - (N x x b * d b - N x x a * d a * (θ x + 1)) * t1 - (N x x a * d a) * hc
        have hqr : N x x a = N x x b := by
          refine natCast_eq_of_isIntegral hq hr hcc' hci hci' hρ hρ' ?_ ?_
          · field_simp
            linear_combination hX
          · field_simp
            linear_combination (-(c - 1)) * hX - (N x x a * d a) * hcc'
        rw [← hqr] at hX C0 C1 C2
        have hd3 : d b = c * d a := by
          have h' : (N x x a : ℂ) * (d b - c * d a) = 0 := by linear_combination hX
          have := (mul_eq_zero.mp h').resolve_left hq'
          linear_combination this
        exact false_of_mul_eq_two_mul_sq hq hβ
          (mul_eq_two_mul_sq_of_golden hββ hcc h2 hq' hd3 O02 O03 C0 C1 C2)
      · -- `θ b = θ x ^ 3 * θ a`
        have hX0 : (N x x a : ℂ) * d a * (θ x ^ 2 + 1) - N x x b * d b * θ x = 0 := by
          have h' : θ a * (θ x ^ 2 - 1) * (N x x a * d a * (θ x ^ 2 + 1)
              - N x x b * d b * θ x) = 0 := by linear_combination E
          exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hθa (sub_ne_zero.mpr hsq))
        have hX1 : (N x x b : ℂ) * d b = (c - 1) * (N x x a * d a) := by
          linear_combination (-θ x ^ 4) * hX0
            - (N x x b * d b - N x x a * d a * θ x) * t1 - (N x x a * d a) * hc
        have hX : (N x x a : ℂ) * d a = c * (N x x b * d b) := by
          linear_combination (-c) * hX1 - (N x x a * d a) * hcc'
        have hrq : N x x b = N x x a := by
          refine natCast_eq_of_isIntegral hr hq hcc' hci hci' hρ' hρ ?_ ?_
          · field_simp
            linear_combination hX
          · field_simp
            linear_combination hX1
        rw [hrq] at hX C0 C1 C3
        have hd3 : d a = c * d b := by
          have h' : (N x x a : ℂ) * (d a - c * d b) = 0 := by linear_combination hX
          have := (mul_eq_zero.mp h').resolve_left hq'
          linear_combination this
        refine false_of_mul_eq_two_mul_sq hq (s := -β) ?_
          (mul_eq_two_mul_sq_of_golden (d1 := d x) (g := -S a a) (k := S a b) (β := -β)
            (p := N x x x) (by linear_combination hββ) hcc h3 hq' hd3 (by linear_combination O03)
            (by linear_combination O02) (by linear_combination C0) (by linear_combination C1)
            (by linear_combination C3))
        rcases hβ with rfl | rfl <;> simp
      · have h' : (N x x b : ℂ) * d b * θ a * (θ x - θ x ^ 4) = 0 := by
          linear_combination E - (N x x a * d a * θ a) * t1
        have h4 : θ x = θ x ^ 4 := sub_eq_zero.mp
          ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (mul_ne_zero hr' h3) hθa))
        exact hsq (by linear_combination t1 + θ x * h4)

end IsCongruenceData

end ModularData

import Canon.NumberTheory.ModularForms.CM.Period
import Mathlib.Data.ZMod.Basic

open Complex Polynomial ModularForm
open scoped Real UpperHalfPlane MatrixGroups

local notation "ℤ[i]" => GaussianInt
local notation "𝓞₇" => QuadraticAlgebra ℤ (-2) 1

private theorem gaussian_unit_cases {u : ℤ[i]} (h : u.norm = 1) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨ (u.re = 0 ∧ u.im = 1) ∨
      (u.re = 0 ∧ u.im = -1) := by
  obtain ⟨a, b⟩ := u
  simp only [Zsqrtd.norm_def] at h
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
  interval_cases a <;> interval_cases b <;> simp_all

private theorem gaussian_span_eq {l l' : ℤ[i]} (h : Ideal.span {l'} = Ideal.span {l}) :
    ∃ u : ℤ[i], l' = l * u ∧ u.norm = 1 := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h
  exact ⟨↑u⁻¹, by rw [← hu, mul_assoc, Units.mul_inv, mul_one],
    (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 (Units.isUnit _)⟩

private theorem gaussian_unit_pow_four {u : ℤ[i]} (h : u.norm = 1) : u ^ 4 = 1 := by
  obtain ⟨a, b⟩ := u
  rcases gaussian_unit_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · simp only at h1 h2
      subst h1 h2
      decide

private theorem sqrtNegSeven_dvd {z : 𝓞₇} (h : (⟨-1, 2⟩ : 𝓞₇) ∣ z) :
    (7 : ℤ) ∣ z.re + 4 * z.im := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.re, by simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring⟩

private theorem sqrtNegSeven_dvd_of {z : 𝓞₇} (h : (7 : ℤ) ∣ z.re + 4 * z.im) :
    (⟨-1, 2⟩ : 𝓞₇) ∣ z := by
  obtain ⟨k, hk⟩ := h
  exact ⟨⟨k, z.im - 2 * k⟩, by ext <;> simp <;> linarith⟩

private theorem sqrtNegSeven_span_eq {g l : 𝓞₇} (hg : QuadraticAlgebra.norm g ≠ 0)
    (h : Ideal.span {l} = Ideal.span {g}) : l = g ∨ l = -g := by
  obtain ⟨w, hw⟩ : g ∣ l := Ideal.mem_span_singleton.1 (h ▸ Ideal.mem_span_singleton_self l)
  obtain ⟨v, hv⟩ : l ∣ g := Ideal.mem_span_singleton.1 (h.symm ▸ Ideal.mem_span_singleton_self g)
  have hN := congrArg QuadraticAlgebra.norm (show g = g * (w * v) by rw [← mul_assoc, ← hw, ← hv])
  rw [map_mul, map_mul] at hN
  have hpos : ∀ z : 𝓞₇, 0 ≤ QuadraticAlgebra.norm z := fun z ↦ by
    rw [QuadraticAlgebra.norm_def]
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have hwv : QuadraticAlgebra.norm w * QuadraticAlgebra.norm v = 1 := by
    have h0 : QuadraticAlgebra.norm g *
        (QuadraticAlgebra.norm w * QuadraticAlgebra.norm v - 1) = 0 := by linear_combination -hN
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 hg
    · linarith
  have hw1 := Int.eq_one_of_mul_eq_one_right (hpos w) hwv
  rw [QuadraticAlgebra.norm_def] at hw1
  have him1 : -1 < w.im := by nlinarith [sq_nonneg (2 * w.re + w.im)]
  have him2 : w.im < 1 := by nlinarith [sq_nonneg (2 * w.re + w.im)]
  have him : w.im = 0 := by omega
  rw [him] at hw1
  have hre : (w.re - 1) * (w.re + 1) = 0 := by linear_combination hw1
  rcases mul_eq_zero.1 hre with hre | hre
  · left; rw [hw]; ext <;> simp [him, show w.re = 1 by linarith]
  · right; rw [hw]; ext <;> simp [him, show w.re = -1 by linarith]

/-- The residue-mod-`√-7` argument: if `g ≡ t² (mod √-7)` then `-g` is not a square mod `√-7`
unless `√-7 ∣ g` (`-1` is not a square mod `7`). -/
private theorem sqrtNegSeven_neg_not_sq {g s t : 𝓞₇} (hg : ¬ (⟨-1, 2⟩ : 𝓞₇) ∣ g)
    (ht : (⟨-1, 2⟩ : 𝓞₇) ∣ g - t ^ 2) (hs : (⟨-1, 2⟩ : 𝓞₇) ∣ -g - s ^ 2) : False := by
  apply hg
  apply sqrtNegSeven_dvd_of
  by_contra hcon
  obtain ⟨k1, hk1⟩ := sqrtNegSeven_dvd hs
  obtain ⟨k2, hk2⟩ := sqrtNegSeven_dvd ht
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hk1 hk2
  have key1 : (g.re + 4 * g.im) + (s.re + 4 * s.im) ^ 2 = 7 * (-k1 + 2 * s.im ^ 2) := by
    linear_combination -hk1
  have key2 : (g.re + 4 * g.im) - (t.re + 4 * t.im) ^ 2 = 7 * (k2 - 2 * t.im ^ 2) := by
    linear_combination hk2
  generalize g.re + 4 * g.im = u at key1 key2 hcon
  generalize s.re + 4 * s.im = p at key1
  generalize t.re + 4 * t.im = q at key2
  generalize -k1 + 2 * s.im ^ 2 = c1 at key1
  generalize k2 - 2 * t.im ^ 2 = c2 at key2
  have hu : (u : ZMod 7) ≠ 0 := fun h ↦
    hcon (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).1 h)
  have e1 := congrArg (Int.cast : ℤ → ZMod 7) key1
  have e2 := congrArg (Int.cast : ℤ → ZMod 7) key2
  push_cast at e1 e2
  rw [show (7 : ZMod 7) = 0 from rfl, zero_mul] at e1 e2
  generalize (u : ZMod 7) = U at e1 e2 hu
  generalize (p : ZMod 7) = P at e1
  generalize (q : ZMod 7) = Q at e2
  revert U P Q
  decide

private theorem finsum_cond_set {P : ℤ[i] → Prop} {S : Set ℤ[i]} (h : ∀ l, P l ↔ l ∈ S)
    (f : ℤ[i] → ℂ) : ∑ᶠ (l : ℤ[i]) (_ : P l), f l = ∑ᶠ l ∈ S, f l :=
  finsum_congr fun l ↦ finsum_congr_Prop (propext (h l)) fun _ ↦ rfl

/-- Degenerate case: `ψ_m(0) = 0` for every `m` (also `m = 0`; the zero ideal is not integral).
Catalogue: nt-def-hecke-grossencharacter. -/
theorem heckeGrossencharacter_bot {R : Type*} [CommRing R] (m : ℕ) :
    Ideal.heckeGrossencharacter m (⊥ : Ideal R) = 0 := by
  unfold Ideal.heckeGrossencharacter
  rw [dif_neg]
  rintro ⟨l, hl, h⟩
  exact hl (Ideal.span_singleton_eq_bot.1 h.symm)

/-- On `ℤ[i]` (`w = 4`), `ψ₄((λ)) = λ⁴` for every generator `λ ≠ 0`: independent of the generator.
Catalogue: nt-def-hecke-grossencharacter. -/
theorem heckeGrossencharacter_four_span (l : ℤ[i]) (hl : l ≠ 0) :
    Ideal.heckeGrossencharacter 4 (Ideal.span {l}) = l ^ 4 := by
  unfold Ideal.heckeGrossencharacter
  have hex : ∃ l' : ℤ[i], l' ≠ 0 ∧ Ideal.span {l} = Ideal.span {l'} := ⟨l, hl, rfl⟩
  rw [dif_pos hex]
  obtain ⟨u, hu, hN⟩ := gaussian_span_eq hex.choose_spec.2.symm
  rw [hu, mul_pow, gaussian_unit_pow_four hN, mul_one]

/-- The first Dirichlet coefficient of `L_{ℚ(i)}(s, ψ₄)` is `1` (only `𝔞 = (1)` has norm `1`).
Catalogue: nt-def-hecke-grossencharacter. -/
theorem heckeGrossencharacterLCoeff_four_one :
    Ideal.heckeGrossencharacterLCoeff GaussianInt.toComplex 4 1 = 1 := by
  unfold Ideal.heckeGrossencharacterLCoeff
  simp_rw [Submodule.cardQuot_eq_one_iff]
  rw [finsum_cond_eq_left, ← Ideal.span_singleton_one,
    heckeGrossencharacter_four_span 1 one_ne_zero, one_pow, map_one]

/-- `ψ₁((λ)) = λ` for a normalised generator `λ ≡ 1 (mod 4)`, i.e. `Re λ ≡ 1 (mod 4)` and
`Im λ ≡ 0 (mod 2)`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-2. -/
theorem grossencharacter_span_of_normalised (l : ℤ[i]) (hre : l.re % 4 = 1) (him : l.im % 2 = 0) :
    GaussianInt.grossencharacter (Ideal.span {l}) = l := by
  unfold GaussianInt.grossencharacter
  have hex : ∃ l' : ℤ[i], Ideal.span {l} = Ideal.span {l'} ∧ l'.re % 4 = 1 ∧ l'.im % 2 = 0 :=
    ⟨l, rfl, hre, him⟩
  rw [dif_pos hex]
  obtain ⟨hspan, hre', him'⟩ := hex.choose_spec
  obtain ⟨u, hu, hN⟩ := gaussian_span_eq hspan.symm
  rw [hu] at hre' him' ⊢
  rw [Zsqrtd.re_mul] at hre'
  rw [Zsqrtd.im_mul] at him'
  rcases gaussian_unit_cases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]
  all_goals rw [h1, h2] at hre' him'; exfalso; omega

/-- `ψ₁((1 + 2i)) = 1 + 2i` (`1 + 2i ≡ 1 (mod 4)`, imaginary part `2` even).
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-2. -/
theorem grossencharacter_one_add_two_I :
    GaussianInt.grossencharacter (Ideal.span {⟨1, 2⟩}) = ⟨1, 2⟩ :=
  grossencharacter_span_of_normalised _ (by decide) (by decide)

/-- `ψ₁((1 + i)) = 0`: `N(1 + i) = 2` is even, no generator is `≡ 1 (mod 2(1 + i))`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-2. -/
theorem grossencharacter_one_add_I : GaussianInt.grossencharacter (Ideal.span {⟨1, 1⟩}) = 0 := by
  unfold GaussianInt.grossencharacter
  rw [dif_neg]
  rintro ⟨l, hspan, hre, him⟩
  obtain ⟨u, hu, -⟩ := gaussian_span_eq hspan.symm
  rw [hu, Zsqrtd.re_mul] at hre
  rw [hu, Zsqrtd.im_mul] at him
  simp only at hre him
  omega

/-- Degenerate case: `ψ₁(0) = 0`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-2. -/
theorem grossencharacter_bot : GaussianInt.grossencharacter ⊥ = 0 := by
  unfold GaussianInt.grossencharacter
  rw [dif_neg]
  rintro ⟨l, hspan, hre, -⟩
  rw [Ideal.span_singleton_eq_bot.1 hspan.symm] at hre
  simp at hre

/-- `ψ_d((g)) = g^d` for `g` prime to `√-7` and congruent to a square modulo `√-7`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-3. -/
theorem sqrtNegSevenGrossencharacter_span (d : ℕ) (g : 𝓞₇) (hN : QuadraticAlgebra.norm g ≠ 0)
    (hg : ¬ (⟨-1, 2⟩ : 𝓞₇) ∣ g) (hsq : ∃ t : 𝓞₇, (⟨-1, 2⟩ : 𝓞₇) ∣ g - t ^ 2) :
    QuadraticAlgebra.sqrtNegSevenGrossencharacter d (Ideal.span {g}) = g ^ d := by
  unfold QuadraticAlgebra.sqrtNegSevenGrossencharacter
  have hex : ∃ l : 𝓞₇, Ideal.span {g} = Ideal.span {l} ∧ ¬ (⟨-1, 2⟩ : 𝓞₇) ∣ l ∧
      ∃ s : 𝓞₇, (⟨-1, 2⟩ : 𝓞₇) ∣ l - s ^ 2 := ⟨g, rfl, hg, hsq⟩
  rw [dif_pos hex]
  obtain ⟨hspan, -, s, hs⟩ := hex.choose_spec
  rcases sqrtNegSeven_span_eq hN hspan.symm with h | h
  · rw [h]
  · obtain ⟨t, ht⟩ := hsq
    rw [h] at hs
    exact (sqrtNegSeven_neg_not_sq hg ht hs).elim

/-- `ψ_d((1)) = 1`: of the generators `±1`, only `1` is a square mod `√-7`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-3. -/
theorem sqrtNegSevenGrossencharacter_top (d : ℕ) :
    QuadraticAlgebra.sqrtNegSevenGrossencharacter d ⊤ = 1 := by
  rw [← Ideal.span_singleton_one, sqrtNegSevenGrossencharacter_span d 1 (by decide)
    (fun h ↦ by
      have := sqrtNegSeven_dvd h
      simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at this) ⟨1, by simp⟩,
    one_pow]

/-- `ψ_d((√-7)) = 0` for every `d` (also `d = 0`): `(√-7)` is not prime to `𝔭₇`.
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-3. -/
theorem sqrtNegSevenGrossencharacter_sqrtNegSeven (d : ℕ) :
    QuadraticAlgebra.sqrtNegSevenGrossencharacter d (Ideal.span {⟨-1, 2⟩}) = 0 := by
  unfold QuadraticAlgebra.sqrtNegSevenGrossencharacter
  rw [dif_neg]
  rintro ⟨l, hspan, hl, -⟩
  exact hl (Ideal.mem_span_singleton.1 (hspan ▸ Ideal.mem_span_singleton_self l))

/-- Test (`L(ψ₁, s) = L(E, s)`, `E : y² = x³ - 35x - 98`, conductor 49): the coefficient at
`2 = N(θ) = N(θ̄)` is `ψ₁((θ)) + ψ₁((θ̄)) = θ + θ̄ = 1 = a₂(E)` (`θ ≡ θ̄ ≡ 4 = 2² mod √-7`).
Catalogue: nt-def-grossencharacter-attached-to-a-cm-elliptic-curve-3. -/
theorem sqrtNegSevenGrossencharacter_theta_add_thetaBar :
    QuadraticAlgebra.sqrtNegSevenGrossencharacter 1 (Ideal.span {⟨0, 1⟩}) +
      QuadraticAlgebra.sqrtNegSevenGrossencharacter 1 (Ideal.span {⟨1, -1⟩}) = 1 := by
  rw [sqrtNegSevenGrossencharacter_span 1 _ (by decide)
      (fun h ↦ by have := sqrtNegSeven_dvd h; simp at this)
      ⟨⟨2, 0⟩, sqrtNegSeven_dvd_of ⟨0, by simp [pow_two]⟩⟩,
    sqrtNegSevenGrossencharacter_span 1 _ (by decide)
      (fun h ↦ by have := sqrtNegSeven_dvd h; simp at this)
      ⟨⟨2, 0⟩, sqrtNegSeven_dvd_of ⟨-1, by simp [pow_two]⟩⟩]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The `q`-coefficient of `θ_{ψ_d}` is `1` (the ideal `(1)`): `θ_{ψ_d} = q + ⋯`.
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter. -/
theorem cmThetaCoeff_one (d : ℕ) : GaussianInt.cmThetaCoeff d 1 = 1 := by
  unfold GaussianInt.cmThetaCoeff
  rw [finsum_cond_set (S := {⟨1, 0⟩}) (fun l ↦ ?_) _, finsum_mem_singleton,
    grossencharacter_span_of_normalised _ (by decide) (by decide)]
  · simp [GaussianInt.toComplex_def']
  · obtain ⟨a, b⟩ := l
    simp only [Zsqrtd.norm_def, Set.mem_singleton_iff, Zsqrtd.mk.injEq, Nat.cast_one]
    constructor
    · rintro ⟨hN, hre, him⟩
      have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
      have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
      have hb1 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
      have hb2 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
      interval_cases a <;> interval_cases b <;> omega
    · rintro ⟨rfl, rfl⟩; decide

/-- The `q⁵`-coefficient of `θ_{ψ_d}` is `(1 + 2i)^d + (1 - 2i)^d` (`5 = 1² + (±2)²`).
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter. -/
theorem cmThetaCoeff_five (d : ℕ) :
    GaussianInt.cmThetaCoeff d 5 = (1 + 2 * I) ^ d + (1 - 2 * I) ^ d := by
  unfold GaussianInt.cmThetaCoeff
  rw [finsum_cond_set (S := {⟨1, 2⟩, ⟨1, -2⟩}) (fun l ↦ ?_) _,
    finsum_mem_pair (by intro h; have := congrArg Zsqrtd.im h; norm_num at this),
    grossencharacter_span_of_normalised _ (by decide) (by decide),
    grossencharacter_span_of_normalised _ (by decide) (by decide),
    GaussianInt.toComplex_def', GaussianInt.toComplex_def']
  · push_cast; ring
  · obtain ⟨a, b⟩ := l
    simp only [Zsqrtd.norm_def, Set.mem_insert_iff, Set.mem_singleton_iff, Zsqrtd.mk.injEq]
    push_cast
    constructor
    · rintro ⟨hN, hre, him⟩
      have ha1 : -3 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 3)]
      have ha2 : a ≤ 3 := by nlinarith [sq_nonneg b, sq_nonneg (a - 3)]
      have hb1 : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 3)]
      have hb2 : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg (b - 3)]
      interval_cases a <;> interval_cases b <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- The `q⁹`-coefficient of `θ_{ψ_d}` is `(-3)^d`: of `±3`, `±3i` only `-3 ≡ 1 (mod 4)`.
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter. -/
theorem cmThetaCoeff_nine (d : ℕ) : GaussianInt.cmThetaCoeff d 9 = (-3) ^ d := by
  unfold GaussianInt.cmThetaCoeff
  rw [finsum_cond_set (S := {⟨-3, 0⟩}) (fun l ↦ ?_) _, finsum_mem_singleton,
    grossencharacter_span_of_normalised _ (by decide) (by decide), GaussianInt.toComplex_def']
  · push_cast; ring
  · obtain ⟨a, b⟩ := l
    simp only [Zsqrtd.norm_def, Set.mem_singleton_iff, Zsqrtd.mk.injEq]
    push_cast
    constructor
    · rintro ⟨hN, hre, him⟩
      have ha1 : -3 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 3)]
      have ha2 : a ≤ 3 := by nlinarith [sq_nonneg b, sq_nonneg (a - 3)]
      have hb1 : -3 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 3)]
      have hb2 : b ≤ 3 := by nlinarith [sq_nonneg a, sq_nonneg (b - 3)]
      interval_cases a <;> interval_cases b <;> omega
    · rintro ⟨rfl, rfl⟩; decide

/-- `θ_{ψ_d}(z + 1) = θ_{ψ_d}(z)`: a series in integral powers of `q = e^{2πiz}`.
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter. -/
theorem cmThetaSeries_add_one (d : ℕ) (z : ℂ) :
    GaussianInt.cmThetaSeries d (z + 1) = GaussianInt.cmThetaSeries d z := by
  unfold GaussianInt.cmThetaSeries
  congr 1; funext n
  rw [show 2 * π * I * (n : ℂ) * (z + 1) = 2 * π * I * n * z + n * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Test for `f_E = θ_{ψ₁}`, `E : y² = x³ + x`: `f_E = q + 2q⁵ - 3q⁹ + ⋯`.
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter-2. -/
theorem cmThetaCoeff_fE :
    GaussianInt.cmThetaCoeff 1 1 = 1 ∧ GaussianInt.cmThetaCoeff 1 5 = 2 ∧
      GaussianInt.cmThetaCoeff 1 9 = -3 := by
  refine ⟨cmThetaCoeff_one 1, ?_, ?_⟩
  · rw [cmThetaCoeff_five]; ring
  · rw [cmThetaCoeff_nine]; ring

/-- `f_E` has no `q³` term: no ideal of `ℤ[i]` has norm `3` (`3` is inert).
Catalogue: nt-con-cm-theta-series-attached-to-a-grossencharacter-2. -/
theorem cmThetaCoeff_fE_three : GaussianInt.cmThetaCoeff 1 3 = 0 := by
  unfold GaussianInt.cmThetaCoeff
  rw [finsum_cond_set (S := ∅) (fun l ↦ ?_) _, finsum_mem_empty]
  obtain ⟨a, b⟩ := l
  simp only [Zsqrtd.norm_def, Set.mem_empty_iff_false, iff_false, not_and]
  push_cast
  intro hN _ _
  have ha1 : -2 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 2)]
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg b, sq_nonneg (a - 2)]
  have hb1 : -2 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 2)]
  have hb2 : b ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg (b - 2)]
  interval_cases a <;> interval_cases b <;> omega

/-- `Φ(z) > 0` on `ℍ` (`η` has no zeros).
Catalogue: nt-con-the-gamma-1-invariant-function-phi-z. -/
theorem cmPeriodFunction_pos (z : ℍ) : 0 < cmPeriodFunction z :=
  mul_pos z.im_pos (pow_pos (norm_pos_iff.2 (eta_ne_zero z.2)) 4)

/-- `Φ(z)⁶ = Im(z)⁶ |Δ(z)|`: `Φ = y^{k/2} |f|^{4/k}` for the weight-12 form `Δ = η²⁴`.
Catalogue: nt-con-the-gamma-1-invariant-function-phi-z. -/
theorem cmPeriodFunction_pow_six (z : ℍ) :
    cmPeriodFunction z ^ 6 = z.im ^ 6 * ‖discriminant z‖ := by
  unfold cmPeriodFunction
  rw [mul_pow, ← pow_mul]
  show _ = _ * ‖ModularForm.eta (z : ℂ) ^ 24‖
  rw [norm_pow]

/-- `Φ(-1/z) = Φ(z)`: invariance under `S`, the generator of `Γ₁` with `T`.
Catalogue: nt-con-the-gamma-1-invariant-function-phi-z. -/
theorem cmPeriodFunction_S (z : ℍ) :
    cmPeriodFunction (ModularGroup.S • z) = cmPeriodFunction z := by
  unfold cmPeriodFunction
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hcoe : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    show (-(z : ℂ))⁻¹ = -1 / (z : ℂ)
    rw [inv_neg, neg_div, one_div]
  have him : (ModularGroup.S • z).im = z.im / Complex.normSq z := by
    change ((ModularGroup.S • z : ℍ) : ℂ).im = (z : ℂ).im / Complex.normSq z
    rw [hcoe, neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  have he := eta_comp_eq_csqrt_I_inv z.2
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at he
  have hsq : ∀ a : ℂ, ‖Complex.sqrt a‖ ^ 2 = ‖a‖ := fun a ↦ by
    rw [← norm_pow, Complex.sqrt, Complex.cpow_ofNat_inv_pow]
  have hI : ‖Complex.sqrt I‖ ^ 24 = 1 := by
    rw [show (24 : ℕ) = 2 * 12 from rfl, pow_mul, hsq, Complex.norm_I, one_pow]
  have hZ : ‖Complex.sqrt (z : ℂ)‖ ^ 24 = ‖(z : ℂ)‖ ^ 12 := by
    rw [show (24 : ℕ) = 2 * 12 from rfl, pow_mul, hsq]
  have h24 : ‖ModularForm.eta (-1 / (z : ℂ))‖ ^ 24 =
      ‖(z : ℂ)‖ ^ 12 * ‖ModularForm.eta z‖ ^ 24 := by
    rw [he, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow, hI, hZ, inv_one, one_mul]
  have h6 : (‖ModularForm.eta (-1 / (z : ℂ))‖ ^ 4) ^ 6 =
      (‖(z : ℂ)‖ ^ 2 * ‖ModularForm.eta z‖ ^ 4) ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact h24
  have h4 := (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).1 h6
  have hn : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [him, hcoe, h4, Complex.normSq_eq_norm_sq]
  field_simp

/-- `deg_X P_m = σ₁(m)`, the number of cosets `Γ₁\M_m`.
Catalogue: nt-con-the-polynomial-p-m-z-x-built-from-e2-and-its-slash-transform. -/
theorem e2StarPolynomial_natDegree (m : ℕ+) (z : ℍ) :
    (e2StarPolynomial m z).natDegree = ArithmeticFunction.sigma 1 m := by
  unfold e2StarPolynomial
  rw [natDegree_prod_of_monic _ _ (fun p _ ↦ monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_sigma, ArithmeticFunction.sigma_one_apply]
  simp

/-- `P₁(z, X) = X`: `M₁ = Γ₁`, and `E₂*|₂γ = E₂*`.
Catalogue: nt-con-the-polynomial-p-m-z-x-built-from-e2-and-its-slash-transform. -/
theorem e2StarPolynomial_one (z : ℍ) : e2StarPolynomial 1 z = X := by
  unfold e2StarPolynomial
  rw [Finset.prod_sigma]
  simp only [PNat.one_coe, Nat.divisors_one, Finset.prod_singleton, Finset.range_one,
    Nat.div_one, Nat.cast_zero, Nat.cast_one]
  have hM : (!![(1 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : (!![(1 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rw [hM, Matrix.det_one]; exact one_ne_zero
  rw [dif_pos hdet]
  have hg : Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet = 1 :=
    Units.ext hM
  rw [hg, SlashAction.slash_one, sub_self, C_0, sub_zero]

/-- `P_m(z, X)` has the root `(E₂*|₂(m 0; 0 1))(z) - E₂*(z) = m E₂*(mz) - E₂*(z)`: fixes the sign
of the root and the factor `det M` of the weight-2 slash.
Catalogue: nt-con-the-polynomial-p-m-z-x-built-from-e2-and-its-slash-transform. -/
theorem e2StarPolynomial_isRoot (m : ℕ+) (z w : ℍ) (hw : (w : ℂ) = m * z) :
    (e2StarPolynomial m z).IsRoot
      (m * EisensteinSeries.E2Star w - EisensteinSeries.E2Star z) := by
  unfold e2StarPolynomial
  rw [IsRoot, eval_prod]
  apply Finset.prod_eq_zero (i := ⟨1, 0⟩) (by simp [Finset.mem_sigma])
  simp only [Nat.div_one, Nat.cast_zero, Nat.cast_one, eval_sub, eval_X, eval_C]
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![((m : ℕ) : ℝ), 0; 0, 1] with hMdef
  have hdet : M.det = m := by simp [M, Matrix.det_fin_two]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast m.pos
  have hM : M.det ≠ 0 := by rw [hdet]; exact hmpos.ne'
  rw [dif_pos hM]
  set g := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM
  have hgval : (g : Matrix (Fin 2) (Fin 2) ℝ) = M := rfl
  have hgdet : (g.det : ℝ) = m := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hgval, hdet]
  have hgz : g • z = w := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hgdet]; exact hmpos), hw]
    simp [hgval, M, UpperHalfPlane.num, UpperHalfPlane.denom]
  rw [ModularForm.slash_apply, hgz, hgdet]
  simp [UpperHalfPlane.σ, hgdet, hmpos, UpperHalfPlane.denom, hgval, M]
  ring

/-- `c₀(f, z, Ω) = f(z) / Ω^k`.
Catalogue: nt-not-normalized-taylor-coefficients-c-n-f-z-omega. -/
theorem normalizedTaylorCoeff_zero (k : ℤ) (f : ℍ → ℂ) (z : ℍ) (Ω : ℂ) :
    normalizedTaylorCoeff k f z Ω 0 = f z / Ω ^ k := by
  simp [normalizedTaylorCoeff, Derivative.maassShimuraIter]

/-- For the constant `1` in weight `1`: `∂₁ 1 = -1/(4πy)`, so `c₁(1, z, Ω) = -1/(4πy Ω³)`; fixes
the non-holomorphic term of `∂` and the exponent `k + 2n`.
Catalogue: nt-not-normalized-taylor-coefficients-c-n-f-z-omega. -/
theorem normalizedTaylorCoeff_one_const (z : ℍ) (Ω : ℂ) :
    normalizedTaylorCoeff 1 (fun _ ↦ 1) z Ω 1 = -(4 * π * z.im * Ω ^ 3)⁻¹ := by
  simp only [normalizedTaylorCoeff, Derivative.maassShimuraIter, Derivative.maassShimura,
    Function.comp_def, fderiv_const_apply]
  norm_num
  ring


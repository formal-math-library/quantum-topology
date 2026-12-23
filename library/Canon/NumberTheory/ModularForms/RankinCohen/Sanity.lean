import Canon.NumberTheory.ModularForms.RankinCohen
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FieldSimp

noncomputable section

open Finset PowerSeries

namespace StarProduct

section General

variable {k : Type*} {A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The coefficients `μ, m₁, 0, 0, …` of the first-order deformation `μ + ε m₁`.
Catalogue: nt-con-deformation-quantization. -/
def firstOrderCoeff (m₁ : A →ₗ[k] A →ₗ[k] A) : ℕ → A →ₗ[k] A →ₗ[k] A
  | 0 => LinearMap.mul k A
  | 1 => m₁
  | _ + 2 => 0

/-- The coefficients of `μ + ε m₁` vanish from degree two on.
Catalogue: nt-con-deformation-quantization. -/
theorem firstOrderCoeff_eq_zero (m₁ : A →ₗ[k] A →ₗ[k] A) {i : ℕ} (h : 2 ≤ i) :
    firstOrderCoeff m₁ i = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl

/-- A first-order deformation `μ + ε m₁` is a star product when `m₁` is a Hochschild 2-cocycle,
`m₁(ab, c) + m₁(a, b) c = m₁(a, bc) + a m₁(b, c)`, and is itself associative.
Catalogue: nt-con-deformation-quantization. -/
theorem exists_of_cocycle (m₁ : A →ₗ[k] A →ₗ[k] A)
    (cocycle : ∀ a b c, m₁ (a * b) c + m₁ a b * c = m₁ a (b * c) + a * m₁ b c)
    (assoc₁ : ∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c)) :
    ∃ D : StarProduct k A, D.coeff 1 = m₁ ∧ ∀ n, 2 ≤ n → D.coeff n = 0 := by
  refine ⟨{ coeff := firstOrderCoeff m₁, coeff_zero := rfl, assoc := ?_ }, rfl,
    fun n hn => firstOrderCoeff_eq_zero m₁ hn⟩
  intro n a b c
  match n with
  | 0 => simp [firstOrderCoeff, mul_assoc]
  | 1 =>
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, zero_add]
    simp only [firstOrderCoeff, LinearMap.mul_apply']
    exact (add_comm _ _).trans ((cocycle a b c).trans (add_comm _ _))
  | 2 =>
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, zero_add]
    simp [firstOrderCoeff, assoc₁]
  | n + 3 =>
    have key : ∀ p ∈ antidiagonal (n + 3), ∀ x y z : A,
        firstOrderCoeff m₁ p.1 (firstOrderCoeff m₁ p.2 x y) z = 0 := by
      rintro ⟨i, j⟩ hij x y z
      rw [mem_antidiagonal] at hij
      rcases (by omega : 2 ≤ i ∨ 2 ≤ j) with h | h
      · simp [firstOrderCoeff_eq_zero m₁ h]
      · simp [firstOrderCoeff_eq_zero m₁ h]
    rw [sum_eq_zero fun p hp => key p hp a b c, sum_eq_zero fun p hp => ?_]
    obtain ⟨i, j⟩ := p
    rw [mem_antidiagonal] at hp
    rcases (by omega : 2 ≤ i ∨ 2 ≤ j) with h | h
    · simp [firstOrderCoeff_eq_zero m₁ h]
    · simp [firstOrderCoeff_eq_zero m₁ h]

/-- Every commutative algebra carries the undeformed star product, `μₙ = 0` for `n ≥ 1`.
Catalogue: nt-con-deformation-quantization. -/
theorem exists_undeformed : ∃ D : StarProduct k A, ∀ n, 1 ≤ n → D.coeff n = 0 := by
  obtain ⟨D, h1, h2⟩ := exists_of_cocycle (0 : A →ₗ[k] A →ₗ[k] A) (by simp) (by simp)
  refine ⟨D, fun n hn => ?_⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact h1
  · exact h2 n h

/-- On constants the deformed multiplication of `A⟦ε⟧` is `μ_ε`: `a ⋆ b = Σₙ μₙ(a, b) εⁿ`.
Catalogue: nt-con-deformation-quantization. -/
theorem mulPowerSeries_C_C (D : StarProduct k A) (a b : A) :
    D.mulPowerSeries (C a) (C b) = PowerSeries.mk fun n => D.coeff n a b := by
  ext n
  rw [coeff_mulPowerSeries, coeff_mk, sum_eq_single (n, 0)]
  · simp [coeff_C]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (by rw [← hij, add_zero])
    refine sum_eq_zero fun q hq => ?_
    obtain ⟨p, q⟩ := q
    rw [mem_antidiagonal] at hq
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hq' : q ≠ 0 := by omega
      simp [coeff_C, hq']
    · simp [coeff_C, hp.ne']
  · intro h
    exact absurd (mem_antidiagonal.2 (add_zero n)) h

/-- For the undeformed star product, the multiplication of `A⟦ε⟧` is the ordinary one.
Catalogue: nt-con-deformation-quantization. -/
theorem mulPowerSeries_eq_mul (D : StarProduct k A) (hD : ∀ n, 1 ≤ n → D.coeff n = 0)
    (f g : PowerSeries A) : D.mulPowerSeries f g = f * g := by
  ext n
  rw [coeff_mulPowerSeries, coeff_mul, sum_eq_single (0, n)]
  · simp [D.coeff_zero]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hi : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact absurd (by rw [← hij, zero_add]) hne
      · exact hi
    simp [hD i hi]
  · intro h
    exact absurd (mem_antidiagonal.2 (zero_add n)) h

/-- The bracket is antisymmetric: `{a, b} = −{b, a}`.
Catalogue: nt-con-deformation-quantization. -/
theorem bracket_swap (D : StarProduct k A) (a b : A) : D.bracket a b = -D.bracket b a := by
  simp only [bracket_apply, neg_sub]

/-- If `μ₁` is symmetric, the bracket vanishes.
Catalogue: nt-con-deformation-quantization. -/
theorem bracket_eq_zero_of_symm (D : StarProduct k A) (h : ∀ a b, D.coeff 1 a b = D.coeff 1 b a) :
    D.bracket = 0 := by
  refine LinearMap.ext₂ fun a b => ?_
  rw [bracket_apply, h, sub_self]
  simp

end General

/-- The rescaled product `μ_ε = (1 + ε) μ` on `ℚ` is a star product whose `μ₁` is not
antisymmetric: `μ₁(1, 1) ≠ −μ₁(1, 1)`.
Catalogue: nt-con-deformation-quantization. -/
theorem exists_coeff_one_ne_neg : ∃ D : StarProduct ℚ ℚ, D.coeff 1 1 1 ≠ -D.coeff 1 1 1 := by
  obtain ⟨D, h1, -⟩ := exists_of_cocycle (LinearMap.mul ℚ ℚ)
    (fun a b c => by simp only [LinearMap.mul_apply']; ring)
    (fun a b c => by simp only [LinearMap.mul_apply', mul_assoc])
  exact ⟨D, by rw [h1]; norm_num [LinearMap.mul_apply']⟩

/-- The bilinear map `m(a, b) = (0, a₁ b₁)` on `ℚ × ℚ`, which is associative but not a
Hochschild cocycle.
Catalogue: nt-con-deformation-quantization. -/
def notCocycle : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun a b => (0, a.1 * b.1))
    (fun _ _ _ => by ext <;> simp; ring) (fun _ _ _ => by ext <;> simp; ring)
    (fun _ _ _ => by ext <;> simp; ring) (fun _ _ _ => by ext <;> simp; ring)

/-- No star product on `ℚ × ℚ` has first coefficient `μ₁(a, b) = (0, a₁ b₁)`, although that map is
associative: the first-order associativity equation fails at `a = b = (1, 0)`, `c = (0, 1)`.
Catalogue: nt-con-deformation-quantization. -/
theorem coeff_one_ne_notCocycle (D : StarProduct ℚ (ℚ × ℚ)) : D.coeff 1 ≠ notCocycle := by
  intro h
  have key := D.assoc 1 (1, 0) (1, 0) (0, 1)
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, zero_add, h, D.coeff_zero, LinearMap.mul_apply'] at key
  have key2 := congrArg Prod.snd key
  simp [notCocycle] at key2

/-- The square-zero algebra `ℚ ⊕ (ℚx ⊕ ℚy ⊕ ℚz)`, in which all products of `x, y, z` vanish.
Catalogue: nt-con-deformation-quantization. -/
abbrev SqZero := TrivSqZeroExt ℚ (ℚ × ℚ × ℚ)

/-- `m₁(a, b) = a_x b_y z` on `SqZero`, so that `m₁(x, y) = z` and `m₁(y, x) = 0`.
Catalogue: nt-con-deformation-quantization. -/
def sqZeroCoeff : SqZero →ₗ[ℚ] SqZero →ₗ[ℚ] SqZero :=
  LinearMap.mk₂ ℚ (fun a b => TrivSqZeroExt.inr (0, 0, a.snd.1 * b.snd.2.1))
    (fun _ _ _ => by ext <;> simp; ring) (fun _ _ _ => by ext <;> simp; ring)
    (fun _ _ _ => by ext <;> simp; ring) (fun _ _ _ => by ext <;> simp; ring)

/-- Sign of the bracket: on `ℚ ⊕ ℚx ⊕ ℚy ⊕ ℚz` there is a star product with
`μ₁(x, y) = z` and `μ₁(y, x) = 0` (so `x ⋆ y − y ⋆ x = ε z`), and its bracket is `{x, y} = z`.
Catalogue: nt-con-deformation-quantization. -/
theorem exists_bracket_eq_of_sqZero :
    ∃ D : StarProduct ℚ SqZero,
      D.coeff 1 (TrivSqZeroExt.inr (1, 0, 0)) (TrivSqZeroExt.inr (0, 1, 0)) =
        TrivSqZeroExt.inr (0, 0, 1) ∧
      D.coeff 1 (TrivSqZeroExt.inr (0, 1, 0)) (TrivSqZeroExt.inr (1, 0, 0)) = 0 ∧
      D.bracket (TrivSqZeroExt.inr (1, 0, 0)) (TrivSqZeroExt.inr (0, 1, 0)) =
        TrivSqZeroExt.inr (0, 0, 1) := by
  obtain ⟨D, h1, -⟩ := exists_of_cocycle sqZeroCoeff
    (fun a b c => by ext <;> simp [sqZeroCoeff]; ring)
    (fun a b c => by ext <;> simp [sqZeroCoeff])
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [h1]; ext <;> simp [sqZeroCoeff]
  · rw [h1]; ext <;> simp [sqZeroCoeff]
  · rw [bracket_apply, h1]; ext <;> simp [sqZeroCoeff]

end StarProduct

namespace StarProduct.WeylPrep

open Nat

section General

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The general Leibniz rule for a derivation,
`Dⁿ(x y) = Σ_{i+j=n} (n choose i) Dⁱx Dʲy`.
Catalogue: nt-con-deformation-quantization. -/
theorem iterate_derivation_mul (D : Derivation ℚ A A) (n : ℕ) (x y : A) :
    (⇑D)^[n] (x * y) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] x * (⇑D)^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := A)
      (fun i j => (⇑D)^[i] x * (⇑D)^[j] y) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

/-- Iterates of a derivation are `ℚ`-linear.
Catalogue: nt-con-deformation-quantization. -/
theorem iterate_derivation_smul (D : Derivation ℚ A A) (n : ℕ) (r : ℚ) (x : A) :
    (⇑D)^[n] (r • x) = r • (⇑D)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D.map_smul, ih]

/-- The coefficient `μₙ(a, b) = (1/n!) Dⁿa · Eⁿb` of `m ∘ exp(ε D ⊗ E)`.
Catalogue: nt-con-deformation-quantization. -/
def expCoeff (D E : Derivation ℚ A A) (n : ℕ) : A →ₗ[ℚ] A →ₗ[ℚ] A :=
  ((n ! : ℚ)⁻¹) • (LinearMap.mul ℚ A).compl₁₂ ((D : A →ₗ[ℚ] A) ^ n) ((E : A →ₗ[ℚ] A) ^ n)

/-- `μₙ(a, b) = (1/n!) Dⁿa · Eⁿb`.
Catalogue: nt-con-deformation-quantization. -/
theorem expCoeff_apply (D E : Derivation ℚ A A) (n : ℕ) (a b : A) :
    expCoeff D E n a b = (n ! : ℚ)⁻¹ • ((⇑D)^[n] a * (⇑E)^[n] b) := by
  simp [expCoeff, Module.End.pow_apply]

/-- The multinomial weight `1 / (r! s! j!)`.
Catalogue: nt-con-deformation-quantization. -/
theorem inv_factorial_mul_choose (r s j : ℕ) :
    ((r + s)! : ℚ)⁻¹ * ((j ! : ℚ)⁻¹ * ((r + s).choose r : ℚ)) =
      (r ! : ℚ)⁻¹ * (s ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹ := by
  rw [Nat.choose_symm_add]
  have h : (((r + s).choose s : ℕ) : ℚ) * r ! * s ! = (r + s)! := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial r s
  have hr : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (factorial_ne_zero r)
  have hs : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (factorial_ne_zero s)
  have hC : (((r + s).choose s : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left s r)).ne'
  rw [← h]
  field_simp

/-- `μ_i(μ_j(a, b), c)` expanded by the Leibniz rule.
Catalogue: nt-con-deformation-quantization. -/
theorem expCoeff_expCoeff_left (D E : Derivation ℚ A A) (i j : ℕ) (a b c : A) :
    expCoeff D E i (expCoeff D E j a b) c =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑D)^[q.1 + j] a * (⇑D)^[q.2] ((⇑E)^[j] b) * (⇑E)^[q.1 + q.2] c) := by
  rw [expCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    Function.iterate_add_apply (⇑D) r j a]
  simp only [smul_mul_assoc]

/-- `μ_i(a, μ_j(b, c))` expanded by the Leibniz rule.
Catalogue: nt-con-deformation-quantization. -/
theorem expCoeff_expCoeff_right (D E : Derivation ℚ A A) (i j : ℕ) (a b c : A) :
    expCoeff D E i a (expCoeff D E j b c) =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑D)^[q.1 + q.2] a * ((⇑E)^[q.1] ((⇑D)^[j] b) * (⇑E)^[q.2 + j] c)) := by
  rw [expCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, mul_sum, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    Function.iterate_add_apply (⇑E) s j]
  simp only [mul_smul_comm]

/-- `m ∘ exp(ε D ⊗ E)` is associative when `D` and `E` commute.
Catalogue: nt-con-deformation-quantization. -/
theorem expCoeff_assoc (D E : Derivation ℚ A A) (hDE : ∀ x, D (E x) = E (D x)) (n : ℕ)
    (a b c : A) :
    ∑ p ∈ antidiagonal n, expCoeff D E p.1 (expCoeff D E p.2 a b) c =
      ∑ p ∈ antidiagonal n, expCoeff D E p.1 a (expCoeff D E p.2 b c) := by
  have hc : Function.Commute (⇑D) (⇑E) := hDE
  simp only [expCoeff_expCoeff_left, expCoeff_expCoeff_right]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.2 + x.2.1, x.2.2), (x.1.2, x.2.1)⟩)
    (fun x => ⟨(x.2.2 + x.1.2, x.2.1), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    rw [(hc.iterate_iterate s j) b, add_comm r j, ← mul_assoc]
    congr 1
    ring

end General

/-- The partial derivatives `∂/∂y` and `∂/∂x` of `ℚ[x, y]` commute.
Catalogue: nt-con-deformation-quantization. -/
theorem pderiv_one_pderiv_zero (f : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 f) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 f) := by
  have h : ⁅(MvPolynomial.pderiv 1 :
        Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)),
      (MvPolynomial.pderiv 0 :
        Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    fin_cases i <;> simp [Derivation.commutator_apply]
  have := congrArg (fun D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) _ => D f) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

end StarProduct.WeylPrep

namespace StarProduct

/-- The star product `μ_ε = m ∘ exp(ε D ⊗ E)` of two commuting derivations `D, E` of a
commutative `ℚ`-algebra: `μₙ(a, b) = (1/n!) Dⁿa · Eⁿb`.
Catalogue: nt-con-deformation-quantization. -/
def WeylPrep.expStarProduct {A : Type*} [CommRing A] [Algebra ℚ A] (D E : Derivation ℚ A A)
    (hDE : ∀ x, D (E x) = E (D x)) : StarProduct ℚ A where
  coeff := WeylPrep.expCoeff D E
  coeff_zero := by
    refine LinearMap.ext₂ fun a b => ?_
    simp [WeylPrep.expCoeff_apply]
  assoc := WeylPrep.expCoeff_assoc D E hDE

/-- The standard-ordered star product on `ℚ[x, y]` (`x = X 0`, `y = X 1`):
`f ⋆ g = Σₙ (εⁿ / n!) ∂ʸⁿf ∂ˣⁿg`, the deformation quantization of the symplectic plane
(the Weyl algebra, `y ⋆ x − x ⋆ y = ε`), gauge equivalent to the Moyal product.
Catalogue: nt-con-deformation-quantization. -/
def weylStar_prepWitness : StarProduct ℚ (MvPolynomial (Fin 2) ℚ) :=
  WeylPrep.expStarProduct (MvPolynomial.pderiv 1) (MvPolynomial.pderiv 0)
    WeylPrep.pderiv_one_pderiv_zero

/-- The standard-ordered star product is a genuine deformation: its bracket is `{y, x} = 1`
(so it is not the undeformed product, whose bracket vanishes).
Catalogue: nt-con-deformation-quantization. -/
theorem weylStar_prepWitness_bracket :
    weylStar_prepWitness.bracket (MvPolynomial.X 1) (MvPolynomial.X 0) = 1 := by
  simp [weylStar_prepWitness, WeylPrep.expStarProduct, WeylPrep.expCoeff_apply]

end StarProduct


import Canon.Lemmas.ModularData.Cauchy.BantaySum
import Canon.Lemmas.ModularData.Cauchy.Frobenius
import Canon.Lemmas.ModularData.Cauchy.FusionPower

/-!
# The global dimension is invertible modulo the primes that do not divide the level

Complex modular data whose twists are `n`-th roots of unity and whose dimensions lie in the
cyclotomic field `ℚ(ζ)`, `ζ` a primitive `n`-th root of unity, are given, together with a prime
`p` not dividing `n` and numbers `ν k` satisfying the formula of Bantay for the index `p` and
congruent modulo `1 - ω`, `ω` a primitive `p`-th root of unity, to the multiplicity of the unit
label in the `p`-th power of the label `k`; in a modular category these are the Frobenius–Schur
indicators `ν_p`.  Then the global dimension `D² = ∑ x, d x ^ 2` is invertible modulo `p` in the
ring of algebraic integers
(`ModularData.exists_isIntegral_sum_dim_sq_mul_sub_one_div_prime`).

The proof follows the Frobenius automorphism `σ` of `ℚ(ζ)`, which raises `ζ` to the power `p`:
the number `u = ∑ k, σ (d k) * ν k` is an algebraic integer with `D² * u = σ D²`, and it is
congruent to `∑ k, d k ^ p * M k`, hence to `(D²) ^ (p - 1)`, modulo `1 - ω`.
-/

namespace ModularData

open Finset Matrix IntermediateField

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ} {d θ : I → ℂ}

/-- **The global dimension is invertible modulo `p`.** For complex modular data with an
invertible matrix `S`, twists that are `n`-th roots of unity and dimensions in the cyclotomic
field `ℚ(ζ)`, `ζ` a primitive `n`-th root of unity, let `p` be a prime not dividing `n`, let `ω`
be a primitive `p`-th root of unity, and let the numbers `ν k` satisfy the formula of Bantay,
`(∑ x, d x ^ 2) * ν k = ∑ a, ∑ b, d a * (N a k b * ((θ b / θ a) ^ p * d b))`, and be congruent
modulo `1 - ω` to the multiplicity of the unit label in the `p`-th power of `k`. Then some
algebraic integer `b` has `(∑ x, d x ^ 2) * b - 1` divisible by `p`. -/
theorem exists_isIntegral_sum_dim_sq_mul_sub_one_div_prime (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : ℂ) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0)
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hθn : ∀ x, θ x ^ n = 1)
    (hdK : ∀ x, d x ∈ ℚ⟮ζ⟯) {p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) {ν : I → ℂ}
    (hν : ∀ k, (∑ x, d x ^ 2) * ν k =
      ∑ a, ∑ b, d a * ((N a k b : ℂ) * ((θ b / θ a) ^ p * d b)))
    (hνcong : ∀ k, IsIntegral ℤ
      ((ν k - (classPowLeft N one (Pi.single k 1) p one : ℂ)) / (1 - ω))) :
    ∃ b : ℂ, IsIntegral ℤ b ∧ IsIntegral ℤ (((∑ x, d x ^ 2) * b - 1) / (p : ℂ)) := by
  have hζint : IsIntegral ℚ ζ := (hζ.isIntegral hn).tower_top
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := adjoin.finiteDimensional hζint
  -- integrality passes between `ℚ(ζ)` and `ℂ`, and through automorphisms
  have hcoe : ∀ x : ℚ⟮ζ⟯, IsIntegral ℤ (x : ℂ) ↔ IsIntegral ℤ x := fun x =>
    isIntegral_algebraMap_iff (A := ℚ⟮ζ⟯) (B := ℂ) (FaithfulSMul.algebraMap_injective ℚ⟮ζ⟯ ℂ)
  have hmap : ∀ (τ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯) (x : ℚ⟮ζ⟯), IsIntegral ℤ (x : ℂ) →
      IsIntegral ℤ ((τ x : ℚ⟮ζ⟯) : ℂ) := fun τ x hx =>
    (hcoe _).mpr (map_isIntegral_int τ ((hcoe x).mp hx))
  -- the Frobenius automorphism
  have hcop : IsCoprime (p : ℤ) (n : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)
  obtain ⟨σ, hσ⟩ := FrobeniusSchur.exists_algEquiv_gen_zpow hn hζ hcop
  -- the dimensions and the global dimension in `ℚ(ζ)`
  let dK : I → ℚ⟮ζ⟯ := fun x => ⟨d x, hdK x⟩
  have hdKcoe : ∀ x, (dK x : ℂ) = d x := fun x => rfl
  have hdint : ∀ x, IsIntegral ℤ (d x) := isIntegral_dim hS hsymm hone hd1
  set D2 : ℂ := ∑ x, d x ^ 2 with hD2
  have hD2int : IsIntegral ℤ D2 := IsIntegral.sum _ fun x _ => (hdint x).pow 2
  have hD2ne : D2 ≠ 0 :=
    sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  let DK : ℚ⟮ζ⟯ := ∑ x, dK x ^ 2
  have hDK : (DK : ℂ) = D2 := by
    simp [DK, hD2, hdKcoe]
  have hDKne : DK ≠ 0 := fun h => hD2ne (by rw [← hDK, h]; rfl)
  -- the number `u = ∑ k, σ (d k) * ν k`
  set u : ℂ := ∑ k, ((σ (dK k) : ℚ⟮ζ⟯) : ℂ) * ν k with hu
  have hDu : D2 * u = ((σ DK : ℚ⟮ζ⟯) : ℂ) :=
    sum_algEquiv_dim_mul_indicator hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
      hθ hθdual hθ1 hθ0 hn hζ hθn dK hdKcoe hσ hν
  have hω1 : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (hω.ne_one hp.one_lt).symm
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hσd : ∀ k, IsIntegral ℤ ((σ (dK k) : ℚ⟮ζ⟯) : ℂ) := fun k => hmap σ (dK k) (hdint k)
  have hνint : ∀ k, IsIntegral ℤ (ν k) := by
    intro k
    have h1 : ν k = (ν k - (classPowLeft N one (Pi.single k 1) p one : ℂ)) / (1 - ω) * (1 - ω) +
        (classPowLeft N one (Pi.single k 1) p one : ℂ) := by
      field_simp
      ring
    rw [h1]
    exact ((hνcong k).mul (isIntegral_one.sub (hω.isIntegral hp.pos))).add
      (isIntegral_algebraMap (R := ℤ) (x := ((classPowLeft N one (Pi.single k 1) p one : ℕ) : ℤ)))
  have huint : IsIntegral ℤ u := IsIntegral.sum _ fun k _ => (hσd k).mul (hνint k)
  -- the congruence `u ≡ D2 ^ (p - 1)` modulo `1 - ω`
  have hpω := isIntegral_prime_div_one_sub hp hω
  have hcong : IsIntegral ℤ ((u - D2 ^ (p - 1)) / (1 - ω)) := by
    have hA : IsIntegral ℤ (∑ k, ((σ (dK k) : ℚ⟮ζ⟯) : ℂ) *
        ((ν k - (classPowLeft N one (Pi.single k 1) p one : ℂ)) / (1 - ω))) :=
      IsIntegral.sum _ fun k _ => (hσd k).mul (hνcong k)
    have hB : IsIntegral ℤ (∑ k, (((σ (dK k) : ℚ⟮ζ⟯) : ℂ) - d k ^ p) / (p : ℂ) *
        (classPowLeft N one (Pi.single k 1) p one : ℂ)) :=
      IsIntegral.sum _ fun k _ =>
        (isIntegral_algEquiv_sub_pow_div hn hζ hp hσ (dK k) (hdint k)).mul
          (isIntegral_algebraMap (R := ℤ)
            (x := ((classPowLeft N one (Pi.single k 1) p one : ℕ) : ℤ)))
    have hC : IsIntegral ℤ ((D2 ^ (p - 1) -
        ∑ k, d k ^ p * (classPowLeft N one (Pi.single k 1) p one : ℂ)) / (p : ℂ)) :=
      isIntegral_sum_dim_sq_pow_sub_div_prime hdet hfrob hS hsymm hone hd hddual hd1 hp
    have h1 : (u - D2 ^ (p - 1)) / (1 - ω) =
        ∑ k, ((σ (dK k) : ℚ⟮ζ⟯) : ℂ) *
          ((ν k - (classPowLeft N one (Pi.single k 1) p one : ℂ)) / (1 - ω)) +
        (∑ k, (((σ (dK k) : ℚ⟮ζ⟯) : ℂ) - d k ^ p) / (p : ℂ) *
          (classPowLeft N one (Pi.single k 1) p one : ℂ)) * ((p : ℂ) / (1 - ω)) -
        (D2 ^ (p - 1) - ∑ k, d k ^ p * (classPowLeft N one (Pi.single k 1) p one : ℂ)) /
          (p : ℂ) * ((p : ℂ) / (1 - ω)) := by
      have hA' : (∑ k, ((σ (dK k) : ℚ⟮ζ⟯) : ℂ) *
          ((ν k - (classPowLeft N one (Pi.single k 1) p one : ℂ)) / (1 - ω))) * (1 - ω) =
          ∑ k, ((σ (dK k) : ℚ⟮ζ⟯) : ℂ) *
            (ν k - (classPowLeft N one (Pi.single k 1) p one : ℂ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by field_simp
      have hB' : (∑ k, (((σ (dK k) : ℚ⟮ζ⟯) : ℂ) - d k ^ p) / (p : ℂ) *
          (classPowLeft N one (Pi.single k 1) p one : ℂ)) * (p : ℂ) =
          ∑ k, (((σ (dK k) : ℚ⟮ζ⟯) : ℂ) - d k ^ p) *
            (classPowLeft N one (Pi.single k 1) p one : ℂ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by field_simp
      have e : ∀ A B C : ℂ, (A + B * ((p : ℂ) / (1 - ω)) - C / (p : ℂ) * ((p : ℂ) / (1 - ω))) *
          (1 - ω) = A * (1 - ω) + B * (p : ℂ) - C := by
        intro A B C
        field_simp
      rw [div_eq_iff hω1, e, hA', hB', hu]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [h1]
    exact (hA.add (hB.mul hpω)).sub (hC.mul hpω)
  -- the orbit of the global dimension under the Frobenius automorphism
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  obtain ⟨m, hm⟩ : ∃ m, orderOf σ = m + 1 :=
    ⟨orderOf σ - 1, (Nat.succ_pred_eq_of_pos hfin.orderOf_pos).symm⟩
  let a : ℕ → ℂ := fun i => (((σ ^ i) DK : ℚ⟮ζ⟯) : ℂ)
  have ha0 : a 0 = D2 := by
    show ((((σ ^ 0) DK : ℚ⟮ζ⟯)) : ℂ) = D2
    rw [pow_zero, AlgEquiv.one_apply, hDK]
  have ha1 : a 1 = D2 * u := by
    show ((((σ ^ 1) DK : ℚ⟮ζ⟯)) : ℂ) = D2 * u
    rw [pow_one, hDu]
  have hane : ∀ i, a i ≠ 0 := fun i h =>
    hDKne ((map_eq_zero_iff (σ ^ i) (σ ^ i).injective).mp (Subtype.ext h))
  -- the quotient `σ D² / D²` in `ℚ(ζ)`
  let uK : ℚ⟮ζ⟯ := σ DK / DK
  have huK : (uK : ℂ) = u := by
    show ((σ DK / DK : ℚ⟮ζ⟯) : ℂ) = u
    rw [IntermediateField.coe_div, ← hDu, hDK, mul_div_cancel_left₀ _ hD2ne]
  have hE : ∀ i, IsIntegral ℤ (a (i + 1) / a i) := by
    intro i
    have h1 : a (i + 1) / a i = (((σ ^ i) uK : ℚ⟮ζ⟯) : ℂ) := by
      show ((((σ ^ (i + 1)) DK : ℚ⟮ζ⟯)) : ℂ) / ((((σ ^ i) DK : ℚ⟮ζ⟯)) : ℂ) = _
      rw [pow_succ, AlgEquiv.mul_apply, ← IntermediateField.coe_div, ← map_div₀]
    rw [h1]
    exact hmap (σ ^ i) uK (by rw [huK]; exact huint)
  obtain ⟨b, hb, hb'⟩ := exists_isIntegral_mul_sub_one_div_prime hp hω (m := m) a
    (by rw [ha0]; exact hD2int) hane
    (by
      show ((((σ ^ (m + 1)) DK : ℚ⟮ζ⟯)) : ℂ) = a 0
      rw [← hm, pow_orderOf_eq_one, AlgEquiv.one_apply, ha0, hDK])
    hE
    (by
      rw [ha1, ha0, mul_div_cancel_left₀ _ hD2ne]
      exact hcong)
  exact ⟨b, hb, by rwa [ha0] at hb'⟩

end ModularData

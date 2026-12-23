import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination

/-!
# The twist of two generators of `O_q(SL(2))` from a skein relation

In `O_{q²}(SL(2))`, a family of elements `P` that resolves the product of two generators by a
skein relation, and that is cut into products of generators by the counit, is the twist of the
two generators: the product in the other order, up to the scalar `q` or `q⁻¹`.
-/

noncomputable section

namespace QuantumGroup

namespace OqSL2

/-- **The twist of two generators from a skein relation.**  In `O_{q²}(SL(2))`, `q = r²`, let
`x s t` be the generator with the signs `s`, `t` (`QuantumGroup.OqSL2.signGen`), and let
`P`, `Y` be two families of elements indexed by four signs such that
`x η₁ μ₁ * x η₀ μ₀ = q • Y η₀ η₁ μ₀ μ₁ + q⁻¹ • P η₁ η₀ μ₀ μ₁`, such that `P` is the combination
of the products `x ν₁ μ₁ * x ν₀ μ₀` with the counits of `P ζ₀ ζ₁ ν₀ ν₁` as coefficients, and such
that `Y` vanishes when its first two signs are equal, vanishes at `(-, +, s, s)` and is
`r⁻²` at `(-, +, -, +)`.  Then `P s s μ₀ μ₁ = q • x s μ₁ * x s μ₀` and
`P + - μ₀ μ₁ = q⁻¹ • x - μ₁ * x + μ₀`. -/
theorem twist_of_skein {R : Type*} [CommRing R] (r : Rˣ)
    (P Y : ℤˣ → ℤˣ → ℤˣ → ℤˣ → OqSL2 R (r ^ 4))
    (hskein : ∀ η₀ η₁ μ₀ μ₁ : ℤˣ, (signGen η₁ μ₁ * signGen η₀ μ₀ : OqSL2 R (r ^ 4)) =
      ((r ^ 2 : Rˣ) : R) • Y η₀ η₁ μ₀ μ₁ + (((r ^ 2)⁻¹ : Rˣ) : R) • P η₁ η₀ μ₀ μ₁)
    (hcut : ∀ ζ₀ ζ₁ μ₀ μ₁ : ℤˣ, P ζ₀ ζ₁ μ₀ μ₁ =
      ∑ ν₀ : ℤˣ, ∑ ν₁ : ℤˣ, counit (P ζ₀ ζ₁ ν₀ ν₁) • (signGen ν₁ μ₁ * signGen ν₀ μ₀))
    (hsame : ∀ s μ₀ μ₁ : ℤˣ, Y s s μ₀ μ₁ = 0)
    (hright : ∀ s : ℤˣ, Y (-1) 1 s s = 0)
    (hgood : Y (-1) 1 (-1) 1 = ((r⁻¹ : Rˣ) : R) • ((r⁻¹ : Rˣ) : R) • (1 : OqSL2 R (r ^ 4))) :
    (∀ s μ₀ μ₁ : ℤˣ, P s s μ₀ μ₁ = ((r ^ 2 : Rˣ) : R) • (signGen s μ₁ * signGen s μ₀)) ∧
      ∀ μ₀ μ₁ : ℤˣ, P 1 (-1) μ₀ μ₁ =
        (((r ^ 2)⁻¹ : Rˣ) : R) • (signGen (-1) μ₁ * signGen 1 μ₀) := by
  -- the scalars: `u = r`, `v = r⁻¹`, `q = u²`, `q⁻¹ = v²`
  set u : R := (r : R) with hu
  set v : R := ((r⁻¹ : Rˣ) : R) with hv
  have huv : u * v = 1 := Units.mul_inv r
  have hq : ((r ^ 2 : Rˣ) : R) = u ^ 2 := Units.val_pow_eq_pow_val r 2
  have hq' : (((r ^ 2)⁻¹ : Rˣ) : R) = v ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [hq, hq'] at hskein ⊢
  have hqq : u ^ 2 * v ^ 2 = 1 := by linear_combination (u * v + 1) * huv
  -- the product of two generators in terms of `P`
  have hP : ∀ η₀ η₁ μ₀ μ₁ : ℤˣ, P η₁ η₀ μ₀ μ₁ =
      u ^ 2 • (signGen η₁ μ₁ * signGen η₀ μ₀ : OqSL2 R (r ^ 4)) -
        (u ^ 2 * u ^ 2) • Y η₀ η₁ μ₀ μ₁ := by
    intro η₀ η₁ μ₀ μ₁
    rw [hskein, smul_add, smul_smul, smul_smul, hqq, one_smul, add_sub_cancel_left]
  refine ⟨fun s μ₀ μ₁ => ?_, ?_⟩
  · rw [hP, hsame, smul_zero, sub_zero]
  -- the counits of `P + - ν₀ ν₁`
  have hε : ∀ ν₀ ν₁ : ℤˣ, counit (P 1 (-1) ν₀ ν₁) =
      u ^ 2 * (counit (signGen 1 ν₁ : OqSL2 R (r ^ 4)) * counit (signGen (-1) ν₀ : OqSL2 R (r ^ 4)))
        - u ^ 2 * u ^ 2 * counit (Y (-1) 1 ν₀ ν₁) := by
    intro ν₀ ν₁
    rw [hP, map_sub, map_smul, map_smul, map_mul, smul_eq_mul, smul_eq_mul]
  have e11 : counit (P 1 (-1) 1 1) = 0 := by
    rw [hε, hright, map_zero, signGen_neg_one_one, counit_c]
    ring
  have emm : counit (P 1 (-1) (-1) (-1)) = 0 := by
    rw [hε, hright, map_zero, signGen_one_neg_one, counit_b]
    ring
  have em1 : counit (P 1 (-1) (-1) 1) = 0 := by
    rw [hε, hgood, map_smul, map_smul, map_one, signGen_one_one, signGen_neg_one_neg_one,
      counit_a, counit_d, smul_eq_mul, smul_eq_mul]
    linear_combination (-(u ^ 2) * (u * v + 1)) * huv
  have e1m : counit (P 1 (-1) 1 (-1)) = -(u ^ 2 * u ^ 2 * counit (Y (-1) 1 1 (-1))) := by
    rw [hε, signGen_one_neg_one, counit_b]
    ring
  -- the cut of `P + -`
  have hcut' : ∀ μ₀ μ₁ : ℤˣ, P 1 (-1) μ₀ μ₁ =
      (-(u ^ 2 * u ^ 2 * counit (Y (-1) 1 1 (-1)))) •
        (signGen (-1) μ₁ * signGen 1 μ₀ : OqSL2 R (r ^ 4)) := by
    intro μ₀ μ₁
    have hsum : ∀ f : ℤˣ → OqSL2 R (r ^ 4), ∑ s : ℤˣ, f s = f 1 + f (-1) := fun f => by
      rw [UnitsInt.univ, Finset.sum_pair (by decide)]
    rw [hcut, hsum, hsum, hsum, e11, emm, em1, e1m, zero_smul, zero_smul, zero_smul, zero_add,
      zero_add, add_zero]
  -- the two expressions of `P + - - +`
  have h1 := hP (-1) 1 (-1) 1
  rw [hcut' (-1) 1, hgood, signGen_one_one, signGen_neg_one_neg_one, signGen_neg_one_one,
    signGen_one_neg_one, a_mul_d] at h1
  have hr4 : ((r ^ 4)⁻¹ : Rˣ) • (c * b : OqSL2 R (r ^ 4)) = v ^ 4 • (c * b) := by
    rw [Units.smul_def, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hr4] at h1
  -- `c * b` is a member of the monomial basis
  have hcb : (c * b : OqSL2 R (r ^ 4)) = monA R (r ^ 4) (1, 0, 1) := by
    simp [monA]
  have h2 : (-(u ^ 2 * u ^ 2 * counit (Y (-1) 1 1 (-1))) - v ^ 2) •
      monA R (r ^ 4) (1, 0, 1) = 0 := by
    have e1 : u ^ 2 * v ^ 4 = v ^ 2 := by linear_combination (v ^ 2 * (u * v + 1)) * huv
    have e2 : u ^ 2 * u ^ 2 * v * v = u ^ 2 := by linear_combination (u ^ 2 * (u * v + 1)) * huv
    rw [← hcb, sub_smul, h1, smul_add, smul_smul, smul_smul, smul_smul, e1, e2]
    abel
  have h3 : -(u ^ 2 * u ^ 2 * counit (Y (-1) 1 1 (-1))) - v ^ 2 = 0 := by
    have h4 := linearIndependent_iff.1 (linearIndependent_monA (R := R) (q := r ^ 4))
      (Finsupp.single (1, 0, 1) (-(u ^ 2 * u ^ 2 * counit (Y (-1) 1 1 (-1))) - v ^ 2))
      (by rw [Finsupp.linearCombination_single]; exact h2)
    exact Finsupp.single_eq_zero.1 h4
  intro μ₀ μ₁
  rw [hcut' μ₀ μ₁, sub_eq_zero.1 h3]

end OqSL2

end QuantumGroup

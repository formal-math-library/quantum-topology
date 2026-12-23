import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.NumberTheory.GoldenSquareRoot
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Automorphisms of the field of algebraic numbers that change signs

The field of algebraic numbers is `algebraicClosure ℚ ℂ`.

* `algebraicNumbers_exists_algEquiv_eq`: an algebraic number goes to any root of its minimal
  polynomial under some automorphism.
* `algebraicNumbers_exists_neg_of_quartic`, `algebraicNumbers_exists_swap_of_quartic`: the
  roots `±D`, `±E` of `X⁴ - 5X² + 5` are permuted transitively.
* `algebraicNumbers_exists_sign_inverse`: for some totally real `α` and some `σ` the conjugate
  `σ α` is positive and `σ⁻¹ α` is negative.
-/

open Polynomial

/-- A field automorphism of `ℂ` restricts to the algebraic numbers. -/
theorem algebraicNumbers_exists_restrict (f : ℂ ≃+* ℂ) :
    ∃ σ : Gal(algebraicClosure ℚ ℂ/ℚ), ∀ x : algebraicClosure ℚ ℂ, (σ x : ℂ) = f x :=
  ⟨algebraicClosure.algEquivOfAlgEquiv f.toRatAlgEquiv, fun _ => rfl⟩

/-- An algebraic number goes to any root of its minimal polynomial under some automorphism of the
algebraic numbers. -/
theorem algebraicNumbers_exists_algEquiv_eq {z w : ℂ} (hz : IsAlgebraic ℚ z)
    (hw : aeval w (minpoly ℚ z) = 0) :
    ∃ (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (h : z ∈ algebraicClosure ℚ ℂ),
      ((σ ⟨z, h⟩ : algebraicClosure ℚ ℂ) : ℂ) = w := by
  obtain ⟨f, hf⟩ := Complex.exists_ringEquiv_apply_eq_of_aeval_minpoly_eq_zero hz hw
  obtain ⟨σ, hσ⟩ := algebraicNumbers_exists_restrict f
  exact ⟨σ, mem_algebraicClosure_iff.2 hz, by rw [hσ, hf]⟩

/-- A root of `X⁴ - 5X² + 5` is algebraic and its minimal polynomial is this polynomial. -/
theorem algebraicNumbers_minpoly_quartic {r : ℂ} (hr : r ^ 4 - 5 * r ^ 2 + 5 = 0) :
    IsAlgebraic ℚ r ∧ minpoly ℚ r = X ^ 4 - 5 * X ^ 2 + 5 := by
  have hm : (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]).Monic := by monicity!
  exact ⟨⟨_, hm.ne_zero, (MinpolyRoots.aeval_quartic r).trans hr⟩,
    (minpoly.eq_of_irreducible_of_monic MinpolyRoots.irreducible_quartic
      ((MinpolyRoots.aeval_quartic r).trans hr) hm).symm⟩

/-- A root of `X⁴ - 5X² + 5` is sent to its negative by some automorphism. -/
theorem algebraicNumbers_exists_neg_of_quartic {r : ℂ} (hr : r ^ 4 - 5 * r ^ 2 + 5 = 0) :
    ∃ (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (h : r ∈ algebraicClosure ℚ ℂ),
      ((σ ⟨r, h⟩ : algebraicClosure ℚ ℂ) : ℂ) = -r := by
  obtain ⟨halg, hmin⟩ := algebraicNumbers_minpoly_quartic hr
  refine algebraicNumbers_exists_algEquiv_eq halg ?_
  rw [hmin, MinpolyRoots.aeval_quartic]
  linear_combination hr

/-- If `r` and `s` are roots of `X⁴ - 5X² + 5` with `r² + s² = 5`, some automorphism sends `r`
to `s` and `s` to `-r`. -/
theorem algebraicNumbers_exists_swap_of_quartic {r s : ℂ} (hr : r ^ 4 - 5 * r ^ 2 + 5 = 0)
    (hrs : r ^ 2 + s ^ 2 = 5) :
    ∃ (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (h : r ∈ algebraicClosure ℚ ℂ)
      (h' : s ∈ algebraicClosure ℚ ℂ), ((σ ⟨r, h⟩ : algebraicClosure ℚ ℂ) : ℂ) = s ∧
        ((σ ⟨s, h'⟩ : algebraicClosure ℚ ℂ) : ℂ) = -r := by
  have hs : s ^ 4 - 5 * s ^ 2 + 5 = 0 := by linear_combination hr + (s ^ 2 - r ^ 2) * hrs
  obtain ⟨halg, hmin⟩ := algebraicNumbers_minpoly_quartic hr
  obtain ⟨f, hf⟩ := Complex.exists_ringEquiv_apply_eq_of_aeval_minpoly_eq_zero halg
    (w := s) (by rw [hmin, MinpolyRoots.aeval_quartic]; exact hs)
  obtain ⟨σ, hσ⟩ := algebraicNumbers_exists_restrict f
  refine ⟨σ, mem_algebraicClosure_iff.2 halg,
    mem_algebraicClosure_iff.2 (algebraicNumbers_minpoly_quartic hs).1, by rw [hσ, hf], ?_⟩
  rw [hσ]
  have hsq : (r * s) ^ 2 = 5 := by linear_combination r ^ 2 * hrs - hr
  have e1 : f r ^ 2 + f s ^ 2 = 5 := by rw [← map_pow, ← map_pow, ← map_add, hrs, map_ofNat]
  have e2 : f s ^ 2 = r ^ 2 := by rw [hf] at e1; linear_combination e1 - hrs
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e | e
  · exfalso
    -- then `f` fixes `r s = √5` and sends `r²` to `s²`, against `r² = (5 ± r s) / 2`
    have key : f (r * s) = r * s := by rw [map_mul, hf, e, mul_comm]
    have h3 : r ^ 2 = s ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (r * s) ^ 2 = (2 * r ^ 2 - 5) ^ 2 by
        linear_combination hsq - 4 * hr) with h1 | h1
      · rw [h1, map_sub, map_mul, map_pow, map_ofNat, map_ofNat, hf] at key
        linear_combination -key / 2
      · rw [h1, map_neg, map_sub, map_mul, map_pow, map_ofNat, map_ofNat, hf] at key
        linear_combination key / 2
    have h4 : r ^ 2 = 5 / 2 := by linear_combination (hrs + h3) / 2
    have h5 : r ^ 4 = 25 / 4 := by linear_combination (r ^ 2 + 5 / 2) * h4
    norm_num [h4, h5] at hr
  · exact e

/-- For `α = 2 cos(2π/9)` and the automorphism `σ` with `σ ζ = ζ²` on the ninth roots of unity
the conjugate `σ α = 2 cos(4π/9)` is positive and `σ⁻¹ α = 2 cos(10π/9)` is negative. -/
theorem algebraicNumbers_exists_sign_inverse :
    ∃ (α : ℂ) (h : α ∈ algebraicClosure ℚ ℂ) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)),
      0 < ((σ ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ).re ∧
        ((σ ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ).im = 0 ∧
        ((σ.symm ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ).re < 0 := by
  set t : ℝ := 2 * Real.pi / 9 with ht
  set ζ : ℂ := Complex.exp ((t : ℂ) * Complex.I) with hζdef
  have hζ : IsPrimitiveRoot ζ 9 := by
    have h9 := Complex.isPrimitiveRoot_exp 9 (by norm_num)
    rw [hζdef, ht]
    convert h9 using 2
    push_cast
    ring
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (by norm_num)).tower_top
  obtain ⟨f, hf⟩ := Complex.exists_ringEquiv_apply_eq_pow hζ (by norm_num : 0 < 9)
    (u := 2) (by decide)
  obtain ⟨σ, hσ⟩ := algebraicNumbers_exists_restrict f
  have hz : ζ ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.2 hint.isAlgebraic
  let z : algebraicClosure ℚ ℂ := ⟨ζ, hz⟩
  have h1 : σ z = z ^ 2 := Subtype.ext (by rw [hσ]; simpa [z] using hf)
  have h9 : z ^ 9 = 1 := Subtype.ext (by simpa [z] using hζ.pow_eq_one)
  have h5 : σ.symm z = z ^ 5 := by
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply, map_pow, h1, ← pow_mul]
    calc z = z ^ 9 * z := by rw [h9, one_mul]
      _ = z ^ (2 * 5) := by ring
  have hre : ∀ n : ℕ, ((z ^ n + (z ^ n)⁻¹ : algebraicClosure ℚ ℂ) : ℂ).re =
      2 * Real.cos (n * t) := by
    intro n
    simp only [z]
    push_cast
    rw [Complex.add_re, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    have e1 : (n : ℂ) * ((t : ℂ) * Complex.I) = ((n * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : -((n : ℂ) * ((t : ℂ) * Complex.I)) = ((-(n * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e2, e1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have him : ((z ^ 2 + (z ^ 2)⁻¹ : algebraicClosure ℚ ℂ) : ℂ).im = 0 := by
    simp only [z]
    push_cast
    rw [Complex.add_im, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    simp [Complex.exp_im]
  refine ⟨((z + z⁻¹ : algebraicClosure ℚ ℂ) : ℂ), (z + z⁻¹).2, σ, ?_, ?_, ?_⟩
  rotate_left
  · rw [map_add, map_inv₀, h1]
    exact him
  rotate_left
  · rw [map_add, map_inv₀, h1, hre]
    have := Real.cos_pos_of_mem_Ioo (x := (2 : ℕ) * t) (by
      constructor <;> rw [ht] <;> push_cast <;> linarith [Real.pi_pos])
    linarith
  · rw [map_add, map_inv₀, h5, hre]
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := (5 : ℕ) * t)
      (by rw [ht]; push_cast; linarith [Real.pi_pos])
      (by rw [ht]; push_cast; linarith [Real.pi_pos])
    linarith

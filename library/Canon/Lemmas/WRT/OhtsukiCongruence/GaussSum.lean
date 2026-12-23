/-
Quadratic Gauss sums and the formal Gaussian transform.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.Basic
import Canon.Lemmas.WRT.OhtsukiCongruence.Laplace
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The quadratic Gauss sum as a Gaussian transform

Let `ζ` be a primitive `p`-th root of unity, `p` an odd prime, and `χ` the character `a ↦ ζ ^ a`
of `ℤ/p`. The sum of `g(x) χ(f x²)` over residues, divided by the Gauss sum of `χ(f x²)`, is
congruent to order `p - 1` to the formal Gaussian transform of any combination of exponentials
that represents `g`; so it is for a product of factors `χ(x + α) - χ(-(x + α))`.

## Main results

* `OhtsukiGauss.isCongr_addChar`: `χ(r) ≡ (1 + X) ^ r`.
* `OhtsukiGauss.sum_addChar_sq`: `∑ χ(f x²) = (f/p) ∑ χ(x²)`.
* `OhtsukiGauss.Represents.factor_mul`, `OhtsukiGauss.represents_prod`
-/

noncomputable section

open Finset CyclotomicAdic LaurentPolynomial OhtsukiLaplace

namespace OhtsukiGauss

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

/-- The denominator of a `p`-integral number is invertible modulo `p`. -/
theorem natCast_den_ne_zero {r : ℚ} (hr : IsPIntegral p r) : (r.den : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- The character `a ↦ ζ ^ a` of `ℤ/p`. -/
def character (hζ : IsPrimitiveRoot ζ p) : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p hζ.pow_eq_one

variable (hζ : IsPrimitiveRoot ζ p)

/-- The character raises `ζ` to the residue. -/
theorem character_apply (a : ZMod p) : character hζ a = ζ ^ a.val :=
  rfl

/-- For a `p`-integral `r`, the value of the character at `r mod p` is congruent to `(1 + X) ^ r`. -/
theorem isCongr_addChar {r : ℚ} (hr : IsPIntegral p r) :
    IsCongr p ζ (p - 1) (qPow r) (character hζ (r : ZMod p)) := by
  set a := ((r : ZMod p)).val with ha
  have hden := natCast_den_ne_zero hr
  have hdvd : (p : ℤ) ∣ r.num - (a : ℤ) * r.den := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha, ZMod.natCast_zmod_val, Rat.cast_def, div_mul_cancel₀ _ hden, sub_self]
  obtain ⟨e, he⟩ := hdvd
  refine isCongr_binomialSeries hζ hr (e := (e : ℚ) * (r.den : ℚ)⁻¹) ?_ ?_
  · exact (isPIntegral_intCast e).mul (isPIntegral_inv (by
      rw [Rat.num_natCast]; exact_mod_cast hr))
  · have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have h : (r.num : ℚ) - a * r.den = p * e := by exact_mod_cast he
    field_simp
    linear_combination h + r.mul_den_eq_num

/-- The character is primitive. -/
theorem character_isPrimitive : (character hζ).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root p hζ

variable (hp2 : p ≠ 2)

include hp2 in
/-- The residue field has odd characteristic. -/
theorem ringChar_ne_two : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- The quadratic character, with values in `ℂ`. -/
abbrev legendre (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

include hp2 in
/-- A quadratic exponential sum is a Gauss sum. -/
theorem sum_addChar_sq {f : ZMod p} (hf : f ≠ 0) :
    ∑ x, character hζ (f * x ^ 2) = legendre p f * gaussSum (legendre p) (character hζ) := by
  have hF := ringChar_ne_two (p := p) hp2
  set ψ := character hζ
  have hne : ψ.mulShift f ≠ 1 := character_isPrimitive hζ hf
  have h1 : ∑ x, ψ (f * x ^ 2) =
      ∑ a, ((quadraticChar (ZMod p) a : ℂ) + 1) * ψ (f * a) := by
    rw [← sum_fiberwise univ (fun x : ZMod p => x ^ 2) fun x => ψ (f * x ^ 2)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun x hx => show ψ (f * x ^ 2) = ψ (f * a) by
      rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    congr 1
    have := quadraticChar_card_sqrts hF a
    rw [Set.toFinset_ofPred] at this
    exact_mod_cast this
  have h2 : ∑ a, ψ (f * a) = 0 := AddChar.sum_eq_zero_of_ne_one hne
  have h3 := gaussSum_mulShift (legendre p) ψ (Units.mk0 f hf)
  have hsq : legendre p f * legendre p f = 1 := by
    rw [← map_mul, ← sq]
    simp [quadraticChar_sq_one' hf]
  rw [h1, ← h3, ← mul_assoc, Units.val_mk0, hsq, one_mul, gaussSum]
  simp only [add_mul, one_mul, sum_add_distrib, h2, add_zero]
  exact sum_congr rfl fun a _ => by simp [AddChar.mulShift_apply]

include hp2 in
/-- The quadratic Gauss sum does not vanish. -/
theorem sum_addChar_sq_ne_zero {f : ZMod p} (hf : f ≠ 0) :
    ∑ x, character hζ (f * x ^ 2) ≠ 0 := by
  rw [sum_addChar_sq hζ hp2 hf]
  have hχ : legendre p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).2
      (quadraticChar_ne_one (ringChar_ne_two hp2))
  have h := gaussSum_sq hχ ((quadraticChar_isQuadratic (ZMod p)).comp _)
    (character_isPrimitive hζ)
  refine mul_ne_zero ?_ fun h0 => ?_
  · rcases quadraticChar_dichotomy hf with h | h <;> simp [h]
  · rw [h0, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h
    rcases h with h | h
    · rcases quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.2 one_ne_zero) with h' | h' <;>
        simp [h'] at h
    · simp [hp.out.ne_zero] at h

include hp2 in
/-- Completing the square. -/
theorem sum_addChar_sq_add {f : ZMod p} (hf : f ≠ 0) (e : ZMod p) :
    ∑ x, character hζ (f * x ^ 2 + e * x) =
      character hζ (-(e ^ 2) / (4 * f)) * ∑ x, character hζ (f * x ^ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (e / (2 * f)))]
  refine sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight, h4]
  congr 1
  field_simp
  ring

/-- A combination of exponentials `a` represents `g` for the framing `f` when the normalised Gauss
sums of all shifts of `g` are congruent to the Gaussian transforms of the shifts of `a`. -/
def Represents (f : ℚ) (a : LaurentPolynomial (PowerSeries ℚ)) (g : ZMod p → ℂ) : Prop :=
  ∀ e : ℤ, IsCongr p ζ (p - 1) (laplace f (T e * a))
    ((∑ x, character hζ ((f : ZMod p) * x ^ 2 + (e : ZMod p) * x) * g x) /
      ∑ x, character hζ ((f : ZMod p) * x ^ 2))

include hp2 in
/-- The constant one represents the constant function. -/
theorem represents_one {f : ℚ} (hf : IsPIntegral p f) (hfn : ¬ (p : ℤ) ∣ f.num) :
    Represents hζ f 1 (fun _ => 1) := by
  intro e
  have hden := natCast_den_ne_zero hf
  have hnum : (f.num : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hf0 : (f : ZMod p) ≠ 0 := by rw [Rat.cast_def]; exact div_ne_zero hnum hden
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hf' : f ≠ 0 := fun h => hfn (by simp [h])
  have hint : IsPIntegral p (-((e : ℚ) ^ 2) / (4 * f)) := by
    rw [show -((e : ℚ) ^ 2) / (4 * f) = ((-(e ^ 2) * f.den : ℤ) : ℚ) * ((4 * f.num : ℤ) : ℚ)⁻¹ by
      conv_lhs => rw [← f.num_div_den]
      push_cast
      field_simp]
    refine (isPIntegral_intCast _).mul (isPIntegral_inv ?_)
    rw [Rat.num_intCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact mul_ne_zero h4 hnum
  simp only [mul_one, laplace]
  rw [show (T e : LaurentPolynomial (PowerSeries ℚ)) = C 1 * T e by simp, substExp_C_mul_T,
    one_mul, sum_addChar_sq_add hζ hp2 hf0,
    mul_div_cancel_right₀ _ (sum_addChar_sq_ne_zero hζ hp2 hf0)]
  convert isCongr_addChar hζ hint using 2
  set r : ℚ := -((e : ℚ) ^ 2) / (4 * f) with hr
  have h4den : ((4 * f : ℚ).den : ZMod p) ≠ 0 :=
    natCast_den_ne_zero ((by exact_mod_cast isPIntegral_natCast 4 : IsPIntegral p (4 : ℚ)).mul hf)
  have hcast : ((r * (4 * f) : ℚ) : ZMod p) = ((-(e ^ 2) : ℤ) : ℚ) := by
    rw [hr, div_mul_cancel₀ _ (by simp [hf'])]
    push_cast
    rfl
  rw [Rat.cast_intCast, Rat.cast_mul_of_ne_zero (natCast_den_ne_zero hint) h4den,
    Rat.cast_mul_of_ne_zero (by simp) hden] at hcast
  rw [div_eq_iff (mul_ne_zero h4 hf0)]
  push_cast at hcast
  simpa using hcast.symm

/-- A factor `y q ^ α - y⁻¹ q ^ (-α)` stands for `χ(x + α) - χ(-(x + α))`. -/
theorem Represents.factor_mul {f α : ℚ} (hα : IsPIntegral p α)
    {a : LaurentPolynomial (PowerSeries ℚ)} {g : ZMod p → ℂ} (h : Represents hζ f a g) :
    Represents hζ f ((C (qPow α) * T 1 - C (qPow (-α)) * T (-1)) * a)
      fun x => (character hζ (x + (α : ZMod p)) - character hζ (-(x + (α : ZMod p)))) * g x := by
  intro e
  set ψ := character hζ
  have key : T e * ((C (qPow α) * T 1 - C (qPow (-α)) * T (-1)) * a) =
      C (qPow α) * (T (e + 1) * a) - C (qPow (-α)) * (T (e + -1) * a) := by
    rw [T_add, T_add]; ring
  have hC : ∀ (c : PowerSeries ℚ) (b : LaurentPolynomial (PowerSeries ℚ)),
      laplace f (C c * b) = c * laplace f b := fun c b => by
    induction b using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
    | C_mul_T n d =>
      rw [← mul_assoc, ← map_mul, laplace, substExp_C_mul_T, substExp_C_mul_T, mul_assoc]
  rw [key, map_sub, hC, hC]
  have hneg : ((-α : ℚ) : ZMod p) = -(α : ZMod p) := Rat.cast_neg α
  convert ((isCongr_addChar hζ hα).mul (h (e + 1))).sub
    ((isCongr_addChar hζ hα.neg).mul (h (e + -1))) using 1
  rw [hneg, mul_div_assoc', mul_div_assoc', ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  push_cast
  simp only [← mul_assoc, ← AddChar.map_add_eq_mul, mul_sub, sub_mul, ψ]
  ring_nf

/-- A product of antisymmetrised exponentials represents the product of characters. -/
theorem represents_prod {f : ℚ} (hp2 : p ≠ 2) (hf : IsPIntegral p f) (hfn : ¬ (p : ℤ) ∣ f.num)
    {ι : Type*} (s : Finset ι) (α : ι → ℚ) (hα : ∀ i ∈ s, IsPIntegral p (α i)) :
    Represents hζ f (∏ i ∈ s, (C (qPow (α i)) * T 1 - C (qPow (-α i)) * T (-1)))
      fun x => ∏ i ∈ s,
        (character hζ (x + (α i : ZMod p)) - character hζ (-(x + (α i : ZMod p)))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using represents_one hζ hp2 hf hfn
  | insert j s hj ih =>
    simp only [prod_insert hj]
    exact (ih fun i hi => hα i (mem_insert_of_mem hi)).factor_mul hζ (hα j (mem_insert_self j s))

include hp2 in
/-- The normalised Gauss sum of a product of `2 m` factors is congruent to its Gaussian
transform, a series divisible by `X ^ m`. -/
theorem isCongr_prod_sum {f : ℚ} (hf : IsPIntegral p f) (hfn : ¬ (p : ℤ) ∣ f.num)
    {ι : Type*} (s : Finset ι) (α : ι → ℚ) (hα : ∀ i ∈ s, IsPIntegral p (α i)) :
    IsCongr p ζ (p - 1)
      (laplace f (∏ i ∈ s, (C (qPow (α i)) * T 1 - C (qPow (-α i)) * T (-1))))
      ((∑ x, character hζ ((f : ZMod p) * x ^ 2) * ∏ i ∈ s,
          (character hζ (x + (α i : ZMod p)) - character hζ (-(x + (α i : ZMod p))))) /
        ∑ x, character hζ ((f : ZMod p) * x ^ 2)) := by
  simpa using represents_prod hζ hp2 hf hfn s α hα 0

end OhtsukiGauss

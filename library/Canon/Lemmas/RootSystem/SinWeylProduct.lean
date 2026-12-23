/-
Weyl's product at the root of unity `exp(πi/ℓ)`: a power of `2i` times a product of sines, which
is positive on the Weyl alcove.
-/
import Canon.Lemmas.RootSystem.AlcoveWalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Weyl's product as a product of sines

Let `C` be a Cartan datum of finite type and `ζ` the complex number `exp(πi/ℓ)`.  A factor
`ζ ^ n - ζ ^ (-n)` of Weyl's product `CartanDatum.qWeylProduct C ζ y` is `2i sin(πn/ℓ)`, so
Weyl's product is a power of `2i` times the real number

`CartanDatum.sinWeylProduct C ℓ y = ∏ β > 0, sin(π (β, y) / ℓ)`,

the product over the positive roots, with `(β, y) = C.form β y` the pairing of the root lattice
with the weight lattice.

* `CartanDatum.qWeylProduct_eq_sinWeylProduct`: the comparison of the two products.
* `CartanDatum.IsSimple.sinWeylProduct_add_rho_pos`: for the Cartan datum of a simple Lie
  algebra, a number `ℓ` divisible by the symmetrizers and a weight `x` of the Weyl alcove at
  `ℓ`, the product of sines at `x + ρ` is positive: every `(β, x + ρ)` lies strictly between `0`
  and `ℓ`.
* `CartanDatum.sinWeylDim C ℓ x`: the quotient of the products at `x + ρ` and at `ρ`, the
  quantum dimension of the weight `x` at `exp(πi/ℓ)`; it is positive on the alcove
  (`CartanDatum.IsSimple.sinWeylDim_pos`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The product of sines `∏ β > 0, sin(π (β, y) / ℓ)` over the positive roots `β` of a Cartan
datum, at a weight `y` and a natural number `ℓ`: up to a power of `2i` it is Weyl's product at
the root of unity `exp(πi/ℓ)`.  It is `1` when the set of positive roots is infinite. -/
noncomputable def sinWeylProduct (ℓ : ℕ) (y : I → ℤ) : ℝ :=
  ∏ᶠ β ∈ C.positiveRoots, Real.sin (Real.pi * C.form β y / ℓ)

/-- Weyl's quotient `∏ β > 0, sin(π (β, x + ρ) / ℓ) / sin(π (β, ρ) / ℓ)` of the products of
sines at `x + ρ` and at `ρ`: the quantum dimension of the highest weight `x` at the root of
unity `exp(πi/ℓ)`. -/
noncomputable def sinWeylDim (ℓ : ℕ) (x : I → ℤ) : ℝ :=
  C.sinWeylProduct ℓ (x + C.rho) / C.sinWeylProduct ℓ C.rho

/-- The product of sines as a product over the finite set of the positive roots. -/
theorem sinWeylProduct_eq_prod (hC : C.IsFiniteType) (ℓ : ℕ) (y : I → ℤ) :
    C.sinWeylProduct ℓ y = ∏ β ∈ hC.finite_positiveRoots.toFinset,
      Real.sin (Real.pi * C.form β y / ℓ) :=
  finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots

omit [Fintype I] in
/-- A factor of Weyl's product at `ζ = exp(πi/ℓ)`: `ζ ^ n - ζ ^ (-n) = 2i sin(πn/ℓ)`. -/
theorem zpow_sub_zpow_neg_eq_sin {ζ : ℂˣ} {ℓ : ℕ}
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (n : ℤ) :
    ((ζ ^ n : ℂˣ) : ℂ) - ((ζ ^ (-n) : ℂˣ) : ℂ) =
      2 * Complex.I * (Real.sin (Real.pi * n / ℓ) : ℂ) := by
  have h : ∀ m : ℤ, ((ζ ^ m : ℂˣ) : ℂ) = Complex.exp ((Real.pi * m / ℓ : ℝ) * Complex.I) := by
    intro m
    rw [Units.val_zpow_eq_zpow_val, hζ, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h, h, Complex.ofReal_sin, Complex.sin]
  have h1 : ((Real.pi * ((-n : ℤ) : ℝ) / ℓ : ℝ) : ℂ) * Complex.I =
      -((Real.pi * (n : ℝ) / ℓ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp (((Real.pi * (n : ℝ) / ℓ : ℝ) : ℂ) * Complex.I) -
    Complex.exp (-((Real.pi * (n : ℝ) / ℓ : ℝ) : ℂ) * Complex.I)) * hI

/-- **Weyl's product at `exp(πi/ℓ)`.**  For a Cartan datum of finite type with `N` positive
roots, Weyl's product at `ζ = exp(πi/ℓ)` is `(2i) ^ N` times the product of sines. -/
theorem qWeylProduct_eq_sinWeylProduct (hC : C.IsFiniteType) {ζ : ℂˣ} {ℓ : ℕ}
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (y : I → ℤ) :
    C.qWeylProduct ζ y =
      (2 * Complex.I) ^ hC.finite_positiveRoots.toFinset.card * (C.sinWeylProduct ℓ y : ℂ) := by
  rw [C.qWeylProduct_eq_prod ζ hC, C.sinWeylProduct_eq_prod hC, Complex.ofReal_prod,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun β _ => zpow_sub_zpow_neg_eq_sin hζ _

variable {C}

/-- For the Cartan datum of a simple Lie algebra, a number `ℓ` divisible by all symmetrizers,
a weight `x` of the Weyl alcove at `ℓ` and a positive root `β`, the number `(β, x + ρ)` lies
strictly between `0` and `ℓ`. -/
theorem IsSimple.form_add_rho_mem_Ioo (hC : C.IsSimple) {ℓ : ℕ} (hℓ : ∀ i, C.d i ∣ ℓ)
    {x : I → ℤ} (hx : x ∈ C.alcove ℓ) {β : I → ℤ} (hβ : β ∈ C.positiveRoots) :
    0 < C.form β (x + C.rho) ∧ C.form β (x + C.rho) < ℓ := by
  refine ⟨C.form_pos hβ.2 (ne_zero_of_mem_roots hβ.1) fun j =>
    add_pos_of_nonneg_of_pos (C.isDominant_of_mem_alcove hx j) zero_lt_one, ?_⟩
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
  have hlt := hC.form_lt_of_mem_alcove hx hβ.1 hi
  rwa [Nat.gcd_eq_right (hℓ i), Nat.div_mul_cancel (hℓ i)] at hlt

/-- **The product of sines is positive on the Weyl alcove.**  For the Cartan datum of a simple
Lie algebra, a number `ℓ` divisible by all symmetrizers and a weight `x` of the Weyl alcove at
`ℓ`, the product `∏ β > 0, sin(π (β, x + ρ) / ℓ)` is positive. -/
theorem IsSimple.sinWeylProduct_add_rho_pos (hC : C.IsSimple) {ℓ : ℕ} (hℓ : ∀ i, C.d i ∣ ℓ)
    {x : I → ℤ} (hx : x ∈ C.alcove ℓ) : 0 < C.sinWeylProduct ℓ (x + C.rho) := by
  rw [C.sinWeylProduct_eq_prod hC.1]
  refine Finset.prod_pos fun β hβ => ?_
  obtain ⟨h0, h1⟩ := hC.form_add_rho_mem_Ioo hℓ hx ((Set.Finite.mem_toFinset _).mp hβ)
  have hℓ0 : (0 : ℝ) < ℓ := by
    have : (0 : ℤ) < ℓ := h0.trans h1
    exact_mod_cast this
  have h0' : (0 : ℝ) < C.form β (x + C.rho) := by exact_mod_cast h0
  have h1' : (C.form β (x + C.rho) : ℝ) < ℓ := by exact_mod_cast h1
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos h0') hℓ0) ?_
  rw [div_lt_iff₀ hℓ0]
  exact mul_lt_mul_of_pos_left h1' Real.pi_pos

/-- **Weyl's quotient is positive on the Weyl alcove.**  For the Cartan datum of a simple Lie
algebra and a number `ℓ` divisible by all symmetrizers whose Weyl alcove contains the weight
`0`, Weyl's quotient of products of sines is positive at every weight of the alcove. -/
theorem IsSimple.sinWeylDim_pos (hC : C.IsSimple) {ℓ : ℕ} (hℓ : ∀ i, C.d i ∣ ℓ)
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) {x : I → ℤ} (hx : x ∈ C.alcove ℓ) :
    0 < C.sinWeylDim ℓ x := by
  have h := hC.sinWeylProduct_add_rho_pos hℓ h0
  rw [zero_add] at h
  exact div_pos (hC.sinWeylProduct_add_rho_pos hℓ hx) h

end CartanDatum

end QuantumGroup

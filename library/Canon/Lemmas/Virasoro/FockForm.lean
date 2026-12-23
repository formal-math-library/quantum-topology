/-
The Heisenberg-invariant form on the Fock space of a free boson and the adjoint of the Virasoro
operators for it.
-/
import Canon.Lemmas.Virasoro.IrreducibleQuotient
import Canon.Lemmas.Virasoro.OscillatorTorus
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The contravariant form on the Fock space

On `ℂ[x₁, x₂, …]` the symmetric bilinear form in which the monomials are orthogonal and the
monomial `∏ x_{i+1}^{s i}` has the square `∏ (s i)! / (i+1)^{s i}` makes `a k` adjoint to
`a (-k)`, and hence `L n` adjoint to `L (-n)`, for every momentum.  It pairs a polynomial with
real coefficients positively with itself.

For a real momentum the submodule that the vacuum generates is stable under conjugation of the
coefficients, so the form is non-degenerate on each of its levels.  Hence every polynomial has an
orthogonal projection to this submodule, and the projection commutes with the `L n`.

## Main definitions and results

* `Virasoro.Oscillator.form`, `form_a_left`, `form_L_left`: the form and the adjoints.
* `Virasoro.Oscillator.levelSpace`: the polynomials of one level.
* `Virasoro.Oscillator.cyclicSpan μ`: the span of the descendants of the vacuum.
* `Virasoro.Oscillator.cyclicProjection μ`, `cyclicProjection_L`: the projection.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Virasoro.Oscillator

/-- The square of the monomial with exponents `s`: `∏ (s i)! / (i+1)^{s i}`. -/
def monomialSquare (s : ℕ →₀ ℕ) : ℂ :=
  s.prod fun i k => (k.factorial : ℂ) / ((i : ℂ) + 1) ^ k

/-- Raising one exponent multiplies the square of a monomial by `(s i + 1) / (i + 1)`. -/
theorem monomialSquare_add_single (s : ℕ →₀ ℕ) (i : ℕ) :
    monomialSquare (s + Finsupp.single i 1) =
      monomialSquare s * ((s i : ℂ) + 1) / ((i : ℂ) + 1) := by
  classical
  let f : ℕ → ℕ → ℂ := fun i k => (k.factorial : ℂ) / ((i : ℂ) + 1) ^ k
  have h0 : ∀ j, f j 0 = 1 := fun j => by simp [f]
  have hs : ∀ t : ℕ →₀ ℕ, t.support ⊆ insert i s.support →
      monomialSquare t = f i (t i) * ∏ j ∈ s.support.erase i, f j (t j) := fun t ht => by
    rw [monomialSquare, Finsupp.prod_of_support_subset t ht f (fun j _ => h0 j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i s.support), Finset.erase_insert_eq_erase]
  rw [hs (s + Finsupp.single i 1) (Finsupp.support_add.trans (Finset.union_subset
        (Finset.subset_insert _ _) (Finsupp.support_single_subset.trans (by simp)))),
    hs s (Finset.subset_insert _ _)]
  rw [Finset.prod_congr rfl (fun j hj => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero])]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, f, Nat.factorial_succ, pow_succ]
  have hi : ((i : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero i
  push_cast
  field_simp

/-- The bilinear form on the Fock space in which the monomials are orthogonal, with the squares
`monomialSquare`. -/
def form : Fock →ₗ[ℂ] Fock →ₗ[ℂ] ℂ :=
  (basisMonomials ℕ ℂ).constr ℂ fun s => monomialSquare s • lcoeff ℂ s

/-- The pairing of a monomial with a polynomial reads one coefficient. -/
theorem form_monomial (s : ℕ →₀ ℕ) (a : ℂ) (q : Fock) :
    form (monomial s a) q = a * monomialSquare s * coeff s q := by
  have h : monomial s a = a • basisMonomials ℕ ℂ s := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, form, Module.Basis.constr_basis]
  simp [mul_assoc]

/-- The form is symmetric. -/
theorem form_comm (p q : Fock) : form p q = form q p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    induction q using MvPolynomial.induction_on' with
    | monomial t b =>
      rw [form_monomial, form_monomial, coeff_monomial, coeff_monomial]
      by_cases h : s = t
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- The constant polynomial reads the constant coefficient. -/
theorem form_one_left (q : Fock) : form 1 q = coeff 0 q := by
  rw [show (1 : Fock) = monomial 0 1 from rfl, form_monomial]
  simp [monomialSquare]

/-- Multiplication by a variable is adjoint to `∂/∂x_{i+1}` divided by `i + 1`. -/
theorem form_X_mul (i : ℕ) (p q : Fock) :
    form (X i * p) q = ((i : ℂ) + 1)⁻¹ * form p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [X, monomial_mul, one_mul, add_comm, form_monomial, form_monomial, coeff_pderiv,
      monomialSquare_add_single]
    ring
  | add p r hp hr => rw [mul_add]; simp only [map_add, LinearMap.add_apply, hp, hr, mul_add]

/-- The operator `a k` for `k = i + 1`. -/
theorem a_natCast_add_one (μ : ℂ) (i : ℕ) (p : Fock) : a μ ((i : ℤ) + 1) p = pderiv i p := by
  rw [a, x_of_nonpos (by omega), if_neg (by omega), d_natCast_add_one]
  simp

/-- The operator `a k` for `k = -(i + 1)`. -/
theorem a_neg_natCast_add_one (μ : ℂ) (i : ℕ) (p : Fock) :
    a μ (-((i : ℤ) + 1)) p = ((i : ℂ) + 1) • (X i * p) := by
  rw [a, d_of_nonpos (by omega), if_neg (by omega), neg_neg, x_natCast_add_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
    Derivation.zero_apply, zero_add, M_apply, add_zero]
  push_cast
  simp

/-- The operator `a 0` is the momentum. -/
theorem a_zero_apply (μ : ℂ) (p : Fock) : a μ 0 p = μ • p := by
  rw [a, d_of_nonpos le_rfl, if_pos rfl]
  simp

/-- An integer is zero, a positive or a negative successor. -/
theorem eq_zero_or_natCast_add_one (k : ℤ) :
    k = 0 ∨ (∃ i : ℕ, k = (i : ℤ) + 1) ∨ ∃ i : ℕ, k = -((i : ℤ) + 1) := by
  rcases lt_trichotomy k 0 with h | h | h
  · exact Or.inr (Or.inr ⟨(-k - 1).toNat, by omega⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨(k - 1).toNat, by omega⟩)

/-- The Heisenberg operator `a k` is adjoint to `a (-k)`. -/
theorem form_a_left (μ : ℂ) (k : ℤ) (p q : Fock) : form (a μ k p) q = form p (a μ (-k) q) := by
  have key : ∀ (i : ℕ) (p q : Fock),
      form (a μ (-((i : ℤ) + 1)) p) q = form p (a μ ((i : ℤ) + 1) q) := fun i p q => by
    rw [a_neg_natCast_add_one, map_smul, LinearMap.smul_apply, form_X_mul, a_natCast_add_one,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero i), one_mul]
  rcases eq_zero_or_natCast_add_one k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [a_zero_apply]
  · rw [form_comm, ← key, form_comm]
  · rw [key, neg_neg]

/-- The commutator of `L n` and `a k`, applied to a polynomial. -/
theorem L_a_apply (μ : ℂ) (n k : ℤ) (p : Fock) :
    L μ n (a μ k p) = a μ k (L μ n p) - (k : ℂ) • a μ (n + k) p := by
  have h := congrArg (fun T : Module.End ℂ Fock => T p) (lie_L_a μ n k)
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  module

/-- The constant term of `L n 1` is that of `L (-n) 1`. -/
theorem coeff_zero_L_one (μ : ℂ) (n : ℤ) :
    coeff 0 (L μ n 1) = if n = 0 then μ ^ 2 / 2 else 0 := by
  have hx : ∀ k : ℤ, coeff 0 (x k) = 0 := fun k => by
    unfold x; split_ifs <;> simp
  have hq : coeff 0 (q n) = 0 := by
    rw [q, coeff_smul, coeff_sum, Finset.sum_eq_zero, smul_zero]
    intro j _
    rw [coeff_smul, ← constantCoeff_eq, map_mul, constantCoeff_eq, hx, zero_mul, smul_zero]
  rw [L_apply_one]
  split_ifs <;> simp [hq, hx]

/-- The Virasoro operator `L n` is adjoint to `L (-n)`, for every momentum. -/
theorem form_L_left (μ : ℂ) (n : ℤ) (p q : Fock) :
    form (L μ n p) q = form p (L μ (-n) q) := by
  let E : Fock → Fock → ℂ := fun p q => form (L μ n p) q - form p (L μ (-n) q)
  have hstep : ∀ (k : ℤ) (p q : Fock), E (a μ k p) q = E p (a μ (-k) q) := fun k p q => by
    simp only [E, L_a_apply, form_a_left, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, Int.cast_neg, neg_smul, neg_add]
    simp only [sub_neg_eq_add, map_smul, map_neg, smul_eq_mul]
    ring
  have hX : ∀ (i : ℕ) (p : Fock), X i * p = ((i : ℂ) + 1)⁻¹ • a μ (-((i : ℤ) + 1)) p :=
    fun i p => by
      rw [a_neg_natCast_add_one, smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero i), one_smul]
  have h1 : ∀ q, E 1 q = 0 := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc : (C c : Fock) = c • (1 : Fock) := by rw [smul_eq_C_mul, mul_one]
      simp only [E, hc, map_smul, smul_eq_mul]
      rw [form_comm _ 1, form_one_left, form_one_left, coeff_zero_L_one, coeff_zero_L_one]
      simp
    | add p q hp hq =>
      simp only [E, map_add] at hp hq ⊢
      linear_combination hp + hq
    | mul_X p i hp =>
      rw [mul_comm, hX]
      have h2 := hstep ((i : ℤ) + 1) 1 p
      have h3 : a μ ((i : ℤ) + 1) 1 = 0 := by rw [a_natCast_add_one, pderiv_one]
      rw [h3] at h2
      have h4 : E 1 (a μ (-((i : ℤ) + 1)) p) = 0 := by
        rw [← h2]; simp [E]
      simp only [E] at h4 ⊢
      simp only [map_smul, smul_eq_mul]
      linear_combination ((i : ℂ) + 1)⁻¹ * h4
  have hE : ∀ q, E p q = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro q
      have hc : (C c : Fock) = c • (1 : Fock) := by rw [smul_eq_C_mul, mul_one]
      have h := h1 q
      simp only [E] at h ⊢
      simp only [hc, map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * h
    | add p r hp hr =>
      intro q
      have h := hp q
      have h' := hr q
      simp only [E, map_add, LinearMap.add_apply] at h h' ⊢
      linear_combination h + h'
    | mul_X p i hp =>
      intro q
      rw [mul_comm, hX]
      have h := hstep (-((i : ℤ) + 1)) p q
      rw [hp] at h
      simp only [E] at h ⊢
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination ((i : ℂ) + 1)⁻¹ * h
  exact sub_eq_zero.1 (hE q)

/-! ### Levels -/

/-- The polynomials of level `d`. -/
def levelSpace (d : ℕ) : Submodule ℂ Fock := restrictSupport ℂ {s | level s = d}

/-- A polynomial has level `d` if its monomials do. -/
theorem mem_levelSpace {d : ℕ} {p : Fock} :
    p ∈ levelSpace d ↔ ∀ s, coeff s p ≠ 0 → level s = d := by
  simp [levelSpace, mem_restrictSupport_iff, Set.subset_def, mem_support_iff]

/-- There are finitely many monomials of one level. -/
theorem finite_setOf_level_eq (d : ℕ) : {s : ℕ →₀ ℕ | level s = d}.Finite := by
  classical
  refine (Set.finite_Icc 0 (∑ i ∈ Finset.range d, Finsupp.single i d)).subset fun s hs =>
    ⟨zero_le, fun i => ?_⟩
  have hs' : level s = d := hs
  rw [Finsupp.finsetSum_apply]
  by_cases h : s i = 0
  · simp [h]
  have hle : (i + 1) * s i ≤ d := by
    rw [← hs', level, Finsupp.sum]
    exact Finset.single_le_sum (f := fun i => (i + 1) * s i) (fun j _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 h)
  have h1 : 1 ≤ s i := Nat.one_le_iff_ne_zero.2 h
  have hi : i ∈ Finset.range d := by
    rw [Finset.mem_range]
    calc i < i + 1 := i.lt_succ_self
      _ ≤ (i + 1) * s i := Nat.le_mul_of_pos_right _ h1
      _ ≤ d := hle
  rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne hj.symm)
    (fun hni => absurd hi hni), Finsupp.single_eq_same]
  exact (Nat.le_mul_of_pos_left _ i.succ_pos).trans hle

/-- The polynomials of one level form a finite-dimensional space. -/
instance finiteDimensional_levelSpace (d : ℕ) : FiniteDimensional ℂ (levelSpace d) :=
  have := (finite_setOf_level_eq d).to_subtype
  (basisRestrictSupport ℂ {s : ℕ →₀ ℕ | level s = d}).finiteDimensional_of_finite

/-- Different levels are orthogonal. -/
theorem form_eq_zero_of_level_ne {d d' : ℕ} (h : d ≠ d') {p q : Fock} (hp : p ∈ levelSpace d)
    (hq : q ∈ levelSpace d') : form p q = 0 := by
  rw [p.as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [form_monomial]
  by_contra hne
  have h1 : coeff s q ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  exact h ((mem_levelSpace.1 hp s (mem_support_iff.1 hs)).symm.trans (mem_levelSpace.1 hq s h1))

/-! ### The cyclic submodule of the vacuum -/

/-- The descendant `L_{-n₁-1} ⋯ L_{-n_k-1} 1` of the vacuum. -/
def vacuumDescendant (μ : ℂ) (l : List ℕ) : Fock :=
  l.foldr (fun n w => L μ (-((n : ℤ) + 1)) w) 1

/-- The span of the descendants of the vacuum. -/
def cyclicSpan (μ : ℂ) : Submodule ℂ Fock :=
  Submodule.span ℂ (Set.range (vacuumDescendant μ))

/-- The descendants of the vacuum in the Fock module are these polynomials. -/
theorem descendant_vacuum (μ : ℂ) (l : List ℕ) :
    VirasoroAlgebra.descendant (VirasoroAlgebra.OscillatorModule.vacuum μ) l =
      VirasoroAlgebra.OscillatorModule.of μ (vacuumDescendant μ l) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [VirasoroAlgebra.descendant_cons, ih, VirasoroAlgebra.OscillatorModule.lie_L_of]
    rfl

/-- A descendant has the level of the sum of its parts. -/
theorem vacuumDescendant_mem_levelSpace (μ : ℂ) (l : List ℕ) :
    vacuumDescendant μ l ∈ levelSpace (l.map (· + 1)).sum := by
  refine mem_levelSpace.2 fun s hs => ?_
  have h := VirasoroAlgebra.lie_L_zero_descendant_eq_smul
    (VirasoroAlgebra.OscillatorModule.isHighestWeightVector_vacuum μ).2.1 l
  rw [descendant_vacuum, VirasoroAlgebra.OscillatorModule.lie_L_of, ← map_smul] at h
  have h1 := congrArg (coeff s) ((VirasoroAlgebra.OscillatorModule.of μ).injective h)
  rw [L_zero, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, coeff_add,
    coeff_smul, coeff_smul, Derivation.coeFn_coe, coeff_D_zero, smul_eq_mul, smul_eq_mul] at h1
  have h2 : (level s : ℂ) = (((l.map (· + 1)).sum : ℕ) : ℂ) :=
    mul_right_cancel₀ hs (by linear_combination h1)
  exact_mod_cast h2

/-- The cyclic span is the submodule that the vacuum generates. -/
theorem of_mem_lieSpan_iff (μ : ℂ) (p : Fock) :
    VirasoroAlgebra.OscillatorModule.of μ p ∈ LieSubmodule.lieSpan ℂ VirasoroAlgebra
      {VirasoroAlgebra.OscillatorModule.vacuum μ} ↔ p ∈ cyclicSpan μ := by
  rw [← LieSubmodule.mem_toSubmodule,
    (VirasoroAlgebra.OscillatorModule.isHighestWeightVector_vacuum μ).lieSpan_toSubmodule
      (VirasoroAlgebra.OscillatorModule.hasCentralCharge μ)]
  have : VirasoroAlgebra.vacuumModule (VirasoroAlgebra.OscillatorModule.vacuum μ) =
      (cyclicSpan μ).map (VirasoroAlgebra.OscillatorModule.of μ).toLinearMap := by
    rw [VirasoroAlgebra.vacuumModule, cyclicSpan, Submodule.map_span, LinearEquiv.coe_coe,
      ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext (descendant_vacuum μ)))
  rw [this, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => (VirasoroAlgebra.OscillatorModule.of μ).injective h ▸ hy,
    fun h => ⟨p, h, rfl⟩⟩

/-- The cyclic span is stable under every `L n`. -/
theorem L_mem_cyclicSpan (μ : ℂ) (n : ℤ) {p : Fock} (hp : p ∈ cyclicSpan μ) :
    L μ n p ∈ cyclicSpan μ := by
  rw [← of_mem_lieSpan_iff] at hp ⊢
  rw [← VirasoroAlgebra.OscillatorModule.lie_L_of]
  exact LieSubmodule.lie_mem _ hp

/-- Conjugation of the coefficients commutes with the `L n` of a real momentum. -/
theorem map_conj_L (μ : ℝ) (n : ℤ) (p : Fock) :
    MvPolynomial.map (starRingEnd ℂ) (L (μ : ℂ) n p) =
      L (μ : ℂ) n (MvPolynomial.map (starRingEnd ℂ) p) := by
  let c := MvPolynomial.map (σ := ℕ) (starRingEnd ℂ)
  have hx : ∀ k : ℤ, c (x k) = x k := fun k => by
    unfold x; split_ifs <;> simp [c]
  have hc : ∀ (t : ℂ) (p : Fock), c (t • p) = (starRingEnd ℂ t) • c p := fun t p => by
    simp [c, smul_eq_C_mul]
  induction p using MvPolynomial.induction_on generalizing n with
  | C t =>
    have hC : (C t : Fock) = t • (1 : Fock) := by rw [smul_eq_C_mul, mul_one]
    change c (L _ n (C t)) = L _ n (c (C t))
    rw [hC, map_smul, hc, hc, map_one c, map_smul]
    congr 1
    have hq : c (q n) = q n := by
      simp only [q, hc, map_sum, map_mul, hx, map_intCast, map_div₀, map_one, map_ofNat]
    rw [L_apply_one, map_add, map_add, hq, hc, hx]
    simp only [map_mul, map_neg, Complex.conj_ofReal, map_intCast]
    split_ifs
    · simp only [hc, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat, map_one]
    · simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hL : ∀ f : Fock, L (μ : ℂ) n (f * X i) =
        X i * L (μ : ℂ) n f + a (μ : ℂ) (n - ((i : ℤ) + 1)) f := fun f => by
      have h := congrArg (fun T : Module.End ℂ Fock => T f)
        (lie_L_M_x (μ : ℂ) n ((i : ℤ) + 1) (by omega))
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        M_apply, x_natCast_add_one] at h
      rw [mul_comm f, ← h]
      ring
    have ha : ∀ (k : ℤ) (f : Fock), c (a (μ : ℂ) k f) = a (μ : ℂ) k (c f) := fun k f => by
      rcases eq_zero_or_natCast_add_one k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [a_zero_apply, a_zero_apply, hc, Complex.conj_ofReal]
      · rw [a_natCast_add_one, a_natCast_add_one]
        exact (pderiv_map).symm
      · rw [a_neg_natCast_add_one, a_neg_natCast_add_one, hc, map_mul]
        simp [c]
    change c (L _ n (p * X i)) = L _ n (c (p * X i))
    rw [map_mul c, show c (X i) = X i from map_X _ i, hL, hL, map_add, map_mul c,
      show c (X i) = X i from map_X _ i, ha, hp n]

/-- A polynomial paired with its conjugate gives zero only if it is zero. -/
theorem eq_zero_of_form_conj_eq_zero {p : Fock}
    (h : form p (MvPolynomial.map (starRingEnd ℂ) p) = 0) : p = 0 := by
  by_contra hp
  have hpos : 0 < (form p (MvPolynomial.map (starRingEnd ℂ) p)).re := by
    conv => enter [2, 1, 1]; rw [p.as_sum]
    simp only [map_sum, LinearMap.sum_apply, form_monomial, coeff_map, Complex.re_sum]
    refine Finset.sum_pos (fun s hs => ?_) (support_nonempty.2 hp)
    have hm : ∃ r : ℝ, 0 < r ∧ monomialSquare s = (r : ℂ) :=
      ⟨s.prod fun i k => (k.factorial : ℝ) / ((i : ℝ) + 1) ^ k,
        Finset.prod_pos fun i _ => by positivity, by simp [monomialSquare, Finsupp.prod]⟩
    obtain ⟨r, hr, hm⟩ := hm
    rw [hm, mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (Complex.normSq_pos.2 (mem_support_iff.1 hs)) hr
  rw [h] at hpos
  simp at hpos

variable (μ : ℝ)

/-- The cyclic span is stable under conjugation of the coefficients. -/
theorem map_conj_mem_cyclicSpan {p : Fock} (hp : p ∈ cyclicSpan (μ : ℂ)) :
    MvPolynomial.map (starRingEnd ℂ) p ∈ cyclicSpan (μ : ℂ) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, rfl⟩ := hp
    have : MvPolynomial.map (starRingEnd ℂ) (vacuumDescendant (μ : ℂ) l) =
        vacuumDescendant (μ : ℂ) l := by
      induction l with
      | nil => exact map_one _
      | cons n l ih =>
        change MvPolynomial.map _ (L _ _ (vacuumDescendant _ l)) = L _ _ (vacuumDescendant _ l)
        rw [map_conj_L, ih]
    rw [this]
    exact Submodule.subset_span ⟨l, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul t p _ hp =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hp

/-- The form is non-degenerate on the cyclic span of a real momentum. -/
theorem eq_zero_of_forall_form {u : Fock} (hu : u ∈ cyclicSpan (μ : ℂ))
    (h : ∀ v ∈ cyclicSpan (μ : ℂ), form u v = 0) : u = 0 :=
  eq_zero_of_form_conj_eq_zero (h _ (map_conj_mem_cyclicSpan μ hu))

/-- Every polynomial has a counterpart in the cyclic span with the same pairings there. -/
theorem exists_mem_cyclicSpan (p : Fock) :
    ∃ u ∈ cyclicSpan (μ : ℂ), ∀ v ∈ cyclicSpan (μ : ℂ), form u v = form p v := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    let U : Submodule ℂ Fock := cyclicSpan (μ : ℂ) ⊓ levelSpace (level s)
    have : FiniteDimensional ℂ U :=
      Submodule.finiteDimensional_of_le (inf_le_right : U ≤ levelSpace (level s))
    let T : U →ₗ[ℂ] Module.Dual ℂ U := (form.compl₂ U.subtype) ∘ₗ U.subtype
    have hT : Function.Injective T := by
      refine (injective_iff_map_eq_zero T).2 fun u hu => Subtype.ext ?_
      have hlev : MvPolynomial.map (starRingEnd ℂ) (u : Fock) ∈ levelSpace (level s) :=
        mem_levelSpace.2 fun t ht => mem_levelSpace.1 u.2.2 t fun h0 => ht (by
          rw [coeff_map, h0, map_zero])
      exact eq_zero_of_form_conj_eq_zero
        (LinearMap.congr_fun hu ⟨_, map_conj_mem_cyclicSpan μ u.2.1, hlev⟩)
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hT (form (monomial s a) ∘ₗ U.subtype)
    refine ⟨u, u.2.1, fun v hv => ?_⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, rfl⟩ := hv
      by_cases hd : (l.map (· + 1)).sum = level s
      · exact LinearMap.congr_fun hu ⟨_, Submodule.subset_span ⟨l, rfl⟩,
          hd ▸ vacuumDescendant_mem_levelSpace (μ : ℂ) l⟩
      · rw [form_eq_zero_of_level_ne (Ne.symm hd) u.2.2 (vacuumDescendant_mem_levelSpace _ l),
          form_eq_zero_of_level_ne (Ne.symm hd) ((monomial_mem_restrictSupport ℂ).2 (Or.inl rfl))
            (vacuumDescendant_mem_levelSpace _ l)]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul t x _ hx => rw [map_smul, map_smul, hx]
  | add p q hp hq =>
    obtain ⟨u, hu, hu'⟩ := hp
    obtain ⟨w, hw, hw'⟩ := hq
    exact ⟨u + w, add_mem hu hw, fun v hv => by
      simp only [map_add, LinearMap.add_apply, hu' v hv, hw' v hv]⟩

/-- The orthogonal projection of the Fock space to the cyclic span of a real momentum. -/
def cyclicProjection : Fock →ₗ[ℂ] Fock :=
  (basisMonomials ℕ ℂ).constr ℂ fun s => (exists_mem_cyclicSpan μ (monomial s 1)).choose

/-- The projection takes its values in the cyclic span. -/
theorem cyclicProjection_mem (p : Fock) : cyclicProjection μ p ∈ cyclicSpan (μ : ℂ) := by
  have h : LinearMap.range (cyclicProjection μ) ≤ cyclicSpan (μ : ℂ) := by
    rw [cyclicProjection, Module.Basis.constr_range, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact (exists_mem_cyclicSpan μ (monomial s 1)).choose_spec.1
  exact h ⟨p, rfl⟩

/-- The projection does not change the pairings with the cyclic span. -/
theorem form_cyclicProjection (p : Fock) {v : Fock} (hv : v ∈ cyclicSpan (μ : ℂ)) :
    form (cyclicProjection μ p) v = form p v := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    have h : (monomial s a : Fock) = a • basisMonomials ℕ ℂ s := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, cyclicProjection, Module.Basis.constr_basis, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply,
      (exists_mem_cyclicSpan μ (monomial s 1)).choose_spec.2 v hv, coe_basisMonomials]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- The projection fixes the cyclic span. -/
theorem cyclicProjection_of_mem {p : Fock} (hp : p ∈ cyclicSpan (μ : ℂ)) :
    cyclicProjection μ p = p :=
  sub_eq_zero.1 (eq_zero_of_forall_form μ (sub_mem (cyclicProjection_mem μ p) hp) fun v hv => by
    rw [map_sub, LinearMap.sub_apply, form_cyclicProjection μ p hv, sub_self])

/-- The projection commutes with every `L n`. -/
theorem cyclicProjection_L (n : ℤ) (p : Fock) :
    cyclicProjection μ (L (μ : ℂ) n p) = L (μ : ℂ) n (cyclicProjection μ p) :=
  sub_eq_zero.1 (eq_zero_of_forall_form μ
    (sub_mem (cyclicProjection_mem μ _) (L_mem_cyclicSpan _ n (cyclicProjection_mem μ p)))
    fun v hv => by
      rw [map_sub, LinearMap.sub_apply, form_cyclicProjection μ _ hv, form_L_left, form_L_left,
        form_cyclicProjection μ p (L_mem_cyclicSpan _ _ hv), sub_self])

end Virasoro.Oscillator

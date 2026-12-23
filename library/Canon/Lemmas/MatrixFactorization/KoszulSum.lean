import Canon.MatrixFactorization.CohomologyFunctor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Sums of copies of a Koszul factorization, for variables of any degrees

For polynomials `a` and `b` in variables of given degrees, homogeneous of degrees `k` and
`2 (n + 1) - k`, the factorization `K(a; b)` is `R --a--> R --b--> R`. Its sum over an index set
`J`, finite or not, is a graded factorization of `a b`: it has the generators `e₀ⱼ` of parity `0`
and degree `0` and `e₁ⱼ` of parity `1` and degree `n + 1 - k`, with `d e₀ⱼ = a e₁ⱼ` and
`d e₁ⱼ = b e₀ⱼ`.

## Main definitions and statements

* `MatrixFactorization.GradedFactorization.koszulSum`: the sum of copies of `K(a; b)`.
* `MatrixFactorization.GradedFactorization.koszulSumContraction`: for `a = 1` the map
  `e₁ⱼ ↦ e₀ⱼ`, `e₀ⱼ ↦ 0`, of degree `-(n + 1)`, which contracts the factorization.
* `MatrixFactorization.quotEquivOfEqZero`: the cohomology of the zero differential is the whole
  space.
-/

namespace MatrixFactorization

variable {ι : Type}

/-- A polynomial that is homogeneous of nonzero degree, for variables of any degrees, has zero
constant term. -/
theorem constantCoeff_eq_zero_of_hasDegree_ne {wt : ι → ℤ} {p : MvPolynomial ι ℚ} {k : ℤ}
    (hp : HasDegree p k wt) (hk : k ≠ 0) : MvPolynomial.constantCoeff p = 0 := by
  by_contra h
  apply hk
  have := hp (d := 0) (by simpa [MvPolynomial.constantCoeff_eq] using h)
  simpa using this.symm

/-- For the zero endomorphism of a rational vector space the cocycles modulo the coboundaries
are the whole space. -/
noncomputable def quotEquivOfEqZero {V : Type} [AddCommGroup V] [Module ℚ V] (D : V →ₗ[ℚ] V)
    (hD : D = 0) :
    (↥(LinearMap.ker D) ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) ≃ₗ[ℚ] V :=
  (Submodule.quotEquivOfEqBot _ (by
    subst hD
    rw [LinearMap.range_zero]
    simp [Submodule.submoduleOf])).trans
    (LinearEquiv.ofTop _ (by
      subst hD
      exact LinearMap.ker_zero))

/-- For an endomorphism of a rational vector space with a finite basis the cocycles modulo the
coboundaries are finite-dimensional. -/
theorem finiteDimensional_quot_of_finite {G : Type} [Finite G] (D : (G →₀ ℚ) →ₗ[ℚ] (G →₀ ℚ)) :
    FiniteDimensional ℚ
      (↥(LinearMap.ker D) ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) :=
  inferInstance

/-- For the zero endomorphism of a rational vector space with an infinite basis the cocycles
modulo the coboundaries are not finite-dimensional. -/
theorem not_finiteDimensional_quot_of_infinite {G : Type} [Infinite G]
    (D : (G →₀ ℚ) →ₗ[ℚ] (G →₀ ℚ)) (hD : D = 0) :
    ¬ FiniteDimensional ℚ
      (↥(LinearMap.ker D) ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) := by
  intro h
  have h' : Module.Finite ℚ (G →₀ ℚ) := Module.Finite.equiv (quotEquivOfEqZero D hD)
  have h'' : Finite G := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ))
  exact not_finite G

/-- For the zero endomorphism of a rational vector space with a finite basis the cocycles modulo
the coboundaries have the number of basis elements for dimension. -/
theorem finrank_quot_of_eq_zero {G : Type} [Fintype G] (D : (G →₀ ℚ) →ₗ[ℚ] (G →₀ ℚ))
    (hD : D = 0) :
    Module.finrank ℚ (↥(LinearMap.ker D) ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D))
      = Fintype.card G := by
  rw [LinearEquiv.finrank_eq (quotEquivOfEqZero D hD), Module.finrank_finsupp_self]

namespace GradedFactorization

variable (J : Type) (n : ℕ) (wt : ι → ℤ) (a b : MvPolynomial ι ℚ) (k : ℤ)

/-- The differential of the sum of copies of `K(a; b)`: `e₀ⱼ ↦ a e₁ⱼ` and `e₁ⱼ ↦ b e₀ⱼ`. -/
noncomputable def koszulSumD : ((J × Fin 2) →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
    ((J × Fin 2) →₀ MvPolynomial ι ℚ) :=
  Finsupp.linearCombination (MvPolynomial ι ℚ)
    fun g : J × Fin 2 => Finsupp.single (g.1, g.2.rev) (![a, b] g.2)

/-- The differential of the sum of copies of `K(a; b)` on a multiple of a generator. -/
theorem koszulSumD_single (g : J × Fin 2) (c : MvPolynomial ι ℚ) :
    koszulSumD J a b (Finsupp.single g c) = Finsupp.single (g.1, g.2.rev) (c * ![a, b] g.2) := by
  simp [koszulSumD]

/-- The coefficients of the differential of the sum of copies of `K(a; b)`: the coefficient of
`e₀ⱼ` comes from that of `e₁ⱼ` and the coefficient of `e₁ⱼ` from that of `e₀ⱼ`. -/
theorem koszulSumD_apply (v : (J × Fin 2) →₀ MvPolynomial ι ℚ) (j : J) (i : Fin 2) :
    koszulSumD J a b v (j, i) = v (j, i.rev) * ![a, b] i.rev := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, Finsupp.add_apply, hv, hv', Finsupp.add_apply, add_mul]
  | single g c =>
    obtain ⟨j', i'⟩ := g
    rw [koszulSumD_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : (j', i'.rev) = (j, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · rw [if_neg h, if_neg, zero_mul]
      rintro h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact h (by simp)

/-- The differential of the sum of copies of `K(a; b)` squares to multiplication by `a b`. -/
theorem koszulSumD_koszulSumD (v : (J × Fin 2) →₀ MvPolynomial ι ℚ) :
    koszulSumD J a b (koszulSumD J a b v) = (a * b) • v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, map_add, hv, hv', smul_add]
  | single g c =>
    obtain ⟨j, i⟩ := g
    rw [koszulSumD_single, koszulSumD_single, Finsupp.smul_single, smul_eq_mul, Fin.rev_rev]
    congr 1
    fin_cases i
    · simp [Fin.rev]
      ring
    · simp [Fin.rev]
      ring

/-- The sum, over the index set `J`, of copies of the factorization `K(a; b)`, that is of
`R --a--> R --b--> R`, for `a` homogeneous of degree `k` and `b` of degree `2 (n + 1) - k` in
variables of the degrees `wt`: a graded factorization of `a b`. The generator `(j, 0)` has
parity `0` and degree `0`, the generator `(j, 1)` has parity `1` and degree `n + 1 - k`. -/
noncomputable def koszulSum (ha : HasDegree a k wt) (hb : HasDegree b (2 * (n + 1) - k) wt) :
    GradedFactorization ι n (a * b) wt where
  carrier := (J × Fin 2) →₀ MvPolynomial ι ℚ
  Gen := J × Fin 2
  basis := Finsupp.basisSingleOne
  parity := fun g => ![0, 1] g.2
  deg := fun g => ![0, n + 1 - k] g.2
  d := koszulSumD J a b
  d_graded := by
    classical
    rintro ⟨j, i⟩ ⟨j', i'⟩
    have key : (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)).repr
        (koszulSumD J a b ((Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) (j, i))) (j', i')
          = if (j, i.rev) = (j', i') then ![a, b] i else 0 := by
      rw [Finsupp.coe_basisSingleOne, koszulSumD_single, one_mul]
      simp [Finsupp.single_apply]
    rw [key]
    by_cases h : (j, i.rev) = (j', i')
    · rw [if_pos h]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      fin_cases i
      · refine ⟨fun hne => absurd (by simp [Fin.rev]) hne, ?_⟩
        simpa [Fin.rev] using ha
      · refine ⟨fun hne => absurd (by simp [Fin.rev]; decide) hne, ?_⟩
        have e : (n : ℤ) + 1 - k + (n + 1) - 0 = 2 * (n + 1) - k := by ring
        simpa [Fin.rev, e] using hb
    · rw [if_neg h]
      exact ⟨fun _ => rfl, HasDegree.zero _⟩
  d_sq m := koszulSumD_koszulSumD J a b m

variable {J a b}

/-- The differential that the sum of copies of `K(a; b)` induces modulo the variables, on a
multiple of a generator: the constant terms of `a` and `b` appear. -/
theorem reduce_koszulSumD_single (g : J × Fin 2) (r : ℚ) :
    reduce (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) Finsupp.basisSingleOne
        (koszulSumD J a b) (Finsupp.single g r)
      = Finsupp.single (g.1, g.2.rev) (r * MvPolynomial.constantCoeff (![a, b] g.2)) := by
  rw [reduce, Finsupp.linearCombination_single, Finsupp.coe_basisSingleOne, koszulSumD_single,
    one_mul, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, Finsupp.mapRange_single,
    Finsupp.smul_single, smul_eq_mul]

/-- When `a` and `b` have no constant term, the differential that the sum of copies of `K(a; b)`
induces modulo the variables is zero. -/
theorem reduce_koszulSumD_eq_zero (ha₀ : MvPolynomial.constantCoeff a = 0)
    (hb₀ : MvPolynomial.constantCoeff b = 0) :
    reduce (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) Finsupp.basisSingleOne
        (koszulSumD J a b) = 0 := by
  refine Finsupp.lhom_ext fun g r => ?_
  rw [reduce_koszulSumD_single, LinearMap.zero_apply]
  obtain ⟨j, i⟩ := g
  fin_cases i
  · simp [ha₀]
  · simp [hb₀]

variable (J)

/-- The contraction of the sum of copies of `K(1; b)`: the linear map `e₁ⱼ ↦ e₀ⱼ`, `e₀ⱼ ↦ 0`. -/
noncomputable def koszulSumContraction : ((J × Fin 2) →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
    ((J × Fin 2) →₀ MvPolynomial ι ℚ) :=
  Finsupp.linearCombination (MvPolynomial ι ℚ)
    fun g : J × Fin 2 => Finsupp.single (g.1, g.2.rev) (![(0 : MvPolynomial ι ℚ), 1] g.2)

/-- The contraction on a multiple of a generator. -/
theorem koszulSumContraction_single (g : J × Fin 2) (c : MvPolynomial ι ℚ) :
    koszulSumContraction J (ι := ι) (Finsupp.single g c)
      = Finsupp.single (g.1, g.2.rev) (c * ![(0 : MvPolynomial ι ℚ), 1] g.2) := by
  simp [koszulSumContraction]

/-- The contraction of the sum of copies of `K(1; b)`, whose generators `e₁ⱼ` have degree
`n + 1`, reverses parity and has degree `-(n + 1)`. -/
theorem isGradedMap_koszulSumContraction :
    IsGradedMap (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) (fun g : J × Fin 2 => ![0, 1] g.2)
      (fun g : J × Fin 2 => ![0, (n : ℤ) + 1 - 0] g.2) Finsupp.basisSingleOne
      (fun g : J × Fin 2 => ![0, 1] g.2) (fun g : J × Fin 2 => ![0, (n : ℤ) + 1 - 0] g.2)
      (koszulSumContraction J (ι := ι)) 1 (-(n + 1)) wt := by
  classical
  rintro ⟨j, i⟩ ⟨j', i'⟩
  have key : (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)).repr
      (koszulSumContraction J (ι := ι) ((Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) (j, i)))
        (j', i') = if (j, i.rev) = (j', i') then ![(0 : MvPolynomial ι ℚ), 1] i else 0 := by
    rw [Finsupp.coe_basisSingleOne, koszulSumContraction_single, one_mul]
    simp [Finsupp.single_apply]
  rw [key]
  by_cases h : (j, i.rev) = (j', i')
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    fin_cases i
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · refine ⟨fun hne => absurd (by simp [Fin.rev]; decide) hne, ?_⟩
      have e : (n : ℤ) + 1 - 0 + -(n + 1) - 0 = 0 := by ring
      simpa [Fin.rev, e] using (HasDegree.one (ι := ι) (wt := wt))
  · rw [if_neg h]
    exact ⟨fun _ => rfl, HasDegree.zero _⟩

/-- The contraction of the sum of copies of `K(1; b)` is a homotopy from the identity to zero:
`h d + d h` is the identity. -/
theorem koszulSumContraction_comp_add (b : MvPolynomial ι ℚ) :
    koszulSumContraction J (ι := ι) ∘ₗ koszulSumD J 1 b
      + koszulSumD J 1 b ∘ₗ koszulSumContraction J (ι := ι) = LinearMap.id := by
  refine Finsupp.lhom_ext fun g c => ?_
  obtain ⟨j, i⟩ := g
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, koszulSumD_single,
    koszulSumContraction_single, koszulSumContraction_single, koszulSumD_single, Fin.rev_rev,
    LinearMap.id_apply]
  fin_cases i
  · simp [Fin.rev]
  · simp [Fin.rev]

/-- On the sum of copies of `K(a; b)` the map `e₁ⱼ ↦ e₀ⱼ`, `e₀ⱼ ↦ 0` satisfies
`h d + d h = a`: it contracts multiplication by `a`. -/
theorem koszulSumContraction_comp_koszulSumD_add (a b : MvPolynomial ι ℚ) :
    koszulSumContraction J (ι := ι) ∘ₗ koszulSumD J a b
      + koszulSumD J a b ∘ₗ koszulSumContraction J (ι := ι) = a • LinearMap.id := by
  refine Finsupp.lhom_ext fun g c => ?_
  obtain ⟨j, i⟩ := g
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, koszulSumD_single,
    koszulSumContraction_single, koszulSumContraction_single, koszulSumD_single, Fin.rev_rev,
    LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul]
  fin_cases i
  · simp [Fin.rev, mul_comm]
  · simp [Fin.rev, mul_comm]

/-- For a linear map `h` with `h d + d h = 1` on the sum of copies of `K(1; b)`, the coefficient
`c₀` of `e₀ⱼ` in `h e₁ⱼ` and the coefficient `c₁` of `e₁ⱼ` in `h e₀ⱼ` satisfy `c₀ + c₁ b = 1`. -/
theorem coeff_add_coeff_mul_eq_one (b : MvPolynomial ι ℚ)
    (h : ((J × Fin 2) →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] ((J × Fin 2) →₀ MvPolynomial ι ℚ))
    (e : h ∘ₗ koszulSumD J 1 b + koszulSumD J 1 b ∘ₗ h = LinearMap.id) (j : J) :
    h (Finsupp.single (j, 1) 1) (j, 0) + h (Finsupp.single (j, 0) 1) (j, 1) * b = 1 := by
  have e' := congrArg (fun φ => φ (Finsupp.single (j, 0) 1) (j, 0)) e
  simpa [koszulSumD_single, koszulSumD_apply, Fin.rev] using e'

/-- Over `ℚ[x]` with the variable of degree `1`, the polynomial `x` has degree `1`. -/
theorem hasDegree_X_of_degree_one :
    HasDegree (MvPolynomial.X () : MvPolynomial Unit ℚ) 1 (fun _ => 1) := by
  have h := MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Unit => (1 : ℤ)) ()
  exact h

/-- Over `ℚ[x]` with the variable of degree `1`, the polynomial `x³` has degree `3`, written as
`2 (1 + 1) - 1`. -/
theorem hasDegree_X_pow_three_of_degree_one :
    HasDegree (MvPolynomial.X () ^ 3 : MvPolynomial Unit ℚ) (2 * ((1 : ℕ) + 1) - 1)
      (fun _ => 1) := by
  have h := (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Unit => (1 : ℤ)) ()).pow 3
  have e : (2 * (((1 : ℕ) : ℤ) + 1) - 1) = 3 • (1 : ℤ) := by norm_num
  rw [HasDegree, e]
  exact h

/-- With one variable of degree `1`, the degree of a monomial is its exponent. -/
theorem weight_one_unit (d : Unit →₀ ℕ) : Finsupp.weight (fun _ : Unit => (1 : ℤ)) d = d () := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_smul ℕ (1 : ℤ))]
  simp

/-- Over `ℚ[x]` with the variable of degree `1`, a polynomial that is homogeneous of negative
degree is zero. -/
theorem eq_zero_of_hasDegree_neg_of_degree_one {p : MvPolynomial Unit ℚ} {m : ℤ}
    (hp : HasDegree p m (fun _ => 1)) (hm : m < 0) : p = 0 := by
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hne
  have h := hp hd
  rw [weight_one_unit] at h
  omega

/-- Over `ℚ[x]` with the variable of degree `1`, a polynomial that is homogeneous of degree
`m + 1` is `x q` for a polynomial `q` that is homogeneous of degree `m`. -/
theorem exists_eq_X_mul_of_hasDegree_of_degree_one {p : MvPolynomial Unit ℚ} {m : ℕ}
    (hp : HasDegree p ((m : ℤ) + 1) (fun _ => 1)) :
    ∃ q : MvPolynomial Unit ℚ, HasDegree q m (fun _ => 1) ∧ p = MvPolynomial.X () * q := by
  refine ⟨MvPolynomial.monomial (Finsupp.single () m) (p.coeff (Finsupp.single () (m + 1))),
    ?_, ?_⟩
  · refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    rw [weight_one_unit, Finsupp.single_eq_same]
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add, add_comm 1 m]
    ext d
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra hne
      have h' := hp hne
      rw [weight_one_unit] at h'
      have h'' : d () = m + 1 := by exact_mod_cast h'
      exact h (Finsupp.ext fun u => Finsupp.single_eq_same.trans h''.symm)

/-- The sum over `J` of copies of the graded factorization `K(x; x³)` of `x⁴ = x · x³` over
`ℚ[x]`, for `n = 1` and the variable `x` of degree `1`. -/
noncomputable def koszulQuartic (J : Type) :
    GradedFactorization Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1) :=
  koszulSum J 1 (fun _ => 1) (MvPolynomial.X ()) (MvPolynomial.X () ^ 3) 1
    hasDegree_X_of_degree_one hasDegree_X_pow_three_of_degree_one

end GradedFactorization

end MatrixFactorization

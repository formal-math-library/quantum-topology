import Canon.MatrixFactorization.Restrict
import Canon.Lemmas.MatrixFactorization.BaseChange
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Substitution for one variable and division by `x - c`

Let `f : κ → ι` be an injection whose image misses exactly one variable `x_{i₀}`, and let `c` be
a polynomial in the variables `κ`.  The substitution `x_{i₀} ↦ c` is a retraction of the
polynomial ring in the variables `ι` onto the polynomial ring in the variables `κ`, and every
polynomial `p` is uniquely `(x_{i₀} - c) q + p(c)`.  The same holds coordinate by coordinate in a
free module.  These are the ingredients of the exclusion of a variable from a Koszul
factorization (Khovanov–Rozansky, Proposition 9).

## Main definitions

* `MatrixFactorization.substOutside f c`: the substitution `x_{f j} ↦ x_j`, `x_{i₀} ↦ c`.
* `MatrixFactorization.divOutside`: the quotient `q` of the division by `x_{i₀} - c`.
* `MatrixFactorization.liftCoordinates`, `divOutsideModule`: the element of a free module with
  given coordinates in the variables `κ`, and the quotient of the division in a free module.

## Main results

* `MatrixFactorization.divOutside_spec`, `smul_divOutsideModule_add`: division with remainder.
* `MatrixFactorization.HasDegree.divOutside`: the quotient of a homogeneous polynomial is
  homogeneous.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type}

/-- A monomial in the variables outside the image of `f`, in the split form of the polynomial
ring, is the monomial in the same variables. -/
theorem splitVariables_symm_monomial_one (f : κ → ι) (hf : Function.Injective f)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (splitVariables f hf).symm (MvPolynomial.monomial m 1)
      = MvPolynomial.monomial (m.mapDomain Subtype.val) 1 := by
  classical
  rw [AlgEquiv.symm_apply_eq]
  refine MvPolynomial.ext _ _ fun m' => MvPolynomial.ext _ _ fun a => ?_
  rw [coeff_splitVariables, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have key : m.mapDomain Subtype.val = m'.mapDomain Subtype.val + a.mapDomain f ↔
      m = m' ∧ a = 0 := by
    constructor
    · intro e
      have ha : a = 0 := by
        ext j
        have h1 := DFunLike.congr_fun e (f j)
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply hf] at h1
        have h2 : (m.mapDomain Subtype.val) (f j) = 0 := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply]
          refine Finset.sum_eq_zero fun t _ => ?_
          show (Finsupp.single (t : ι) (m t)) (f j) = 0
          rw [Finsupp.single_apply, if_neg fun h => t.2 ⟨j, h.symm⟩]
        rw [h2] at h1
        rw [Finsupp.zero_apply]
        omega
      refine ⟨?_, ha⟩
      rw [ha, Finsupp.mapDomain_zero, add_zero] at e
      exact Finsupp.mapDomain_injective Subtype.val_injective e
    · rintro ⟨rfl, rfl⟩
      rw [Finsupp.mapDomain_zero, add_zero]
  by_cases h : m = m'
  · subst h
    rw [if_pos rfl, MvPolynomial.coeff_one]
    by_cases h0 : 0 = a
    · rw [if_pos h0, if_pos (key.2 ⟨rfl, h0.symm⟩)]
    · rw [if_neg h0, if_neg fun e => h0 (key.1 e).2.symm]
  · rw [if_neg h, if_neg fun e => h (key.1 e).1, MvPolynomial.coeff_zero]

/-- A monomial in the variables outside the image of `f` is homogeneous, of twice its total
degree. -/
theorem hasDegree_splitVariables_symm_monomial (f : κ → ι) (hf : Function.Injective f)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    HasDegree ((splitVariables f hf).symm (MvPolynomial.monomial m 1))
      (2 * ((Finsupp.degree m : ℕ) : ℤ)) := by
  rw [splitVariables_symm_monomial_one, hasDegree_iff]
  intro d hd
  classical
  rw [MvPolynomial.coeff_monomial] at hd
  have hd' : m.mapDomain Subtype.val = d := by
    by_contra h
    rw [if_neg h] at hd
    exact hd rfl
  rw [← hd', Finsupp.degree_mapDomain]

section Substitution

variable (f : κ → ι) (c : MvPolynomial κ ℚ)

/-- The substitution that expresses the variables `ι` through the variables `κ`: the variable
`x_{f j}` goes to `x_j`, and every variable outside the image of `f` goes to the polynomial
`c`. -/
noncomputable def substOutside : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ :=
  open Classical in
  MvPolynomial.aeval fun i => if h : i ∈ Set.range f then MvPolynomial.X h.choose else c

variable {f}

/-- The substitution takes the variable `x_{f j}` to `x_j`. -/
theorem substOutside_X_apply (hf : Function.Injective f) (j : κ) :
    substOutside f c (MvPolynomial.X (f j)) = MvPolynomial.X j := by
  classical
  have h : f j ∈ Set.range f := ⟨j, rfl⟩
  rw [substOutside, MvPolynomial.aeval_X, dif_pos h, hf h.choose_spec]

/-- The substitution takes a variable outside the image of `f` to `c`. -/
theorem substOutside_X_of_notMem {i : ι} (hi : i ∉ Set.range f) :
    substOutside f c (MvPolynomial.X i) = c := by
  classical
  rw [substOutside, MvPolynomial.aeval_X, dif_neg hi]

/-- The substitution does not change a polynomial in the variables `κ`. -/
theorem substOutside_rename (hf : Function.Injective f) (p : MvPolynomial κ ℚ) :
    substOutside f c (MvPolynomial.rename f p) = p := by
  have h : (substOutside f c).comp (MvPolynomial.rename f) = AlgHom.id ℚ _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, substOutside_X_apply c hf, AlgHom.id_apply]
  exact AlgHom.congr_fun h p

/-- The substitution of a homogeneous polynomial of degree `2` takes every variable to a
homogeneous polynomial of degree `2`. -/
theorem hasDegree_substOutside_X (hf : Function.Injective f) {c : MvPolynomial κ ℚ}
    (hc : HasDegree c 2) (i : ι) : HasDegree (substOutside f c (MvPolynomial.X i)) 2 := by
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    rw [substOutside_X_apply c hf]
    exact HasDegree.X j
  · rw [substOutside_X_of_notMem c hi]
    exact hc

/-- The polynomial `x_{i₀} - c`, for a variable `x_{i₀}` outside the image of `f` and a
polynomial `c` in the variables `κ`, is not zero. -/
theorem X_sub_rename_ne_zero (hf : Function.Injective f) {i₀ : ι} (hi₀ : i₀ ∉ Set.range f) :
    (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (substOutside f (c + 1)) h
  rw [map_sub, substOutside_X_of_notMem _ hi₀, substOutside_rename _ hf, map_zero,
    add_sub_cancel_left] at h1
  exact one_ne_zero h1

/-- The substitution kills `x_{i₀} - c`. -/
theorem substOutside_X_sub_rename (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : i₀ ∉ Set.range f) :
    substOutside f c (MvPolynomial.X i₀ - MvPolynomial.rename f c) = 0 := by
  rw [map_sub, substOutside_X_of_notMem _ hi₀, substOutside_rename _ hf, sub_self]

/-- Division by `x_{i₀} - c`, when `x_{i₀}` is the only variable outside the image of `f`: every
polynomial is a multiple of `x_{i₀} - c` plus the result of the substitution `x_{i₀} ↦ c`. -/
theorem exists_eq_mul_add_rename_substOutside (hf : Function.Injective f) {i₀ : ι}
    (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀) (p : MvPolynomial ι ℚ) :
    ∃ q : MvPolynomial ι ℚ,
      p = (MvPolynomial.X i₀ - MvPolynomial.rename f c) * q
        + MvPolynomial.rename f (substOutside f c p) := by
  set b : MvPolynomial ι ℚ := MvPolynomial.X i₀ - MvPolynomial.rename f c with hb
  have h : (Ideal.Quotient.mkₐ ℚ (Ideal.span {b})).comp
        ((MvPolynomial.rename f).comp (substOutside f c))
      = Ideal.Quotient.mkₐ ℚ (Ideal.span {b}) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      rw [AlgHom.comp_apply, AlgHom.comp_apply, substOutside_X_apply c hf,
        MvPolynomial.rename_X]
    · obtain rfl := (hi₀ i).1 hi
      rw [AlgHom.comp_apply, AlgHom.comp_apply, substOutside_X_of_notMem c hi]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have h1 := AlgHom.congr_fun h p
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, eq_comm,
    Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  obtain ⟨q, hq⟩ := h1
  exact ⟨q, by rw [← hq]; ring⟩

end Substitution

section Division

variable {f : κ → ι} (c : MvPolynomial κ ℚ) (hf : Function.Injective f) {i₀ : ι}
  (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)

/-- The quotient of the division of a polynomial by `x_{i₀} - c`, when `x_{i₀}` is the only
variable outside the image of `f`. -/
noncomputable def divOutside (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  (exists_eq_mul_add_rename_substOutside c hf hi₀ p).choose

/-- A polynomial is `x_{i₀} - c` times the quotient of the division plus the result of the
substitution `x_{i₀} ↦ c`. -/
theorem divOutside_spec (p : MvPolynomial ι ℚ) :
    p = (MvPolynomial.X i₀ - MvPolynomial.rename f c) * divOutside c hf hi₀ p
      + MvPolynomial.rename f (substOutside f c p) :=
  (exists_eq_mul_add_rename_substOutside c hf hi₀ p).choose_spec

/-- The quotient of the division by `x_{i₀} - c` is unique. -/
theorem eq_divOutside {p q : MvPolynomial ι ℚ}
    (h : p = (MvPolynomial.X i₀ - MvPolynomial.rename f c) * q
      + MvPolynomial.rename f (substOutside f c p)) : q = divOutside c hf hi₀ p := by
  have h1 := divOutside_spec c hf hi₀ p
  have h2 : (MvPolynomial.X i₀ - MvPolynomial.rename f c) * q
      = (MvPolynomial.X i₀ - MvPolynomial.rename f c) * divOutside c hf hi₀ p :=
    add_right_cancel (h.symm.trans h1)
  exact mul_left_cancel₀ (X_sub_rename_ne_zero c hf ((hi₀ i₀).2 rfl)) h2

/-- The quotient of the division of zero is zero. -/
theorem divOutside_zero : divOutside c hf hi₀ 0 = 0 :=
  (eq_divOutside c hf hi₀ (by simp)).symm

/-- The quotient of the division of a sum is the sum of the quotients. -/
theorem divOutside_add (p p' : MvPolynomial ι ℚ) :
    divOutside c hf hi₀ (p + p') = divOutside c hf hi₀ p + divOutside c hf hi₀ p' := by
  refine (eq_divOutside c hf hi₀ ?_).symm
  conv_lhs => rw [divOutside_spec c hf hi₀ p, divOutside_spec c hf hi₀ p']
  rw [map_add, map_add]
  ring

/-- The quotient of the division is linear over the polynomials in the variables `κ`. -/
theorem divOutside_rename_mul (s : MvPolynomial κ ℚ) (p : MvPolynomial ι ℚ) :
    divOutside c hf hi₀ (MvPolynomial.rename f s * p)
      = MvPolynomial.rename f s * divOutside c hf hi₀ p := by
  refine (eq_divOutside c hf hi₀ ?_).symm
  conv_lhs => rw [divOutside_spec c hf hi₀ p]
  rw [map_mul, substOutside_rename c hf, map_mul]
  ring

/-- The quotient of the division of a multiple of `x_{i₀} - c` is the other factor. -/
theorem divOutside_mul (p : MvPolynomial ι ℚ) :
    divOutside c hf hi₀ ((MvPolynomial.X i₀ - MvPolynomial.rename f c) * p) = p := by
  refine (eq_divOutside c hf hi₀ ?_).symm
  rw [map_mul, substOutside_X_sub_rename c hf ((hi₀ i₀).2 rfl), zero_mul, map_zero, add_zero]

/-- The quotient of the division of a homogeneous polynomial of degree `k` by `x_{i₀} - c`, with
`c` homogeneous of degree `2`, is homogeneous of degree `k - 2`. -/
theorem HasDegree.divOutside {c : MvPolynomial κ ℚ} (hc : HasDegree c 2) {p : MvPolynomial ι ℚ}
    {k : ℤ} (hp : HasDegree p k) : HasDegree (divOutside c hf hi₀ p) (k - 2) := by
  have hb : HasDegree (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ) 2 :=
    (HasDegree.X i₀).sub (hc.rename f)
  have hr : HasDegree (p - MvPolynomial.rename f (substOutside f c p)) k :=
    hp.sub ((hp.map_algHom _ (hasDegree_substOutside_X hf hc)).rename f)
  refine HasDegree.of_mul_eq hb (X_sub_rename_ne_zero c hf ((hi₀ i₀).2 rfl)) hr ?_
  rw [eq_sub_iff_add_eq, mul_comm]
  exact (divOutside_spec c hf hi₀ p).symm

end Division

section Module

variable (f : κ → ι) (c : MvPolynomial κ ℚ) (hf : Function.Injective f) {i₀ : ι}
  (hi₀ : ∀ i, i ∉ Set.range f ↔ i = i₀)
  {N : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G : Type}
  (bN : Module.Basis G (MvPolynomial ι ℚ) N)

/-- The element of a free module over the polynomial ring in the variables `ι` whose coordinates
are given polynomials in the variables `κ`, renamed along `f`.  This map is semilinear along the
renaming. -/
noncomputable def liftCoordinates :
    (G →₀ MvPolynomial κ ℚ) →ₛₗ[(MvPolynomial.rename f :
      MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom] N where
  toFun y := bN.repr.symm (y.mapRange (MvPolynomial.rename f) (map_zero _))
  map_add' y y' := by
    rw [Finsupp.mapRange_add (map_add _), map_add]
  map_smul' s y := by
    rw [← map_smul]
    congr 1
    refine Finsupp.ext fun g => ?_
    simp

/-- The coordinates of the element with given coordinates. -/
theorem repr_liftCoordinates (y : G →₀ MvPolynomial κ ℚ) (g : G) :
    bN.repr (liftCoordinates f bN y) g = MvPolynomial.rename f (y g) := by
  show bN.repr (bN.repr.symm (y.mapRange (MvPolynomial.rename f) (map_zero _))) g = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]

/-- The element with given coordinates in the variables `κ` is linear in the coordinates, a
polynomial in the variables `κ` acting on the module through the renaming. -/
theorem liftCoordinates_smul (s : MvPolynomial κ ℚ) (y : G →₀ MvPolynomial κ ℚ) :
    liftCoordinates f bN (s • y) = MvPolynomial.rename f s • liftCoordinates f bN y :=
  (liftCoordinates f bN).map_smulₛₗ s y

/-- The element whose coordinates are those of a basis element is that basis element. -/
theorem liftCoordinates_single (g : G) :
    liftCoordinates f bN (Finsupp.single g 1) = bN g := by
  apply bN.repr.injective
  refine Finsupp.ext fun g' => ?_
  classical
  rw [repr_liftCoordinates, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The quotient of the division of an element of a free module by `x_{i₀} - c`, coordinate by
coordinate. -/
noncomputable def divOutsideModule : N →+ N where
  toFun x := bN.repr.symm
    ((bN.repr x).mapRange (divOutside c hf hi₀) (divOutside_zero c hf hi₀))
  map_zero' := by
    rw [map_zero, Finsupp.mapRange_zero, map_zero]
  map_add' x y := by
    rw [map_add, Finsupp.mapRange_add (divOutside_add c hf hi₀), map_add]

/-- The coordinates of the quotient of the division. -/
theorem repr_divOutsideModule (x : N) (g : G) :
    bN.repr (divOutsideModule f c hf hi₀ bN x) g = divOutside c hf hi₀ (bN.repr x g) := by
  show bN.repr (bN.repr.symm ((bN.repr x).mapRange (divOutside c hf hi₀)
    (divOutside_zero c hf hi₀))) g = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]

/-- The quotient of the division is linear over the polynomials in the variables `κ`. -/
theorem divOutsideModule_rename_smul (s : MvPolynomial κ ℚ) (x : N) :
    divOutsideModule f c hf hi₀ bN (MvPolynomial.rename f s • x)
      = MvPolynomial.rename f s • divOutsideModule f c hf hi₀ bN x := by
  apply bN.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [repr_divOutsideModule, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    repr_divOutsideModule, smul_eq_mul, smul_eq_mul, divOutside_rename_mul]

include hf in
/-- The coordinates after the substitution `x_{i₀} ↦ c` of the element with given coordinates
are the given coordinates. -/
theorem baseChangeCoordinates_liftCoordinates (y : G →₀ MvPolynomial κ ℚ) :
    baseChangeCoordinates (substOutside f c) bN (liftCoordinates f bN y) = y := by
  refine Finsupp.ext fun g => ?_
  rw [baseChangeCoordinates_apply, repr_liftCoordinates, substOutside_rename c hf]

include hf in
/-- The coordinates after the substitution `x_{i₀} ↦ c` are linear over the polynomials in the
variables `κ`. -/
theorem baseChangeCoordinates_rename_smul (s : MvPolynomial κ ℚ) (x : N) :
    baseChangeCoordinates (substOutside f c) bN (MvPolynomial.rename f s • x)
      = s • baseChangeCoordinates (substOutside f c) bN x := by
  rw [baseChangeCoordinates_smul, substOutside_rename c hf]

/-- Division with remainder in a free module: an element is `x_{i₀} - c` times the quotient of
the division plus the element whose coordinates are its coordinates after the substitution
`x_{i₀} ↦ c`. -/
theorem smul_divOutsideModule_add (x : N) :
    (MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ)
        • divOutsideModule f c hf hi₀ bN x
      + liftCoordinates f bN (baseChangeCoordinates (substOutside f c) bN x) = x := by
  apply bN.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    repr_divOutsideModule, repr_liftCoordinates, baseChangeCoordinates_apply]
  exact (divOutside_spec c hf hi₀ (bN.repr x g)).symm

include hf in
/-- The substitution `x_{i₀} ↦ c` kills the multiples of `x_{i₀} - c`. -/
theorem baseChangeCoordinates_X_sub_smul (h₀ : i₀ ∉ Set.range f) (x : N) :
    baseChangeCoordinates (substOutside f c) bN
      ((MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ) • x) = 0 := by
  rw [baseChangeCoordinates_smul, substOutside_X_sub_rename c hf h₀, zero_smul]

/-- The quotient of the division of a multiple of `x_{i₀} - c` is the other factor. -/
theorem divOutsideModule_smul (x : N) :
    divOutsideModule f c hf hi₀ bN
      ((MvPolynomial.X i₀ - MvPolynomial.rename f c : MvPolynomial ι ℚ) • x) = x := by
  apply bN.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [repr_divOutsideModule, map_smul, Finsupp.smul_apply, smul_eq_mul, divOutside_mul]

end Module

end MatrixFactorization

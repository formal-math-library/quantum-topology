/-
Homogeneous components in the module of a graded factorization.
-/
import Canon.Lemmas.MatrixFactorization.Closed

/-!
# Homogeneous components

The module of a graded factorization is the direct sum of its parts of given parity and degree.
This file defines the component of an element in one part and shows that graded maps commute
with the passage to components.  It follows that the component of a cocycle is a cocycle.

## Main definitions

* `MatrixFactorization.GradedFactorization.component`: the component of parity `ε` and degree
  `j` of an element of the module of a graded factorization.
-/

namespace MatrixFactorization

variable {ι : Type}

/-- The homogeneous component of degree `k` of a polynomial, every variable of degree `2`. -/
noncomputable def degreeComponent (k : ℤ) : MvPolynomial ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ :=
  MvPolynomial.weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) k

/-- The component of degree `k` is homogeneous of degree `k`. -/
theorem hasDegree_degreeComponent (k : ℤ) (p : MvPolynomial ι ℚ) :
    HasDegree (degreeComponent k p) k :=
  MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k p

/-- A homogeneous polynomial of degree `k` is its own component of degree `k`. -/
theorem degreeComponent_of_hasDegree {k : ℤ} {p : MvPolynomial ι ℚ} (hp : HasDegree p k) :
    degreeComponent k p = p :=
  MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same hp

/-- The components of a product with a homogeneous polynomial of degree `k`: the components of
the other factor, times the homogeneous one, with the degree raised by `k`. -/
theorem degreeComponent_mul {k : ℤ} {q : MvPolynomial ι ℚ} (hq : HasDegree q k) (m : ℤ)
    (p : MvPolynomial ι ℚ) : degreeComponent (m + k) (p * q) = degreeComponent m p * q := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [degreeComponent, degreeComponent, MvPolynomial.coeff_weightedHomogeneousComponent,
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have key : ∀ x ∈ Finset.antidiagonal d,
      MvPolynomial.coeff x.1 (MvPolynomial.weightedHomogeneousComponent
          (fun _ : ι => (2 : ℤ)) m p) * MvPolynomial.coeff x.2 q
        = if Finsupp.weight (fun _ : ι => (2 : ℤ)) d = m + k
          then MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q else 0 := by
    intro x hx
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases h0 : MvPolynomial.coeff x.2 q = 0
    · simp [h0]
    · have h2 : Finsupp.weight (fun _ : ι => (2 : ℤ)) x.2 = k := hq h0
      have hd : Finsupp.weight (fun _ : ι => (2 : ℤ)) d
          = Finsupp.weight (fun _ : ι => (2 : ℤ)) x.1 + k := by
        rw [← Finset.mem_antidiagonal.1 hx, map_add, h2]
      have e : (Finsupp.weight (fun _ : ι => (2 : ℤ)) d = m + k)
          ↔ (Finsupp.weight (fun _ : ι => (2 : ℤ)) x.1 = m) := by
        rw [hd]
        exact add_left_inj k
      by_cases h1 : Finsupp.weight (fun _ : ι => (2 : ℤ)) x.1 = m
      · rw [if_pos (e.2 h1), if_pos h1]
      · rw [if_neg (fun h => h1 (e.1 h)), if_neg h1, zero_mul]
  rw [Finset.sum_congr rfl key]
  split_ifs
  · rfl
  · rw [Finset.sum_const_zero]

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The coordinates of the component of parity `ε` and degree `j` of an element with
coordinates `v`. -/
noncomputable def componentCoordinates (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ)
    (v : M.Gen →₀ MvPolynomial ι ℚ) : M.Gen →₀ MvPolynomial ι ℚ :=
  Finsupp.onFinset v.support
    (fun g => if M.parity g = ε then degreeComponent (j - M.deg g) (v g) else 0)
    (fun g hg => by
      rw [Finsupp.mem_support_iff]
      intro h0
      apply hg
      rw [h0, map_zero, ite_self])

/-- The component of parity `ε` and degree `j` of an element of the module of a graded
factorization: in coordinates, the basis elements of parity `ε` keep the homogeneous component
of their coefficient that makes the product of degree `j`, and the other basis elements are
dropped. -/
noncomputable def component (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ)
    (x : M.carrier) : M.carrier :=
  M.basis.repr.symm (M.componentCoordinates ε j (M.basis.repr x))

/-- The coordinates of a component. -/
theorem repr_component (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) (x : M.carrier)
    (g : M.Gen) :
    M.basis.repr (M.component ε j x) g
      = if M.parity g = ε then degreeComponent (j - M.deg g) (M.basis.repr x g) else 0 := by
  rw [component, LinearEquiv.apply_symm_apply]
  rfl

/-- The component of parity `ε` and degree `j` is homogeneous of parity `ε` and degree `j`. -/
theorem isHomogeneous_component (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ)
    (x : M.carrier) : M.IsHomogeneous ε j (M.component ε j x) := by
  intro g
  rw [repr_component]
  refine ⟨fun hne => if_neg hne, ?_⟩
  split_ifs
  · exact hasDegree_degreeComponent _ _
  · exact HasDegree.zero _

/-- A homogeneous element of parity `ε` and degree `j` is its own component of that parity and
degree. -/
theorem component_of_isHomogeneous {M : GradedFactorization ι n w} {ε : ZMod 2} {j : ℤ}
    {x : M.carrier} (hx : M.IsHomogeneous ε j x) : M.component ε j x = x := by
  apply M.basis.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [repr_component]
  split_ifs with h
  · exact degreeComponent_of_hasDegree (hx g).2
  · exact ((hx g).1 h).symm

/-- The component of a sum is the sum of the components. -/
theorem component_add (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) (x y : M.carrier) :
    M.component ε j (x + y) = M.component ε j x + M.component ε j y := by
  apply M.basis.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [map_add, Finsupp.add_apply, repr_component, repr_component, repr_component, map_add,
    Finsupp.add_apply]
  split_ifs
  · rw [map_add]
  · rw [add_zero]

/-- The component of zero is zero. -/
theorem component_zero (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) :
    M.component ε j 0 = 0 :=
  component_of_isHomogeneous (IsHomogeneous.zero M ε j)

/-- The components of a multiple of a homogeneous element `y` of parity `ε'` and degree `j'` by
a polynomial: they vanish in the other parity, and in the parity `ε'` the component of degree
`j` is the multiple of `y` by the component of degree `j - j'` of the polynomial. -/
theorem component_smul {M : GradedFactorization ι n w} {ε' : ZMod 2} {j' : ℤ} {y : M.carrier}
    (hy : M.IsHomogeneous ε' j' y) (ε : ZMod 2) (j : ℤ) (p : MvPolynomial ι ℚ) :
    M.component ε j (p • y) = if ε' = ε then degreeComponent (j - j') p • y else 0 := by
  apply M.basis.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [repr_component, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hg : M.parity g = ε'
  · by_cases hε : ε' = ε
    · rw [if_pos (hg.trans hε), if_pos hε, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have e : j - M.deg g = (j - j') + (j' - M.deg g) := by ring
      rw [e]
      exact degreeComponent_mul (hy g).2 _ _
    · rw [if_neg (fun h => hε (hg.symm.trans h)), if_neg hε, map_zero, Finsupp.zero_apply]
  · rw [(hy g).1 hg, mul_zero, map_zero, ite_self]
    split_ifs
    · rw [map_smul, Finsupp.smul_apply, (hy g).1 hg, smul_zero]
    · rw [map_zero, Finsupp.zero_apply]

/-- A basis element is homogeneous of its parity and degree. -/
theorem isHomogeneous_basis (M : GradedFactorization ι n w) (g : M.Gen) :
    M.IsHomogeneous (M.parity g) (M.deg g) (M.basis g) := by
  classical
  intro h
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨fun hne => if_neg fun e => hne (by rw [e]), ?_⟩
  split_ifs with e
  · subst e
    simpa using HasDegree.one (ι := ι)
  · exact HasDegree.zero _

/-- A graded map of parity shift `ε'` and degree `k` takes the component of parity `ε` and
degree `j` of an element to the component of parity `ε + ε'` and degree `j + k` of its image. -/
theorem component_map {w' : MvPolynomial ι ℚ} {M : GradedFactorization ι n w}
    {N : GradedFactorization ι n w'} {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier}
    {ε' : ZMod 2} {k : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f ε' k) (ε : ZMod 2) (j : ℤ)
    (x : M.carrier) : N.component (ε + ε') (j + k) (f x) = f (M.component ε j x) := by
  have key : ∀ v : M.Gen →₀ MvPolynomial ι ℚ,
      N.component (ε + ε') (j + k) (f (M.basis.repr.symm v))
        = f (M.component ε j (M.basis.repr.symm v)) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp [component_zero]
    | add v v' hv hv' => simp only [map_add, component_add, hv, hv']
    | single g p =>
      have e : M.basis.repr.symm (Finsupp.single g p) = p • M.basis g := by
        rw [LinearEquiv.symm_apply_eq, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      rw [e, component_smul (M.isHomogeneous_basis g), f.map_smul,
        component_smul ((M.isHomogeneous_basis g).map hf)]
      have e' : j + k - (M.deg g + k) = j - M.deg g := by ring
      rw [e']
      by_cases hg : M.parity g = ε
      · rw [if_pos hg, if_pos (by rw [hg]), f.map_smul]
      · rw [if_neg hg, if_neg (fun h => hg (add_right_cancel h)), map_zero]
  simpa using key (M.basis.repr x)

/-- The component of a cocycle is a cocycle. -/
theorem d_component_eq_zero (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ)
    {x : M.carrier} (hx : M.d x = 0) : M.d (M.component ε j x) = 0 := by
  rw [← component_map M.d_graded, hx, component_zero]

end GradedFactorization

end MatrixFactorization

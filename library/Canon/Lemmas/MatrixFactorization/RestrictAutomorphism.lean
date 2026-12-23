/-
Restriction of a graded factorization after an automorphism of the polynomial ring.
-/
import Canon.Lemmas.MatrixFactorization.Substitution

/-!
# Restriction after an automorphism that fixes the remaining variables

Let `f : κ → ι` be an injection and `ψ` an automorphism of the polynomial algebra in the
variables `ι` that takes every variable to a homogeneous polynomial of degree `2` and fixes the
variables `x_{f j}`.  For a graded factorization `M` whose potential is a polynomial in the
variables `x_{f j}`, the base change of `M` along `ψ` has the same potential, and its restriction
to the variables `κ` is isomorphic to the restriction of `M`: the passage to the coordinates
after the change of variables is semilinear along `ψ`, hence linear over the polynomials in the
variables `κ`, and it is bijective because `ψ` is.  The isomorphism is natural in `M`.

## Main results

* `MatrixFactorization.hasDegree_symm_X`: the inverse of an isomorphism of polynomial algebras
  that takes the variables to homogeneous polynomials of degree `2` does the same.
* `MatrixFactorization.algHom_rename_eq_of_forall_X`: an endomorphism that fixes the variables
  `x_{f j}` fixes the polynomials in these variables.
* `MatrixFactorization.GradedFactorization.restrictBaseChangeIso`: the isomorphism of the
  restriction of `M` with the restriction of its base change.
* `MatrixFactorization.restrictBaseChangeNatIso`: the same as a natural isomorphism of functors.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type}

/-! ### Homogeneous components -/

/-- A homomorphism of polynomial algebras that takes every variable to a homogeneous polynomial
of degree `2` commutes with the passage to the homogeneous component of a given degree. -/
theorem weightedHomogeneousComponent_map_algHom (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) (k : ℤ) (p : MvPolynomial ι ℚ) :
    MvPolynomial.weightedHomogeneousComponent (fun _ : κ => (2 : ℤ)) k (ψ p)
      = ψ (MvPolynomial.weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) k p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have h1 : HasDegree (MvPolynomial.monomial d c : MvPolynomial ι ℚ)
        (Finsupp.weight (fun _ : ι => (2 : ℤ)) d) :=
      MvPolynomial.isWeightedHomogeneous_monomial _ d c rfl
    have h2 := h1.map_algHom ψ hψ
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem h2,
      MvPolynomial.weightedHomogeneousComponent_of_mem h1]
    split_ifs
    · rfl
    · rw [map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- The inverse of an isomorphism of polynomial algebras that takes every variable to a
homogeneous polynomial of degree `2` takes every variable to a homogeneous polynomial of degree
`2`. -/
theorem hasDegree_symm_X (ψ : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) (j : κ) :
    HasDegree (ψ.symm (MvPolynomial.X j)) 2 := by
  have h1 := weightedHomogeneousComponent_map_algHom ψ.toAlgHom hψ 2 (ψ.symm (MvPolynomial.X j))
  have h2 : ψ.toAlgHom (ψ.symm (MvPolynomial.X j)) = MvPolynomial.X j := ψ.apply_symm_apply _
  rw [h2, MvPolynomial.weightedHomogeneousComponent_eq_self (HasDegree.X j)] at h1
  have h3 : ψ.symm (MvPolynomial.X j) = MvPolynomial.weightedHomogeneousComponent
      (fun _ : ι => (2 : ℤ)) 2 (ψ.symm (MvPolynomial.X j)) := by
    apply ψ.injective
    rw [ψ.apply_symm_apply]
    exact h1
  rw [h3]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous 2 _

/-! ### The coordinates after the change of variables, on the restricted modules -/

section Coordinates

variable {f : κ → ι} {N N' : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
  [AddCommGroup N'] [Module (MvPolynomial ι ℚ) N'] {G : Type}

/-- An endomorphism of the polynomial algebra that fixes the variables `x_{f j}` fixes every
polynomial in these variables. -/
theorem algHom_rename_eq_of_forall_X {ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ}
    (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j)) (p : MvPolynomial κ ℚ) :
    ψ (MvPolynomial.rename f p) = MvPolynomial.rename f p := by
  have h : ψ.comp (MvPolynomial.rename f) = MvPolynomial.rename f :=
    MvPolynomial.algHom_ext fun j => by simp [hfix]
  exact AlgHom.congr_fun h p

/-- A map of the restricted modules that takes a multiple `q • b g` of a basis element to
`φ q • c g`, for an endomorphism `φ` of the polynomial algebra which takes every variable to a
homogeneous polynomial of degree `2`, preserves parity and has degree `0` with respect to the
restricted bases. -/
theorem isGradedMap_restrict_of_apply_smul (hf : Function.Injective f)
    (b : Module.Basis G (MvPolynomial ι ℚ) N) (c : Module.Basis G (MvPolynomial ι ℚ) N')
    (par : G → ZMod 2) (dg : G → ℤ) (φ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ)
    (hφ : ∀ i, HasDegree (φ (MvPolynomial.X i)) 2)
    (T : RestrictVariables f N →ₗ[MvPolynomial κ ℚ] RestrictVariables f N')
    (hT : ∀ (q : MvPolynomial ι ℚ) (g : G), T (q • b g : N) = (φ q • c g : N')) :
    IsGradedMap (restrictBasis hf b) (fun x => par x.1)
      (fun x => dg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)) (restrictBasis hf c)
      (fun x => par x.1) (fun x => dg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)) T 0 0 := by
  classical
  rintro ⟨g, m⟩ ⟨g', m'⟩
  have e : (restrictBasis hf c).repr (T (restrictBasis hf b (g, m))) (g', m')
      = MvPolynomial.coeff m' (splitVariables f hf
          (if g = g' then φ ((splitVariables f hf).symm (MvPolynomial.monomial m 1)) else 0)) := by
    rw [restrictBasis_apply, hT, restrictBasis_repr, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [e]
  by_cases hg : g = g'
  · subst hg
    rw [if_pos rfl]
    refine ⟨fun hne => absurd (add_zero _).symm hne, ?_⟩
    have h1 := ((hasDegree_splitVariables_symm_monomial f hf m).map_algHom φ
      hφ).coeff_splitVariables f hf m'
    exact h1.congr (by ring)
  · rw [if_neg hg, map_zero, MvPolynomial.coeff_zero]
    exact ⟨fun _ => rfl, HasDegree.zero _⟩

/-- The coordinates after an endomorphism that fixes the variables `x_{f j}` commute with the
multiplication by the polynomials in these variables. -/
theorem baseChangeCoordinates_rename_smul_of_forall_X
    {ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ}
    (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j))
    (b : Module.Basis G (MvPolynomial ι ℚ) N) (p : MvPolynomial κ ℚ) (x : N) :
    baseChangeCoordinates ψ b (MvPolynomial.rename f p • x)
      = MvPolynomial.rename f p • baseChangeCoordinates ψ b x := by
  rw [baseChangeCoordinates_smul, algHom_rename_eq_of_forall_X hfix]

variable (ψ : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ)

/-- The inverse of an automorphism that fixes the variables `x_{f j}` fixes them. -/
theorem algEquiv_symm_X_of_forall_X
    (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j)) (j : κ) :
    ψ.symm (MvPolynomial.X (f j)) = MvPolynomial.X (f j) := by
  rw [AlgEquiv.symm_apply_eq, hfix]

/-- The element with given coordinates after an automorphism that fixes the variables `x_{f j}`
depends linearly, over the polynomials in these variables, on the coordinates. -/
theorem repr_symm_baseChangeCoordinates_rename_smul
    (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j))
    (b : Module.Basis G (MvPolynomial ι ℚ) N) (p : MvPolynomial κ ℚ)
    (y : G →₀ MvPolynomial ι ℚ) :
    b.repr.symm (baseChangeCoordinates ψ.symm.toAlgHom
        (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)) (MvPolynomial.rename f p • y))
      = MvPolynomial.rename f p • b.repr.symm (baseChangeCoordinates ψ.symm.toAlgHom
        (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)) y) := by
  rw [baseChangeCoordinates_rename_smul_of_forall_X (ψ := ψ.symm.toAlgHom)
    (algEquiv_symm_X_of_forall_X ψ hfix), map_smul]

/-- The coordinates after an automorphism `ψ` of the polynomial algebra that fixes the variables
`x_{f j}`, as a map of the modules restricted to the variables `κ`: it is linear over the
polynomials in these variables. -/
noncomputable def restrictCoordinates
    (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j))
    (b : Module.Basis G (MvPolynomial ι ℚ) N) :
    RestrictVariables f N →ₗ[MvPolynomial κ ℚ] RestrictVariables f (G →₀ MvPolynomial ι ℚ) where
  toFun x := baseChangeCoordinates ψ.toAlgHom b x
  map_add' x y := map_add (baseChangeCoordinates ψ.toAlgHom b) x y
  map_smul' p x := baseChangeCoordinates_rename_smul_of_forall_X (ψ := ψ.toAlgHom) hfix b p x

/-- The element with given coordinates after the automorphism `ψ`, as a map of the modules
restricted to the variables `κ`. -/
noncomputable def restrictCoordinatesSymm
    (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j))
    (b : Module.Basis G (MvPolynomial ι ℚ) N) :
    RestrictVariables f (G →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial κ ℚ] RestrictVariables f N where
  toFun y := b.repr.symm (baseChangeCoordinates ψ.symm.toAlgHom
    (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)) y)
  map_add' x y := (congrArg b.repr.symm (map_add (baseChangeCoordinates ψ.symm.toAlgHom
    (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G))) x y)).trans
      (map_add b.repr.symm _ _)
  map_smul' p y := repr_symm_baseChangeCoordinates_rename_smul ψ hfix b p y

variable {ψ} (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j))
  (b : Module.Basis G (MvPolynomial ι ℚ) N)

/-- The coordinates of the element with given coordinates. -/
theorem restrictCoordinates_symm_apply (y : G →₀ MvPolynomial ι ℚ) :
    restrictCoordinates ψ hfix b (restrictCoordinatesSymm ψ hfix b y) = y := by
  refine Finsupp.ext fun g => ?_
  show ψ (b.repr (b.repr.symm (baseChangeCoordinates ψ.symm.toAlgHom
    (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)) y)) g) = y g
  rw [LinearEquiv.apply_symm_apply, baseChangeCoordinates_apply, Finsupp.basisSingleOne_repr]
  exact ψ.apply_symm_apply _

/-- The element with the coordinates of a given element. -/
theorem restrictCoordinatesSymm_apply (x : N) :
    restrictCoordinatesSymm ψ hfix b (restrictCoordinates ψ hfix b x) = x := by
  have h : baseChangeCoordinates ψ.symm.toAlgHom
      (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G))
      (baseChangeCoordinates ψ.toAlgHom b x) = b.repr x := by
    refine Finsupp.ext fun g => ?_
    rw [baseChangeCoordinates_apply, Finsupp.basisSingleOne_repr]
    exact ψ.symm_apply_apply _
  show b.repr.symm (baseChangeCoordinates ψ.symm.toAlgHom
    (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G))
    (baseChangeCoordinates ψ.toAlgHom b x)) = x
  rw [h, LinearEquiv.symm_apply_apply]

/-- The coordinates of a multiple of a basis element. -/
theorem restrictCoordinates_smul_basis (q : MvPolynomial ι ℚ) (g : G) :
    restrictCoordinates ψ hfix b (q • b g)
      = ψ.toAlgHom q • (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)) g := by
  show baseChangeCoordinates ψ.toAlgHom b (q • b g) = _
  rw [baseChangeCoordinates_smul, baseChangeCoordinates_basis, Finsupp.coe_basisSingleOne]

/-- The element whose coordinates are a multiple of a basis vector. -/
theorem restrictCoordinatesSymm_smul_basis (q : MvPolynomial ι ℚ) (g : G) :
    restrictCoordinatesSymm ψ hfix b
        (q • (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)) g)
      = ψ.symm.toAlgHom q • b g := by
  show b.repr.symm (baseChangeCoordinates ψ.symm.toAlgHom
    (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G))
    (q • (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := G)) g)) = _
  rw [baseChangeCoordinates_smul, baseChangeCoordinates_basis, map_smul,
    Module.Basis.repr_symm_single_one]

end Coordinates

/-! ### The isomorphism -/

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial κ ℚ} (f : κ → ι) (hf : Function.Injective f)
  (ψ : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)
  (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j))

/-- **Restriction after an automorphism.**  Let `ψ` be an automorphism of the polynomial algebra
in the variables `ι` that takes every variable to a homogeneous polynomial of degree `2` and
fixes the variables `x_{f j}`, and `M` a graded factorization whose potential is a polynomial in
these variables.  The restriction of `M` to the variables `κ` is isomorphic to the restriction
of the base change of `M` along `ψ`, by the passage to the coordinates after the change of
variables. -/
noncomputable def restrictBaseChangeIso (M : GradedFactorization ι n (MvPolynomial.rename f w)) :
    M.restrict f hf ≅ ((M.baseChange ψ.toAlgHom hψ).ofEq
      (algHom_rename_eq_of_forall_X (ψ := ψ.toAlgHom) hfix w)).restrict f hf where
  hom := ⟨restrictCoordinates (f := f) (N := M.carrier) ψ hfix M.basis,
    isGradedMap_restrict_of_apply_smul hf M.basis
      (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := M.Gen)) M.parity M.deg
      ψ.toAlgHom hψ (restrictCoordinates (f := f) (N := M.carrier) ψ hfix M.basis)
      (restrictCoordinates_smul_basis hfix M.basis),
    LinearMap.ext fun x => (baseChangeLinearMap_coordinates (ψ := ψ.toAlgHom) (b := M.basis)
      (c := M.basis) M.d x).symm⟩
  inv := ⟨restrictCoordinatesSymm (f := f) (N := M.carrier) ψ hfix M.basis,
    isGradedMap_restrict_of_apply_smul hf
      (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ) (ι := M.Gen)) M.basis M.parity M.deg
      ψ.symm.toAlgHom (hasDegree_symm_X ψ hψ)
      (restrictCoordinatesSymm (f := f) (N := M.carrier) ψ hfix M.basis)
      (restrictCoordinatesSymm_smul_basis hfix M.basis),
    LinearMap.ext fun y => by
      have h1 := baseChangeLinearMap_coordinates (ψ := ψ.toAlgHom) (b := M.basis) (c := M.basis)
        M.d (restrictCoordinatesSymm (f := f) ψ hfix M.basis y)
      have h2 : baseChangeCoordinates ψ.toAlgHom M.basis
          (restrictCoordinatesSymm (f := f) ψ hfix M.basis y) = y :=
        restrictCoordinates_symm_apply hfix M.basis y
      rw [h2] at h1
      show restrictCoordinatesSymm (f := f) ψ hfix M.basis
          (baseChangeLinearMap ψ.toAlgHom M.basis M.basis M.d y)
        = M.d (restrictCoordinatesSymm (f := f) ψ hfix M.basis y)
      rw [h1]
      exact restrictCoordinatesSymm_apply hfix M.basis _⟩
  hom_inv_id := Subtype.ext (by
    refine LinearMap.ext fun x => ?_
    exact restrictCoordinatesSymm_apply hfix M.basis x)
  inv_hom_id := Subtype.ext (by
    refine LinearMap.ext fun y => ?_
    exact restrictCoordinates_symm_apply hfix M.basis y)

end GradedFactorization

/-- **Restriction after an automorphism, as a natural isomorphism.**  For an automorphism `ψ` of
the polynomial algebra in the variables `ι` that takes every variable to a homogeneous
polynomial of degree `2` and fixes the variables `x_{f j}`, base change along `ψ` followed by
the restriction to the variables `κ` is naturally isomorphic to the restriction. -/
noncomputable def restrictBaseChangeNatIso (f : κ → ι) (hf : Function.Injective f)
    (ψ : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)
    (hfix : ∀ j, ψ (MvPolynomial.X (f j)) = MvPolynomial.X (f j)) (n : ℕ)
    (w : MvPolynomial κ ℚ) :
    baseChangeFunctor ψ.toAlgHom hψ n (MvPolynomial.rename f w) ⋙
        ofEqFunctor (algHom_rename_eq_of_forall_X (ψ := ψ.toAlgHom) hfix w) ⋙
        restrictFunctor f hf n w
      ≅ restrictFunctor f hf n w :=
  (NatIso.ofComponents (fun M => GradedFactorization.restrictBaseChangeIso f hf ψ hψ hfix M)
    fun {M N} φ => Subtype.ext (by
      refine LinearMap.ext fun x => ?_
      exact (GradedFactorization.baseChangeMap_coordinates ψ.toAlgHom hψ φ x).symm)).symm

end MatrixFactorization

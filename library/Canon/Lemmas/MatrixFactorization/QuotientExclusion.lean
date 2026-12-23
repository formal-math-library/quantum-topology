import Canon.Lemmas.MatrixFactorization.Exclusion
import Canon.Lemmas.MatrixFactorization.MatrixBaseChange

/-!
# Exclusion of a variable through a row with a free quotient

Khovanov and Rozansky, *Matrix factorizations and link homology*, Proposition 9 excludes a
variable `x` from `M ⊗ {a, b}` when `b = x - c`.  The same deformation retract exists whenever
the quotient of the polynomial ring by `b` is free of finite rank over the polynomial ring in the
remaining variables, for instance when `b` is monic in `x`: the result is `M / b M`, the base
change of `M` along the representation of the polynomial ring on that free quotient.

Here the freeness is recorded by a `MatRep.Division`: a graded matrix representation `ρ` of the
polynomial ring in the variables `ι` over the polynomial ring in the variables `κ`, with the
coordinates of the class of `1`, a section `lift` of the coordinates, and division with
remainder by `b`.  With `q` the quotient of the division, `σ` the section, `ε` the sign operator
and `d` the differential of `M`,

* the retraction is `m ⊗ e₀ ↦ m mod b`, `m ⊗ e₁ ↦ 0`;
* the section is `y ↦ σ y ⊗ e₀ - ε q d σ y ⊗ e₁`;
* the homotopy is `m ⊗ e₀ ↦ ε q m ⊗ e₁`, `m ⊗ e₁ ↦ 0`.

## Main definitions and results

* `MatrixFactorization.MatRep.Division`: division with remainder by `b`, the remainders being
  the vectors of a matrix representation.
* `MatrixFactorization.MatRep.Division.exclusionLinearMap`, `exclusionSectionLinearMap`,
  `exclusionHomotopyLinearMap`: the retraction, the section and the homotopy as linear maps over
  the polynomial ring in the remaining variables, with `exclusionFun_d`, `d_exclusionSection`,
  `exclusionFun_exclusionSection`, `exclusionHomotopy_d_add` and the three statements
  `isGradedMap_…` that they are graded maps.  The homomorphisms of graded factorizations built
  from them, for a row with a grading shift, are in `QuotientExclusionRow.lean`.
-/

open CategoryTheory Matrix

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ : Type}

namespace MatRep

variable {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}

/-- Division with remainder by the polynomial `b` in the variables `ι`, the remainders being
the vectors of the graded matrix representation `ρ` over the polynomial ring in the variables
`κ`, which acts on the variables `ι` through `f : κ → ι`: the representation is linear over the
polynomials in the variables `κ` and kills `b`; `one` is the vector of the class of `1`, so that
`ρ(p) one` is the vector of the class of `p`; `lift` gives a polynomial with a given vector; and
every polynomial differs from the lift of its vector by a multiple of `b ≠ 0`.  In other words
the quotient of the polynomial ring by `b` is the free module with the basis indexed by `ρ.C`,
and `ρ` is its regular representation. -/
structure Division (f : κ → ι) (ρ : MatRep ι κ w₁ w) (b : MvPolynomial ι ℚ) where
  /-- the vector of the class of `1` -/
  one : ρ.C → MvPolynomial κ ℚ
  /-- a polynomial with a given vector -/
  lift : (ρ.C → MvPolynomial κ ℚ) →ₛₗ[(MvPolynomial.rename f :
    MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom] MvPolynomial ι ℚ
  map_rename : ∀ s : MvPolynomial κ ℚ, ρ.toAlgHom (MvPolynomial.rename f s)
    = s • (1 : Matrix ρ.C ρ.C (MvPolynomial κ ℚ))
  map_self : ρ.toAlgHom b = 0
  map_lift : ∀ u : ρ.C → MvPolynomial κ ℚ, ρ.toAlgHom (lift u) *ᵥ one = u
  dvd_sub : ∀ p : MvPolynomial ι ℚ, b ∣ p - lift (ρ.toAlgHom p *ᵥ one)
  ne_zero : b ≠ 0
  one_graded : ∀ c, HasDegree (one c) (-ρ.deg c)
  lift_graded : ∀ c, HasDegree (lift (Pi.single c 1)) (ρ.deg c)

namespace Division

variable {f : κ → ι} {ρ : MatRep ι κ w₁ w} {b : MvPolynomial ι ℚ} (D : ρ.Division f b)

/-- The quotient of the division of a polynomial by `b`. -/
noncomputable def quot (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  (D.dvd_sub p).choose

/-- Division with remainder: a polynomial is `b` times the quotient plus the lift of its
vector. -/
theorem quot_spec (p : MvPolynomial ι ℚ) :
    b * D.quot p + D.lift (ρ.toAlgHom p *ᵥ D.one) = p := by
  rw [quot, ← (D.dvd_sub p).choose_spec, sub_add_cancel]

/-- The quotient of the division is unique. -/
theorem eq_quot {p q : MvPolynomial ι ℚ} (h : b * q + D.lift (ρ.toAlgHom p *ᵥ D.one) = p) :
    q = D.quot p :=
  mul_left_cancel₀ D.ne_zero (add_right_cancel (h.trans (D.quot_spec p).symm))

/-- The quotient of the division of zero is zero. -/
theorem quot_zero : D.quot 0 = 0 :=
  (D.eq_quot (by rw [map_zero, Matrix.zero_mulVec, map_zero, mul_zero, add_zero])).symm

/-- The quotient of the division of a sum is the sum of the quotients. -/
theorem quot_add (p p' : MvPolynomial ι ℚ) : D.quot (p + p') = D.quot p + D.quot p' := by
  refine (D.eq_quot ?_).symm
  conv_rhs => rw [← D.quot_spec p, ← D.quot_spec p']
  rw [map_add, Matrix.add_mulVec, map_add]
  ring

/-- The quotient of the division is linear over the polynomials in the variables `κ`. -/
theorem quot_rename_mul (s : MvPolynomial κ ℚ) (p : MvPolynomial ι ℚ) :
    D.quot (MvPolynomial.rename f s * p) = MvPolynomial.rename f s * D.quot p := by
  refine (D.eq_quot ?_).symm
  conv_rhs => rw [← D.quot_spec p]
  rw [map_mul, D.map_rename, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    D.lift.map_smulₛₗ]
  show _ + MvPolynomial.rename f s * _ = _
  ring

/-- The quotient of the division of a multiple of `b` is the other factor. -/
theorem quot_mul (p : MvPolynomial ι ℚ) : D.quot (b * p) = p := by
  refine (D.eq_quot ?_).symm
  rw [map_mul, D.map_self, zero_mul, Matrix.zero_mulVec, map_zero, add_zero]

/-- The vector of the class of a homogeneous polynomial is homogeneous. -/
theorem hasDegree_mulVec_one {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) (c : ρ.C) :
    HasDegree ((ρ.toAlgHom p *ᵥ D.one) c) (k - ρ.deg c) := by
  refine HasDegree.sum _ _ _ fun c' _ => ?_
  exact ((ρ.isGradedMatrix hp c c').mul (D.one_graded c')).congr (by ring)

/-- The lift of a homogeneous vector is homogeneous. -/
theorem hasDegree_lift {u : ρ.C → MvPolynomial κ ℚ} {k : ℤ}
    (hu : ∀ c, HasDegree (u c) (k - ρ.deg c)) : HasDegree (D.lift u) k := by
  have e : u = ∑ c, u c • (Pi.single c 1 : ρ.C → MvPolynomial κ ℚ) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  refine HasDegree.sum _ _ _ fun c _ => ?_
  rw [D.lift.map_smulₛₗ]
  exact (((hu c).rename f).mul (D.lift_graded c)).congr (by ring)

/-- The quotient of the division of a homogeneous polynomial of degree `k` by `b`, homogeneous
of degree `l`, is homogeneous of degree `k - l`. -/
theorem hasDegree_quot {l : ℤ} (hb : HasDegree b l) {p : MvPolynomial ι ℚ} {k : ℤ}
    (hp : HasDegree p k) : HasDegree (D.quot p) (k - l) := by
  have hr : HasDegree (p - D.lift (ρ.toAlgHom p *ᵥ D.one)) k :=
    hp.sub (D.hasDegree_lift fun c => D.hasDegree_mulVec_one hp c)
  refine HasDegree.of_mul_eq hb D.ne_zero hr ?_
  rw [eq_sub_iff_add_eq, mul_comm]
  exact D.quot_spec p

section Module

variable {N : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G : Type}
  (bN : Module.Basis G (MvPolynomial ι ℚ) N)

/-- The element of a free module over the polynomial ring in the variables `ι` whose coordinates
are the lifts of given vectors.  This map is semilinear along the renaming. -/
noncomputable def liftModule :
    (G →₀ (ρ.C → MvPolynomial κ ℚ)) →ₛₗ[(MvPolynomial.rename f :
      MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom] N where
  toFun y := bN.repr.symm (y.mapRange D.lift (map_zero _))
  map_add' y y' := by
    rw [Finsupp.mapRange_add (map_add _), map_add]
  map_smul' s y := by
    rw [← map_smul]
    congr 1
    refine Finsupp.ext fun g => ?_
    rw [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      D.lift.map_smulₛₗ]

/-- The coordinates of the element with given vectors. -/
theorem repr_liftModule (y : G →₀ (ρ.C → MvPolynomial κ ℚ)) (g : G) :
    bN.repr (D.liftModule bN y) g = D.lift (y g) := by
  show bN.repr (bN.repr.symm (y.mapRange D.lift (map_zero _))) g = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]

/-- The element with given vectors is linear in the vectors, a polynomial in the variables `κ`
acting on the module through the renaming. -/
theorem liftModule_smul (s : MvPolynomial κ ℚ) (y : G →₀ (ρ.C → MvPolynomial κ ℚ)) :
    D.liftModule bN (s • y) = MvPolynomial.rename f s • D.liftModule bN y :=
  (D.liftModule bN).map_smulₛₗ s y

/-- The quotient of the division of an element of a free module by `b`, coordinate by
coordinate. -/
noncomputable def quotModule : N →+ N where
  toFun x := bN.repr.symm ((bN.repr x).mapRange D.quot D.quot_zero)
  map_zero' := by
    rw [map_zero, Finsupp.mapRange_zero, map_zero]
  map_add' x y := by
    rw [map_add, Finsupp.mapRange_add D.quot_add, map_add]

/-- The coordinates of the quotient of the division. -/
theorem repr_quotModule (x : N) (g : G) :
    bN.repr (D.quotModule bN x) g = D.quot (bN.repr x g) := by
  show bN.repr (bN.repr.symm ((bN.repr x).mapRange D.quot D.quot_zero)) g = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]

/-- The quotient of the division is linear over the polynomials in the variables `κ`. -/
theorem quotModule_rename_smul (s : MvPolynomial κ ℚ) (x : N) :
    D.quotModule bN (MvPolynomial.rename f s • x)
      = MvPolynomial.rename f s • D.quotModule bN x := by
  apply bN.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [repr_quotModule, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    repr_quotModule, smul_eq_mul, smul_eq_mul, quot_rename_mul]

/-- The vectors of the element with given vectors are the given vectors. -/
theorem tmul_liftModule (y : G →₀ (ρ.C → MvPolynomial κ ℚ)) :
    ρ.tmul bN (D.liftModule bN y) D.one = y := by
  refine Finsupp.ext fun g => ?_
  rw [MatRep.tmul_apply, repr_liftModule, D.map_lift]

include D in
/-- The vectors of an element are linear over the polynomials in the variables `κ`. -/
theorem tmul_rename_smul (s : MvPolynomial κ ℚ) (x : N) (v : ρ.C → MvPolynomial κ ℚ) :
    ρ.tmul bN (MvPolynomial.rename f s • x) v = s • ρ.tmul bN x v := by
  rw [MatRep.tmul_smul, D.map_rename, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]

/-- Division with remainder in a free module: an element is `b` times the quotient of the
division plus the element whose vectors are its vectors. -/
theorem smul_quotModule_add (x : N) :
    b • D.quotModule bN x + D.liftModule bN (ρ.tmul bN x D.one) = x := by
  apply bN.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    repr_quotModule, repr_liftModule, MatRep.tmul_apply]
  exact D.quot_spec (bN.repr x g)

include D in
/-- The vectors of a multiple of `b` vanish. -/
theorem tmul_self_smul (x : N) (v : ρ.C → MvPolynomial κ ℚ) : ρ.tmul bN (b • x) v = 0 := by
  rw [MatRep.tmul_smul, D.map_self, Matrix.zero_mulVec, map_zero]

/-- The quotient of the division of a multiple of `b` is the other factor. -/
theorem quotModule_smul (x : N) : D.quotModule bN (b • x) = x := by
  apply bN.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [repr_quotModule, map_smul, Finsupp.smul_apply, smul_eq_mul, quot_mul]

end Module


section Retract

variable {n : ℕ} (M : GradedFactorization ι n w₁) (a : MvPolynomial ι ℚ)

/-- The map `m ⊗ e₀ ↦ m mod b`, `m ⊗ e₁ ↦ 0` from `M ⊗ {a, b}` to the base change of `M` along
the representation on the quotient by `b`. -/
noncomputable def exclusionFun
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    M.Gen →₀ (ρ.C → MvPolynomial κ ℚ) :=
  ρ.tmul M.basis (koszulComponent M.carrier 0 t) D.one

/-- The section of `exclusionFun`: `y ↦ σ y ⊗ e₀ - ε (q (d (σ y))) ⊗ e₁`, where `σ` lifts the
vectors, `q` is the quotient of the division by `b` and `ε` the sign operator of `M`. -/
noncomputable def exclusionSection (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  koszulInclusion M.carrier 0 (D.liftModule M.basis y)
    - koszulInclusion M.carrier 1
      (M.sign (D.quotModule M.basis (M.d (D.liftModule M.basis y))))

/-- The homotopy of the exclusion: `m ⊗ e₀ ↦ ε (q m) ⊗ e₁`, `m ⊗ e₁ ↦ 0`. -/
noncomputable def exclusionHomotopy
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  koszulInclusion M.carrier 1
    (M.sign (D.quotModule M.basis (koszulComponent M.carrier 0 t)))

/-- The map `exclusionFun` commutes with the differentials. -/
theorem exclusionFun_d (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    D.exclusionFun M ((TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign (Matrix.toLin' !![0, b; a, 0]) :
          M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
      = ρ.mapLinear M.basis M.basis M.d (D.exclusionFun M t) := by
  rw [exclusionFun, koszulComponent_zero_d, map_add, LinearMap.add_apply,
    D.tmul_self_smul, add_zero, exclusionFun, MatRep.mapLinear_tmul]

/-- The map `exclusionSection` is a section of `exclusionFun`. -/
theorem exclusionFun_exclusionSection (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    D.exclusionFun M (D.exclusionSection M y) = y := by
  rw [exclusionFun, exclusionSection, map_sub, koszulComponent_koszulInclusion,
    koszulComponent_koszulInclusion, if_pos rfl, if_neg (by decide), sub_zero,
    D.tmul_liftModule]

/-- The vectors of the differential of the element with given vectors are the differential of
the base change applied to the vectors. -/
theorem tmul_d_liftModule (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    ρ.tmul M.basis (M.d (D.liftModule M.basis y)) D.one
      = ρ.mapLinear M.basis M.basis M.d y := by
  rw [← MatRep.mapLinear_tmul, D.tmul_liftModule]

/-- The key identity behind the section of the exclusion: with `q` the quotient of the division
by `b`, `σ` the lift of the vectors and `d̄` the differential of the base change,
`d q d σ + a σ = -q d σ d̄`, because `d² + a b` is multiplication by a polynomial `w` in the
variables `κ`. -/
theorem d_quotModule_d_liftModule (h : w₁ + a * b = MvPolynomial.rename f w)
    (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    M.d (D.quotModule M.basis (M.d (D.liftModule M.basis y)))
        + a • D.liftModule M.basis y
      = -D.quotModule M.basis (M.d (D.liftModule M.basis
          (ρ.mapLinear M.basis M.basis M.d y))) := by
  have hsq : ρ.mapLinear M.basis M.basis M.d (ρ.mapLinear M.basis M.basis M.d y) = w • y :=
    (M.matBaseChange ρ).d_sq y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ρ.mapLinear M.basis M.basis M.d y := ⟨_, rfl⟩
  rw [← hY]
  -- division of `d σ y` and of `d σ d̄ y`
  have e1 : b • D.quotModule M.basis (M.d (D.liftModule M.basis y))
      = M.d (D.liftModule M.basis y) - D.liftModule M.basis Y := by
    have h1 := D.smul_quotModule_add M.basis (M.d (D.liftModule M.basis y))
    rw [D.tmul_d_liftModule, ← hY] at h1
    exact eq_sub_of_add_eq h1
  have e2 : b • D.quotModule M.basis (M.d (D.liftModule M.basis Y))
      = M.d (D.liftModule M.basis Y) - MvPolynomial.rename f w • D.liftModule M.basis y := by
    have h1 := D.smul_quotModule_add M.basis (M.d (D.liftModule M.basis Y))
    have h2 : ρ.mapLinear M.basis M.basis M.d Y = w • y := by
      rw [hY]
      exact hsq
    rw [D.tmul_d_liftModule, h2, D.liftModule_smul] at h1
    exact eq_sub_of_add_eq h1
  -- both sides agree after multiplication by `b`
  have key : b • (M.d (D.quotModule M.basis (M.d (D.liftModule M.basis y)))
        + a • D.liftModule M.basis y)
      = b • (-D.quotModule M.basis (M.d (D.liftModule M.basis Y))) := by
    rw [smul_add, ← map_smul, e1, map_sub, M.d_sq, smul_neg, e2, smul_smul, ← h]
    rw [add_smul, mul_comm b a]
    abel
  have h3 := congrArg (D.quotModule M.basis) key
  rw [D.quotModule_smul, D.quotModule_smul] at h3
  exact h3

/-- The map `exclusionSection` commutes with the differentials. -/
theorem d_exclusionSection (h : w₁ + a * b = MvPolynomial.rename f w)
    (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    (TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign (Matrix.toLin' !![0, b; a, 0]) :
          M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
        (D.exclusionSection M y)
      = D.exclusionSection M (ρ.mapLinear M.basis M.basis M.d y) := by
  have key := D.d_quotModule_d_liftModule M a h y
  have e1 := D.smul_quotModule_add M.basis (M.d (D.liftModule M.basis y))
  rw [D.tmul_d_liftModule] at e1
  refine koszul_ext ?_ ?_
  · rw [koszulComponent_zero_d]
    simp only [exclusionSection, map_sub, koszulComponent_koszulInclusion, if_pos,
      sub_zero, zero_sub, GradedFactorization.sign_sign, map_neg, smul_neg,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false]
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm]
    exact e1.symm
  · rw [koszulComponent_one_d]
    simp only [exclusionSection, map_sub, koszulComponent_koszulInclusion, if_pos,
      sub_zero, zero_sub, map_neg,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false]
    rw [GradedFactorization.d_sign, neg_neg, ← map_smul, ← map_add, key, map_neg]

/-- The homotopy of the exclusion: the identity minus the composite of `exclusionFun` and its
section is `h d + d h` for `h = exclusionHomotopy`. -/
theorem exclusionHomotopy_d_add
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    t - D.exclusionSection M (D.exclusionFun M t)
      = D.exclusionHomotopy M
          ((TensorProduct.map M.d LinearMap.id
            + TensorProduct.map M.sign (Matrix.toLin' !![0, b; a, 0]) :
            M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
        + (TensorProduct.map M.d LinearMap.id
            + TensorProduct.map M.sign (Matrix.toLin' !![0, b; a, 0]) :
            M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
          (D.exclusionHomotopy M t) := by
  set m₀ := koszulComponent M.carrier 0 t with hm₀
  set m₁ := koszulComponent M.carrier 1 t with hm₁
  have e1 := D.smul_quotModule_add M.basis m₀
  -- the quotient of `d m₀`
  have e2 : D.quotModule M.basis (M.d m₀)
      = M.d (D.quotModule M.basis m₀)
        + D.quotModule M.basis (M.d (D.liftModule M.basis (ρ.tmul M.basis m₀ D.one))) := by
    conv_lhs => rw [← e1]
    rw [map_add, map_smul, map_add, D.quotModule_smul]
  refine koszul_ext ?_ ?_
  · rw [map_add, koszulComponent_zero_d]
    simp only [exclusionSection, exclusionHomotopy, exclusionFun, map_sub,
      koszulComponent_koszulInclusion, if_pos, sub_zero, zero_add, map_zero,
      GradedFactorization.sign_sign, show ¬((0 : Fin 2) = 1) by decide, if_false]
    rw [← hm₀, sub_eq_iff_eq_add]
    exact e1.symm
  · rw [map_add, koszulComponent_one_d]
    simp only [exclusionSection, exclusionHomotopy, exclusionFun, map_sub,
      koszulComponent_koszulInclusion, if_pos, zero_sub, map_zero, smul_zero, add_zero,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false,
      sub_neg_eq_add]
    rw [← hm₀, ← hm₁, koszulComponent_zero_d, ← hm₀, ← hm₁, map_add, D.quotModule_smul,
      map_add, GradedFactorization.sign_sign, e2, map_add,
      GradedFactorization.sign_d]
    abel

end Retract

section LinearMaps

variable {n : ℕ} (M : GradedFactorization ι n w₁)

/-- The map `exclusionFun` as a linear map over the polynomial ring in the variables `κ`. -/
noncomputable def exclusionLinearMap :
    RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ))
      →ₗ[MvPolynomial κ ℚ] (M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) where
  toFun t := D.exclusionFun M t
  map_add' t t' := by
    have h : ∀ t t' : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        D.exclusionFun M (t + t') = D.exclusionFun M t + D.exclusionFun M t' :=
      fun t t' => by simp only [exclusionFun, map_add, LinearMap.add_apply]
    exact h t t'
  map_smul' s t := by
    have h : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        D.exclusionFun M (MvPolynomial.rename f s • t) = s • D.exclusionFun M t :=
      fun t => by rw [exclusionFun, map_smul, D.tmul_rename_smul]; rfl
    exact h t

/-- The map `exclusionSection` as a linear map over the polynomial ring in the variables
`κ`. -/
noncomputable def exclusionSectionLinearMap :
    (M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) →ₗ[MvPolynomial κ ℚ]
      RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) where
  toFun y := D.exclusionSection M y
  map_add' y y' := by
    have h : D.exclusionSection M (y + y')
        = D.exclusionSection M y + D.exclusionSection M y' := by
      simp only [exclusionSection, map_add]
      abel
    exact h
  map_smul' s y := by
    have h : D.exclusionSection M (s • y)
        = MvPolynomial.rename f s • D.exclusionSection M y := by
      simp only [exclusionSection, liftModule_smul, map_smul, quotModule_rename_smul,
        smul_sub]
    exact h

/-- The map `exclusionHomotopy` as a linear map over the polynomial ring in the variables
`κ`. -/
noncomputable def exclusionHomotopyLinearMap :
    RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ))
      →ₗ[MvPolynomial κ ℚ]
        RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) where
  toFun t := D.exclusionHomotopy M t
  map_add' t t' := by
    have h : ∀ t t' : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        D.exclusionHomotopy M (t + t')
          = D.exclusionHomotopy M t + D.exclusionHomotopy M t' :=
      fun t t' => by simp only [exclusionHomotopy, map_add]
    exact h t t'
  map_smul' s t := by
    have h : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        D.exclusionHomotopy M (MvPolynomial.rename f s • t)
          = MvPolynomial.rename f s • D.exclusionHomotopy M t :=
      fun t => by
        simp only [exclusionHomotopy, map_smul, quotModule_rename_smul]
    exact h t

end LinearMaps

section Homogeneous

variable {n : ℕ} {M : GradedFactorization ι n w₁}

/-- The vectors of a homogeneous element form a homogeneous element of the base change, of the
same parity and degree. -/
theorem isHomogeneous_tmul_one {ε : ZMod 2} {j : ℤ} {x : M.carrier}
    (hx : M.IsHomogeneous ε j x) :
    (M.matBaseChange ρ).IsHomogeneous ε j (ρ.tmul M.basis x D.one) := by
  rintro ⟨g, c⟩
  show (M.parity g ≠ ε → (ρ.basis M.Gen).repr (ρ.tmul M.basis x D.one) (g, c) = 0) ∧
    HasDegree ((ρ.basis M.Gen).repr (ρ.tmul M.basis x D.one) (g, c))
      (j - (M.deg g + ρ.deg c))
  rw [MatRep.basis_repr, MatRep.tmul_apply]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(hx g).1 hne, map_zero, Matrix.zero_mulVec]
    rfl
  · exact (D.hasDegree_mulVec_one (hx g).2 c).congr (by ring)

/-- The element whose vectors form a homogeneous element of the base change is homogeneous, of
the same parity and degree. -/
theorem isHomogeneous_liftModule {ε : ZMod 2} {j : ℤ} {y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)}
    (hy : (M.matBaseChange ρ).IsHomogeneous ε j y) :
    M.IsHomogeneous ε j (D.liftModule M.basis y) := by
  have hy' : ∀ g c, (M.parity g ≠ ε → y g c = 0) ∧
      HasDegree (y g c) (j - (M.deg g + ρ.deg c)) := fun g c => by
    have h := hy (g, c)
    have e : (M.matBaseChange ρ).basis.repr y (g, c) = y g c := MatRep.basis_repr y g c
    rw [e] at h
    exact h
  intro g
  rw [D.repr_liftModule]
  refine ⟨fun hne => ?_, ?_⟩
  · have h0 : y g = 0 := funext fun c => (hy' g c).1 hne
    rw [h0, map_zero]
  · exact D.hasDegree_lift fun c => ((hy' g c).2).congr (by ring)

/-- The quotient of the division of a homogeneous element by `b`, homogeneous of degree `l`, is
homogeneous, of the same parity and of the degree lowered by `l`. -/
theorem isHomogeneous_quotModule {l : ℤ} (hb : HasDegree b l) {ε : ZMod 2} {j : ℤ}
    {x : M.carrier} (hx : M.IsHomogeneous ε j x) :
    M.IsHomogeneous ε (j - l) (D.quotModule M.basis x) := by
  intro g
  rw [D.repr_quotModule]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(hx g).1 hne, D.quot_zero]
  · exact (D.hasDegree_quot hb (hx g).2).congr (by ring)

end Homogeneous

section Exclusion

variable {n : ℕ} (hf : Function.Injective f) {a : MvPolynomial ι ℚ} {k : ℤ}
  (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k))
  (h : w₁ + a * b = MvPolynomial.rename f w) (M : GradedFactorization ι n w₁)

/-- The map `exclusionFun` takes the elements of the basis of `M ⊗ {a, b}` over the polynomial
ring in the variables `κ` to homogeneous elements of the same parity and degree. -/
theorem isHomogeneous_exclusionFun (g : M.Gen) (i : Fin 2)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.matBaseChange ρ).IsHomogeneous
      (M.parity g + (if i = 0 then 0 else 1) + 0)
      (M.deg g + (if i = 0 then 0 else n + 1 - k) + 2 * ((Finsupp.degree m : ℕ) : ℤ) + 0)
      (D.exclusionFun M ((splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ))) := by
  rw [exclusionFun, map_smul, koszulComponent_tmul]
  fin_cases i
  · have hx := (GradedFactorization.isHomogeneous_basis M g).smul
      (hasDegree_splitVariables_symm_monomial f hf m)
    simp only [Fin.zero_eta, Pi.single_eq_same, one_smul]
    exact (D.isHomogeneous_tmul_one hx).congr (by simp) (by simp)
  · simp only [Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne', zero_smul, smul_zero, map_zero, LinearMap.zero_apply]
    exact GradedFactorization.IsHomogeneous.zero _ _ _

/-- The section of the exclusion takes the elements of the basis of the base change of `M` to
homogeneous elements of the same parity and degree. -/
theorem isHomogeneous_exclusionSection (x : M.Gen × ρ.C) :
    (M.tensor (koszul n a b k ha hb)).IsHomogeneous (M.parity x.1 + 0)
      (M.deg x.1 + ρ.deg x.2 + 0) (D.exclusionSection M ((M.matBaseChange ρ).basis x)) := by
  have hx : M.IsHomogeneous (M.parity x.1) (M.deg x.1 + ρ.deg x.2)
      (D.liftModule M.basis ((M.matBaseChange ρ).basis x)) :=
    D.isHomogeneous_liftModule (GradedFactorization.isHomogeneous_basis (M.matBaseChange ρ) x)
  unfold exclusionSection
  have t1 := isHomogeneous_koszulInclusion M ha hb 0 hx
  have t2 := isHomogeneous_koszulInclusion M ha hb 1
    ((D.isHomogeneous_quotModule hb (hx.map M.d_graded)).map M.sign_graded)
  refine (t1.congr (by simp) (by simp)).sub (t2.congr ?_ ?_)
  · simp only [Fin.isValue, one_ne_zero, if_false, add_zero]
    rw [add_assoc]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, add_zero]
  · simp only [Fin.isValue, one_ne_zero, if_false, add_zero]
    ring

/-- The homotopy of the exclusion takes the elements of the basis of `M ⊗ {a, b}` over the
polynomial ring in the variables `κ` to homogeneous elements of the other parity, the degree
being lowered by `n + 1`. -/
theorem isHomogeneous_exclusionHomotopy (g : M.Gen) (i : Fin 2)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.tensor (koszul n a b k ha hb)).IsHomogeneous
      (M.parity g + (if i = 0 then 0 else 1) + 1)
      (M.deg g + (if i = 0 then 0 else n + 1 - k) + 2 * ((Finsupp.degree m : ℕ) : ℤ)
        + -(n + 1))
      (D.exclusionHomotopy M ((splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ))) := by
  rw [exclusionHomotopy, map_smul, koszulComponent_tmul]
  fin_cases i
  · have hx := (GradedFactorization.isHomogeneous_basis M g).smul
      (hasDegree_splitVariables_symm_monomial f hf m)
    have t := isHomogeneous_koszulInclusion M ha hb 1
      ((D.isHomogeneous_quotModule hb hx).map M.sign_graded)
    simp only [Fin.zero_eta, Pi.single_eq_same, one_smul]
    refine t.congr ?_ ?_
    · simp
    · simp only [Fin.isValue, one_ne_zero, if_false, if_true, add_zero]
      ring
  · simp only [Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne', zero_smul, smul_zero, map_zero]
    exact GradedFactorization.IsHomogeneous.zero _ _ _

/-- The linear map of the exclusion preserves parities and degrees. -/
theorem isGradedMap_exclusionLinearMap :
    IsGradedMap
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (ρ.basis M.Gen) (fun x => M.parity x.1) (fun x => M.deg x.1 + ρ.deg x.2)
      (D.exclusionLinearMap M) 0 0 := by
  rintro ⟨⟨g, i⟩, m⟩
  have key := D.isHomogeneous_exclusionFun hf (k := k) M g i m
  rw [← restrictBasis_tensorProduct_basisFun hf M g i m] at key
  exact key

include ha hb h in
/-- The section of the exclusion preserves parities and degrees. -/
theorem isGradedMap_exclusionSectionLinearMap :
    IsGradedMap (ρ.basis M.Gen) (fun x => M.parity x.1) (fun x => M.deg x.1 + ρ.deg x.2)
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (D.exclusionSectionLinearMap M) 0 0 := by
  intro x
  exact (D.isHomogeneous_exclusionSection ha hb M x).restrict
    (M := (M.tensor (koszul n a b k ha hb)).ofEq h) hf

include ha hb h in
/-- The homotopy of the exclusion reverses parities and lowers degrees by `n + 1`. -/
theorem isGradedMap_exclusionHomotopyLinearMap :
    IsGradedMap
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (D.exclusionHomotopyLinearMap M) 1 (-(n + 1)) := by
  rintro ⟨⟨g, i⟩, m⟩
  have key := (D.isHomogeneous_exclusionHomotopy hf ha hb M g i m).restrict
    (M := (M.tensor (koszul n a b k ha hb)).ofEq h) hf
  rw [← restrictBasis_tensorProduct_basisFun hf M g i m] at key
  exact key

end Exclusion

end Division

end MatRep

end MatrixFactorization

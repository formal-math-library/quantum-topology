import Canon.Lemmas.MatrixFactorization.QuotientExclusion

/-!
# Exclusion of a variable: multiplications between quotients, and the first entry of a row

Complements to the exclusion of a variable from `M ⊗ {a, b}` through a row with a free quotient
(`Canon/Lemmas/MatrixFactorization/QuotientExclusion.lean`).

* For two polynomials `b`, `b'` with free quotients and `u` with `b' ∣ u b`, the multiplication
  by `u` from the quotient by `b` to the quotient by `b'` has, in the bases of the two
  representations, the matrix `MatRep.Division.mulMatrix`, which intertwines the two
  representations.
* The exclusion through the first entry `a` of the row: the three maps that make `M ⊗ {a, c}`
  homotopy equivalent to `(M / a M)⟨1⟩`, with the degrees raised by the degree of the odd
  generator of the row, their identities and their degrees.  A homomorphism `(u₀, u₁)` of rows
  induces the multiplication by `u₁`.

## Main definitions and results

* `MatrixFactorization.MatRep.degShift`: a representation with the degrees of its basis raised.
* `MatrixFactorization.MatRep.Division.mulMatrix`, `mulMatrix_mul`, `isGradedMatrix_mulMatrix`,
  `mulHom`: the multiplication between two quotients, a homomorphism of representations.
* `MatrixFactorization.MatRep.Division.constMul`, `ofEq`: the division by a rational multiple
  of the polynomial, and by a polynomial equal to it.
* `MatrixFactorization.MatRep.Division.exclusionLinearMapFirst`,
  `exclusionSectionLinearMapFirst`, `exclusionHomotopyLinearMapFirst`: the projection, its
  section and the homotopy of the exclusion through the first entry;
  `exclusionFunFirst_d`, `exclusionFunFirst_exclusionSectionFirst`, `d_exclusionSectionFirst`,
  `exclusionHomotopyFirst_d_add`: their identities.
* `MatrixFactorization.MatRep.Division.exclusionFunFirst_map_of_apply`,
  `exclusionFunFirst_map_toLin'`: the square of a map of rows for the exclusion through the
  first entry.
-/

open CategoryTheory Matrix

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ : Type}

/-- The components of the image of an element of `N ⊗ R²` under `1 ⊗ ψ`, for a linear map `ψ`
that multiplies the two coordinates by `u₀` and `u₁`, are the multiples of its components by
`u₀` and `u₁`. -/
theorem koszulComponent_map_of_apply {N : Type} [AddCommGroup N] [Module (MvPolynomial ι ℚ) N]
    {ψ : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)}
    {u : Fin 2 → MvPolynomial ι ℚ} (hψ : ∀ v j, ψ v j = u j * v j) (j : Fin 2)
    (t : N ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    koszulComponent N j (TensorProduct.map LinearMap.id ψ t) = u j • koszulComponent N j t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    rw [TensorProduct.map_tmul, koszulComponent_tmul, koszulComponent_tmul, hψ,
      LinearMap.id_apply, smul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- The diagonal matrix with the entries `u`, `v` multiplies the two coordinates by `u` and
`v`. -/
theorem toLin'_diagonal_two_apply (u v : MvPolynomial ι ℚ) (x : Fin 2 → MvPolynomial ι ℚ)
    (j : Fin 2) : Matrix.toLin' !![u, 0; 0, v] x j = ![u, v] j * x j := by
  rw [Matrix.toLin'_apply]
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

namespace MatRep

variable {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}

/-- The graded matrix representation `ρ` with the degrees of its basis elements raised by
`e`. -/
def degShift (ρ : MatRep ι κ w₁ w) (e : ℤ) : MatRep ι κ w₁ w where
  C := ρ.C
  deg c := ρ.deg c + e
  toAlgHom := ρ.toAlgHom
  graded i := fun c' c => (ρ.graded i c' c).congr (by ring)
  map_potential := ρ.map_potential

/-- A matrix `Φ` that intertwines two representations takes `v ⊗ x` to `Φ v ⊗ x`. -/
theorem mapRange_mulVecLin_tmul_of_comm {ρ ρ' : MatRep ι κ w₁ w}
    {Φ : Matrix ρ'.C ρ.C (MvPolynomial κ ℚ)}
    (hΦ : ∀ p, Φ * ρ.toAlgHom p = ρ'.toAlgHom p * Φ) {N : Type}
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G : Type}
    (bN : Module.Basis G (MvPolynomial ι ℚ) N) (x : N) (v : ρ.C → MvPolynomial κ ℚ) :
    Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ) (ρ.tmul bN x v)
      = ρ'.tmul bN x (Φ *ᵥ v) := by
  ext g : 1
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, tmul_apply, tmul_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hΦ]

namespace Division

variable {f : κ → ι} {ρ ρ' : MatRep ι κ w₁ w} {b b' : MvPolynomial ι ℚ}
  (D : ρ.Division f b) (D' : ρ'.Division f b')

/-- The matrix of the multiplication by `u` from the quotient by `b` to the quotient by `b'`,
in the bases of the two representations: the vector `x` of the class of a polynomial `p` goes to
the vector of the class of `u p`.  It is well defined when `b'` divides `u b`. -/
noncomputable def mulMatrix (u : MvPolynomial ι ℚ) : Matrix ρ'.C ρ.C (MvPolynomial κ ℚ) :=
  Matrix.of fun c' c => (ρ'.toAlgHom (u * D.lift (Pi.single c 1)) *ᵥ D'.one) c'

/-- The multiplication by `u` takes a vector `x` to the vector of the class of `u` times the
lift of `x`. -/
theorem mulMatrix_mulVec (u : MvPolynomial ι ℚ) (x : ρ.C → MvPolynomial κ ℚ) :
    D.mulMatrix D' u *ᵥ x = ρ'.toAlgHom (u * D.lift x) *ᵥ D'.one := by
  have e : x = ∑ c, x c • (Pi.single c 1 : ρ.C → MvPolynomial κ ℚ) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e]
  rw [map_sum, Finset.mul_sum, map_sum, Matrix.sum_mulVec]
  funext c'
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [D.lift.map_smulₛₗ]
  show D.mulMatrix D' u c' c * x c = _
  have e1 : u * (MvPolynomial.rename f (x c) * D.lift (Pi.single c 1))
      = MvPolynomial.rename f (x c) * (u * D.lift (Pi.single c 1)) := by ring
  erw [e1]
  rw [map_mul, D'.map_rename, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The multiplication by `u` takes the vector of the class of `p` to the vector of the class
of `u p`, when `b'` divides `u b`. -/
theorem mulMatrix_mulVec_class {u : MvPolynomial ι ℚ} (hu : b' ∣ u * b)
    (p : MvPolynomial ι ℚ) :
    D.mulMatrix D' u *ᵥ (ρ.toAlgHom p *ᵥ D.one) = ρ'.toAlgHom (u * p) *ᵥ D'.one := by
  rw [mulMatrix_mulVec]
  obtain ⟨r, hr⟩ := hu
  have h0 : D.lift (ρ.toAlgHom p *ᵥ D.one) = p - b * D.quot p := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact D.quot_spec p
  have h1 : u * D.lift (ρ.toAlgHom p *ᵥ D.one) = u * p - b' * (r * D.quot p) := by
    rw [h0, mul_sub, ← mul_assoc, hr]
    ring
  rw [h1, map_sub, map_mul ρ'.toAlgHom b', D'.map_self, zero_mul, sub_zero]

/-- The multiplication by `u` takes the vector of the class of `1` to the vector of the class
of `u`. -/
theorem mulMatrix_mulVec_one {u : MvPolynomial ι ℚ} (hu : b' ∣ u * b) :
    D.mulMatrix D' u *ᵥ D.one = ρ'.toAlgHom u *ᵥ D'.one := by
  have h := D.mulMatrix_mulVec_class D' hu 1
  rwa [map_one, Matrix.one_mulVec, mul_one] at h

/-- The matrix of the multiplication by `u` intertwines the two representations. -/
theorem mulMatrix_mul {u : MvPolynomial ι ℚ} (hu : b' ∣ u * b) (p : MvPolynomial ι ℚ) :
    D.mulMatrix D' u * ρ.toAlgHom p = ρ'.toAlgHom p * D.mulMatrix D' u := by
  classical
  have h1 : ∀ x : ρ.C → MvPolynomial κ ℚ,
      (D.mulMatrix D' u * ρ.toAlgHom p) *ᵥ x = (ρ'.toAlgHom p * D.mulMatrix D' u) *ᵥ x := by
    intro x
    calc (D.mulMatrix D' u * ρ.toAlgHom p) *ᵥ x
        = D.mulMatrix D' u *ᵥ (ρ.toAlgHom p *ᵥ (ρ.toAlgHom (D.lift x) *ᵥ D.one)) := by
          rw [D.map_lift, Matrix.mulVec_mulVec]
      _ = D.mulMatrix D' u *ᵥ (ρ.toAlgHom (p * D.lift x) *ᵥ D.one) := by
          congr 1
          rw [Matrix.mulVec_mulVec, ← map_mul]
      _ = ρ'.toAlgHom (u * (p * D.lift x)) *ᵥ D'.one := D.mulMatrix_mulVec_class D' hu _
      _ = ρ'.toAlgHom p *ᵥ (ρ'.toAlgHom (u * D.lift x) *ᵥ D'.one) := by
          rw [Matrix.mulVec_mulVec, ← map_mul]
          congr 2
          ring
      _ = (ρ'.toAlgHom p * D.mulMatrix D' u) *ᵥ x := by
          rw [← mulMatrix_mulVec, Matrix.mulVec_mulVec]
  refine Matrix.ext fun c' c => ?_
  have h2 := congrFun (h1 (Pi.single c 1)) c'
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h2

/-- The matrix of the multiplication by a homogeneous polynomial of degree `e` is homogeneous
of degree `e`. -/
theorem isGradedMatrix_mulMatrix {u : MvPolynomial ι ℚ} {e : ℤ} (hu : HasDegree u e) :
    IsGradedMatrix ρ.deg ρ'.deg (D.mulMatrix D' u) e := by
  intro c' c
  exact (D'.hasDegree_mulVec_one (hu.mul (D.lift_graded c)) c').congr (by ring)

/-- The multiplication by a polynomial `u` of degree `s - s'`, from the quotient by `b` with the
degrees raised by `s` to the quotient by `b'` with the degrees raised by `s'`, as a homomorphism
of representations. -/
noncomputable def mulHom {u : MvPolynomial ι ℚ} (hu : b' ∣ u * b) {s s' : ℤ}
    (hdeg : HasDegree u (s - s')) : ρ.degShift s ⟶ ρ'.degShift s' :=
  have hgr : IsGradedMatrix (ρ.degShift s).deg (ρ'.degShift s').deg
      (show Matrix ρ'.C ρ.C (MvPolynomial κ ℚ) from D.mulMatrix D' u) 0 := fun c' c =>
    (D.isGradedMatrix_mulMatrix D' hdeg c' c).congr (by
      show s - s' + ρ.deg c - ρ'.deg c' = 0 + (ρ.deg c + s) - (ρ'.deg c' + s')
      ring)
  (⟨show Matrix ρ'.C ρ.C (MvPolynomial κ ℚ) from D.mulMatrix D' u,
    hgr, fun i => D.mulMatrix_mul D' hu (MvPolynomial.X i)⟩ :
    MatRep.homs (ρ.degShift s) (ρ'.degShift s'))

/-- The matrix of the multiplication by `u` as a homomorphism of representations. -/
theorem mulHom_val {u : MvPolynomial ι ℚ} (hu : b' ∣ u * b) {s s' : ℤ}
    (hdeg : HasDegree u (s - s')) : (D.mulHom D' hu hdeg).1 = D.mulMatrix D' u :=
  rfl

/-- Division with remainder by a nonzero rational multiple of `b`: the same remainders. -/
def constMul (D : ρ.Division f b) {q : ℚ} (hq : q ≠ 0) :
    ρ.Division f (MvPolynomial.C q * b) where
  one := D.one
  lift := D.lift
  map_rename := D.map_rename
  map_self := by rw [map_mul, D.map_self, mul_zero]
  map_lift := D.map_lift
  dvd_sub p := by
    obtain ⟨r, hr⟩ := D.dvd_sub p
    refine ⟨MvPolynomial.C q⁻¹ * r, ?_⟩
    rw [hr]
    have e : (MvPolynomial.C q : MvPolynomial ι ℚ) * MvPolynomial.C q⁻¹ = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hq, MvPolynomial.C_1]
    calc b * r = (MvPolynomial.C q * MvPolynomial.C q⁻¹) * (b * r) := by rw [e, one_mul]
      _ = MvPolynomial.C q * b * (MvPolynomial.C q⁻¹ * r) := by ring
  ne_zero := mul_ne_zero (fun h0 => hq (MvPolynomial.C_eq_zero.1 h0)) D.ne_zero
  one_graded := D.one_graded
  lift_graded := D.lift_graded

/-- Division with remainder by a polynomial equal to `b`: the same remainders. -/
def ofEq (D : ρ.Division f b) {b₁ : MvPolynomial ι ℚ} (e : b = b₁) : ρ.Division f b₁ where
  one := D.one
  lift := D.lift
  map_rename := D.map_rename
  map_self := e ▸ D.map_self
  map_lift := D.map_lift
  dvd_sub := e ▸ D.dvd_sub
  ne_zero := e ▸ D.ne_zero
  one_graded := D.one_graded
  lift_graded := D.lift_graded

section First

variable {a : MvPolynomial ι ℚ} (Da : ρ.Division f a) {n : ℕ} (M : GradedFactorization ι n w₁)
  (c : MvPolynomial ι ℚ)

/-- The map `m₀ ⊗ e₀ + m₁ ⊗ e₁ ↦ ε m₁ mod a` from `M ⊗ {a, c}` to the base change of `M` along
the representation on the quotient by the first entry `a`. -/
noncomputable def exclusionFunFirst
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    M.Gen →₀ (ρ.C → MvPolynomial κ ℚ) :=
  ρ.tmul M.basis (M.sign (koszulComponent M.carrier 1 t)) Da.one

/-- The section of `exclusionFunFirst`: `y ↦ q (d (σ y)) ⊗ e₀ + ε (σ y) ⊗ e₁`, where `σ` lifts
the vectors, `q` is the quotient of the division by `a` and `ε` the sign operator of `M`. -/
noncomputable def exclusionSectionFirst (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  koszulInclusion M.carrier 0 (Da.quotModule M.basis (M.d (Da.liftModule M.basis y)))
    + koszulInclusion M.carrier 1 (M.sign (Da.liftModule M.basis y))

/-- The homotopy of the exclusion through the first entry: `m₀ ⊗ e₀ + m₁ ⊗ e₁ ↦ q (ε m₁) ⊗ e₀`. -/
noncomputable def exclusionHomotopyFirst
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) :=
  koszulInclusion M.carrier 0
    (Da.quotModule M.basis (M.sign (koszulComponent M.carrier 1 t)))

/-- The map `exclusionFunFirst` anticommutes with the differentials: it is a map to the shifted
factorization. -/
theorem exclusionFunFirst_d (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    Da.exclusionFunFirst M ((TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign (Matrix.toLin' !![0, c; a, 0]) :
          M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
      = -ρ.mapLinear M.basis M.basis M.d (Da.exclusionFunFirst M t) := by
  rw [exclusionFunFirst, koszulComponent_one_d, map_add, map_smul,
    GradedFactorization.sign_sign, GradedFactorization.sign_d, map_add, LinearMap.add_apply,
    Da.tmul_self_smul, add_zero, map_neg, LinearMap.neg_apply, exclusionFunFirst,
    MatRep.mapLinear_tmul]

/-- The map `exclusionSectionFirst` is a section of `exclusionFunFirst`. -/
theorem exclusionFunFirst_exclusionSectionFirst (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    Da.exclusionFunFirst M (Da.exclusionSectionFirst M y) = y := by
  rw [exclusionFunFirst, exclusionSectionFirst, map_add, koszulComponent_koszulInclusion,
    koszulComponent_koszulInclusion, if_neg (by decide), if_pos rfl, zero_add,
    GradedFactorization.sign_sign, Da.tmul_liftModule]

/-- The map `exclusionSectionFirst` anticommutes with the differentials. -/
theorem d_exclusionSectionFirst (h : w₁ + a * c = MvPolynomial.rename f w)
    (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    (TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign (Matrix.toLin' !![0, c; a, 0]) :
          M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
        (Da.exclusionSectionFirst M y)
      = -Da.exclusionSectionFirst M (ρ.mapLinear M.basis M.basis M.d y) := by
  have h' : w₁ + c * a = MvPolynomial.rename f w := by rw [mul_comm]; exact h
  have key := Da.d_quotModule_d_liftModule M c h' y
  have e1 := Da.smul_quotModule_add M.basis (M.d (Da.liftModule M.basis y))
  rw [Da.tmul_d_liftModule] at e1
  refine koszul_ext ?_ ?_
  · rw [koszulComponent_zero_d]
    simp only [exclusionSectionFirst, map_add, map_neg, koszulComponent_koszulInclusion, if_pos,
      add_zero, zero_add, GradedFactorization.sign_sign,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false]
    exact key
  · rw [koszulComponent_one_d]
    simp only [exclusionSectionFirst, map_add, map_neg, koszulComponent_koszulInclusion, if_pos,
      add_zero, zero_add,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false]
    rw [GradedFactorization.d_sign, ← map_smul, eq_sub_of_add_eq e1, map_sub]
    abel

/-- The map `exclusionSectionFirst` is a map from the shifted factorization: it takes the
negative of the differential of the base change to the differential of `M ⊗ {a, c}`. -/
theorem exclusionSectionFirst_neg_d (h : w₁ + a * c = MvPolynomial.rename f w)
    (y : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) :
    Da.exclusionSectionFirst M (-ρ.mapLinear M.basis M.basis M.d y)
      = (TensorProduct.map M.d LinearMap.id
        + TensorProduct.map M.sign (Matrix.toLin' !![0, c; a, 0]) :
          M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
        (Da.exclusionSectionFirst M y) := by
  have hneg : ∀ z : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ),
      Da.exclusionSectionFirst M (-z) = -Da.exclusionSectionFirst M z := fun z => by
    simp only [exclusionSectionFirst, map_neg]
    abel
  rw [hneg, Da.d_exclusionSectionFirst M c h]

/-- The homotopy of the exclusion through the first entry: the identity minus the composite of
`exclusionFunFirst` and its section is `h d + d h` for `h = exclusionHomotopyFirst`. -/
theorem exclusionHomotopyFirst_d_add
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    t - Da.exclusionSectionFirst M (Da.exclusionFunFirst M t)
      = Da.exclusionHomotopyFirst M
          ((TensorProduct.map M.d LinearMap.id
            + TensorProduct.map M.sign (Matrix.toLin' !![0, c; a, 0]) :
            M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _) t)
        + (TensorProduct.map M.d LinearMap.id
            + TensorProduct.map M.sign (Matrix.toLin' !![0, c; a, 0]) :
            M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
          (Da.exclusionHomotopyFirst M t) := by
  set m₀ := koszulComponent M.carrier 0 t with hm₀
  set m₁ := koszulComponent M.carrier 1 t with hm₁
  have e1 := Da.smul_quotModule_add M.basis (M.sign m₁)
  -- the quotient of `d (ε m₁)`
  have e2 : Da.quotModule M.basis (M.d (M.sign m₁))
      = M.d (Da.quotModule M.basis (M.sign m₁))
        + Da.quotModule M.basis (M.d (Da.liftModule M.basis
            (ρ.tmul M.basis (M.sign m₁) Da.one))) := by
    conv_lhs => rw [← e1]
    rw [map_add, map_smul, map_add, Da.quotModule_smul]
  refine koszul_ext ?_ ?_
  · rw [map_add, koszulComponent_zero_d]
    simp only [exclusionSectionFirst, exclusionHomotopyFirst, exclusionFunFirst, map_sub, map_add,
      koszulComponent_koszulInclusion, if_pos, add_zero, map_zero, smul_zero,
      show ¬((0 : Fin 2) = 1) by decide, show ¬((1 : Fin 2) = 0) by decide, if_false]
    rw [← hm₀, ← hm₁, koszulComponent_one_d, ← hm₀, ← hm₁, map_add, map_smul,
      GradedFactorization.sign_sign, GradedFactorization.sign_d, map_add, Da.quotModule_smul,
      map_neg, e2]
    abel
  · rw [map_add, koszulComponent_one_d]
    simp only [exclusionSectionFirst, exclusionHomotopyFirst, exclusionFunFirst, map_sub, map_add,
      koszulComponent_koszulInclusion, if_pos, zero_add, map_zero,
      show ¬((1 : Fin 2) = 0) by decide, if_false]
    rw [← hm₁, ← map_smul, sub_eq_iff_eq_add, ← map_add, e1, GradedFactorization.sign_sign]

/-- The map `exclusionFunFirst` as a linear map over the polynomial ring in the variables
`κ`. -/
noncomputable def exclusionLinearMapFirst :
    RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ))
      →ₗ[MvPolynomial κ ℚ] (M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) where
  toFun t := Da.exclusionFunFirst M t
  map_add' t t' := by
    have h : ∀ t t' : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        Da.exclusionFunFirst M (t + t')
          = Da.exclusionFunFirst M t + Da.exclusionFunFirst M t' :=
      fun t t' => by simp only [exclusionFunFirst, map_add, LinearMap.add_apply]
    exact h t t'
  map_smul' s t := by
    have h : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        Da.exclusionFunFirst M (MvPolynomial.rename f s • t) = s • Da.exclusionFunFirst M t :=
      fun t => by rw [exclusionFunFirst, map_smul, map_smul, Da.tmul_rename_smul]; rfl
    exact h t

/-- The map `exclusionSectionFirst` as a linear map over the polynomial ring in the variables
`κ`. -/
noncomputable def exclusionSectionLinearMapFirst :
    (M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)) →ₗ[MvPolynomial κ ℚ]
      RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) where
  toFun y := Da.exclusionSectionFirst M y
  map_add' y y' := by
    have h : Da.exclusionSectionFirst M (y + y')
        = Da.exclusionSectionFirst M y + Da.exclusionSectionFirst M y' := by
      simp only [exclusionSectionFirst, map_add]
      abel
    exact h
  map_smul' s y := by
    have h : Da.exclusionSectionFirst M (s • y)
        = MvPolynomial.rename f s • Da.exclusionSectionFirst M y := by
      simp only [exclusionSectionFirst, liftModule_smul, map_smul, quotModule_rename_smul,
        smul_add]
    exact h

/-- The map `exclusionHomotopyFirst` as a linear map over the polynomial ring in the variables
`κ`. -/
noncomputable def exclusionHomotopyLinearMapFirst :
    RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ))
      →ₗ[MvPolynomial κ ℚ]
        RestrictVariables f (M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) where
  toFun t := Da.exclusionHomotopyFirst M t
  map_add' t t' := by
    have h : ∀ t t' : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        Da.exclusionHomotopyFirst M (t + t')
          = Da.exclusionHomotopyFirst M t + Da.exclusionHomotopyFirst M t' :=
      fun t t' => by simp only [exclusionHomotopyFirst, map_add]
    exact h t t'
  map_smul' s t := by
    have h : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
        Da.exclusionHomotopyFirst M (MvPolynomial.rename f s • t)
          = MvPolynomial.rename f s • Da.exclusionHomotopyFirst M t :=
      fun t => by
        simp only [exclusionHomotopyFirst, map_smul, quotModule_rename_smul]
    exact h t

variable {M} in
/-- A homogeneous element of the base change of `M` along `ρ` is homogeneous in the shifted base
change along `ρ` with the degrees raised by `s`: the parity changes and the degree is raised by
`s`. -/
theorem isHomogeneous_shift_degShift {ε : ZMod 2} {j : ℤ}
    {x : M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)} (hx : (M.matBaseChange ρ).IsHomogeneous ε j x)
    (s : ℤ) : ((M.matBaseChange (ρ.degShift s)).shift).IsHomogeneous (ε + 1) (j + s) x := by
  rintro ⟨g, c⟩
  have h := hx (g, c)
  refine ⟨fun hne => h.1 fun e => hne ?_, h.2.congr ?_⟩
  · show M.parity g + 1 = ε + 1
    rw [show M.parity g = ε from e]
  · show j - (M.deg g + ρ.deg c) = j + s - (M.deg g + (ρ.deg c + s))
    ring

variable (hf : Function.Injective f) {k : ℤ} (ha : HasDegree a k)
  {c : MvPolynomial ι ℚ} (hc : HasDegree c (2 * (n + 1) - k))
  (h : w₁ + a * c = MvPolynomial.rename f w)

/-- The map `exclusionFunFirst` takes the elements of the basis of `M ⊗ {a, c}` over the
polynomial ring in the variables `κ` to homogeneous elements of the same parity and degree of
the shifted base change. -/
theorem isHomogeneous_exclusionFunFirst (g : M.Gen) (i : Fin 2)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    ((M.matBaseChange (ρ.degShift (n + 1 - k))).shift).IsHomogeneous
      (M.parity g + (if i = 0 then 0 else 1) + 0)
      (M.deg g + (if i = 0 then 0 else n + 1 - k) + 2 * ((Finsupp.degree m : ℕ) : ℤ) + 0)
      (Da.exclusionFunFirst M ((splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ))) := by
  rw [exclusionFunFirst, map_smul, koszulComponent_tmul]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne', zero_smul, smul_zero, map_zero, LinearMap.zero_apply]
    exact GradedFactorization.IsHomogeneous.zero _ _ _
  · have hx := ((GradedFactorization.isHomogeneous_basis M g).smul
      (hasDegree_splitVariables_symm_monomial f hf m)).map M.sign_graded
    simp only [Fin.mk_one, Pi.single_eq_same, one_smul]
    refine (isHomogeneous_shift_degShift (Da.isHomogeneous_tmul_one hx) (n + 1 - k)).congr
      (by simp) ?_
    simp only [Fin.isValue, one_ne_zero, if_false, add_zero]
    ring

/-- The section of the exclusion through the first entry takes the elements of the basis of the
shifted base change of `M` to homogeneous elements of the same parity and degree. -/
theorem isHomogeneous_exclusionSectionFirst (x : M.Gen × ρ.C) :
    (M.tensor (koszul n a c k ha hc)).IsHomogeneous (M.parity x.1 + 1 + 0)
      (M.deg x.1 + (ρ.deg x.2 + (n + 1 - k)) + 0)
      (Da.exclusionSectionFirst M (ρ.basis M.Gen x)) := by
  have hx : M.IsHomogeneous (M.parity x.1) (M.deg x.1 + ρ.deg x.2)
      (Da.liftModule M.basis (ρ.basis M.Gen x)) :=
    Da.isHomogeneous_liftModule (GradedFactorization.isHomogeneous_basis (M.matBaseChange ρ) x)
  unfold exclusionSectionFirst
  have t1 := isHomogeneous_koszulInclusion M ha hc 0
    (Da.isHomogeneous_quotModule ha (hx.map M.d_graded))
  have t2 := isHomogeneous_koszulInclusion M ha hc 1 (hx.map M.sign_graded)
  refine (t1.congr (by simp) ?_).add (t2.congr (by simp) ?_)
  · simp only [Fin.isValue, if_true, add_zero]
    ring
  · simp only [Fin.isValue, one_ne_zero, if_false, add_zero]
    ring

/-- The homotopy of the exclusion through the first entry takes the elements of the basis of
`M ⊗ {a, c}` over the polynomial ring in the variables `κ` to homogeneous elements of the other
parity, the degree being lowered by `n + 1`. -/
theorem isHomogeneous_exclusionHomotopyFirst (g : M.Gen) (i : Fin 2)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    (M.tensor (koszul n a c k ha hc)).IsHomogeneous
      (M.parity g + (if i = 0 then 0 else 1) + 1)
      (M.deg g + (if i = 0 then 0 else n + 1 - k) + 2 * ((Finsupp.degree m : ℕ) : ℤ)
        + -(n + 1))
      (Da.exclusionHomotopyFirst M ((splitVariables f hf).symm (MvPolynomial.monomial m 1)
        • M.basis g ⊗ₜ[MvPolynomial ι ℚ] (Pi.single i 1 : Fin 2 → MvPolynomial ι ℚ))) := by
  rw [exclusionHomotopyFirst, map_smul, koszulComponent_tmul]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne', zero_smul, smul_zero, map_zero]
    exact GradedFactorization.IsHomogeneous.zero _ _ _
  · have hx := ((GradedFactorization.isHomogeneous_basis M g).smul
      (hasDegree_splitVariables_symm_monomial f hf m)).map M.sign_graded
    have t := isHomogeneous_koszulInclusion M ha hc 0 (Da.isHomogeneous_quotModule ha hx)
    simp only [Fin.mk_one, Pi.single_eq_same, one_smul]
    refine t.congr ?_ ?_
    · simp only [Fin.isValue, if_true, add_zero, one_ne_zero, if_false]
      rw [add_assoc]
      have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this, add_zero]
    · simp only [Fin.isValue, one_ne_zero, if_false, if_true, add_zero]
      ring

/-- The linear map of the exclusion through the first entry preserves parities and degrees. -/
theorem isGradedMap_exclusionLinearMapFirst :
    IsGradedMap
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (ρ.basis M.Gen) (fun x => M.parity x.1 + 1)
      (fun x => M.deg x.1 + (ρ.deg x.2 + (n + 1 - k)))
      (Da.exclusionLinearMapFirst M) 0 0 := by
  rintro ⟨⟨g, i⟩, m⟩
  have key := Da.isHomogeneous_exclusionFunFirst M hf (k := k) g i m
  rw [← restrictBasis_tensorProduct_basisFun hf M g i m] at key
  exact key

include ha hc h in
/-- The section of the exclusion through the first entry preserves parities and degrees. -/
theorem isGradedMap_exclusionSectionLinearMapFirst :
    IsGradedMap (ρ.basis M.Gen) (fun x => M.parity x.1 + 1)
      (fun x => M.deg x.1 + (ρ.deg x.2 + (n + 1 - k)))
      (restrictBasis hf (M.basis.tensorProduct (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.parity x.1.1 + (if x.1.2 = 0 then 0 else 1))
      (fun x : (M.Gen × Fin 2) × ({i // i ∉ Set.range f} →₀ ℕ) =>
        M.deg x.1.1 + (if x.1.2 = 0 then 0 else n + 1 - k)
          + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ))
      (Da.exclusionSectionLinearMapFirst M) 0 0 := by
  intro x
  exact (Da.isHomogeneous_exclusionSectionFirst M ha hc x).restrict
    (M := (M.tensor (koszul n a c k ha hc)).ofEq h) hf

include ha hc h in
/-- The homotopy of the exclusion through the first entry reverses parities and lowers degrees
by `n + 1`. -/
theorem isGradedMap_exclusionHomotopyLinearMapFirst :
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
      (Da.exclusionHomotopyLinearMapFirst M) 1 (-(n + 1)) := by
  rintro ⟨⟨g, i⟩, m⟩
  have key := (Da.isHomogeneous_exclusionHomotopyFirst M hf ha hc g i m).restrict
    (M := (M.tensor (koszul n a c k ha hc)).ofEq h) hf
  rw [← restrictBasis_tensorProduct_basisFun hf M g i m] at key
  exact key

/-- **A map of rows induces a multiplication, first entry.**  For a homomorphism `1 ⊗ ψ` from
`M ⊗ {a, c}` to `M ⊗ {a', c'}`, where `ψ` multiplies the two generators of the row by `u₀` and
`u₁`, the exclusion through `a'` of the image is the multiplication by `u₁`, from `M / a M` to
`M / a' M`, of the exclusion through `a`. -/
theorem exclusionFunFirst_map_of_apply {a' : MvPolynomial ι ℚ} (Da' : ρ'.Division f a')
    {ψ : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)}
    {u : Fin 2 → MvPolynomial ι ℚ} (hψ : ∀ v j, ψ v j = u j * v j) (hu : a' ∣ u 1 * a)
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    Da'.exclusionFunFirst M (TensorProduct.map LinearMap.id ψ t)
      = Finsupp.mapRange.linearMap (Matrix.mulVecLin (Da.mulMatrix Da' (u 1)))
        (Da.exclusionFunFirst M t) := by
  rw [exclusionFunFirst, koszulComponent_map_of_apply hψ, map_smul, MatRep.tmul_smul,
    ← Da.mulMatrix_mulVec_one Da' hu, exclusionFunFirst,
    MatRep.mapRange_mulVecLin_tmul_of_comm (Da.mulMatrix_mul Da' hu)]

/-- A map of rows with the diagonal matrix `(u, v)` induces, after the exclusion through the
first entries, the multiplication by `v`. -/
theorem exclusionFunFirst_map_toLin' {a' : MvPolynomial ι ℚ} (Da' : ρ'.Division f a')
    (u : MvPolynomial ι ℚ) {v : MvPolynomial ι ℚ} (hv : a' ∣ v * a)
    (t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ)) :
    Da'.exclusionFunFirst M (TensorProduct.map LinearMap.id (Matrix.toLin' !![u, 0; 0, v]) t)
      = Finsupp.mapRange.linearMap (Matrix.mulVecLin (Da.mulMatrix Da' v))
        (Da.exclusionFunFirst M t) :=
  Da.exclusionFunFirst_map_of_apply M Da' (u := ![u, v]) (toLin'_diagonal_two_apply u v) hv t

end First

end Division

end MatRep

end MatrixFactorization

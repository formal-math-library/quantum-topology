import Canon.Lemmas.MatrixFactorization.ComplexEquiv
import Canon.Lemmas.MatrixFactorization.Degree
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Potentials with a constant nonzero partial derivative

Let `M` be a graded factorization of `w` with a homogeneous basis, and let `∂` be the partial
derivative with respect to a variable `x_i`, applied to the coordinates in that basis.  The
commutator `h = ∂ d - d ∂` is linear over the polynomial ring (its matrix consists of the
derivatives of the entries of the matrix of `d`), and `h d + d h = ∂ d² - d² ∂` is the
multiplication by `∂w/∂x_i`.  So the multiplication by `∂w/∂x_i` is homotopic to zero on every
factorization of `w`; when `∂w/∂x_i` is a nonzero constant (a linear potential, which is the
case `n = 0` of the potentials of Khovanov and Rozansky), every graded factorization of `w` is
contractible and any two complexes of graded factorizations of `w` are equivalent.

## Main results

* `MatrixFactorization.GradedFactorization.derivHomotopy_comp_d_add`: `h d + d h = ∂w/∂x_i`.
* `MatrixFactorization.GradedFactorization.homotopic_id_zero_of_pderiv_eq_C`: contractibility.
* `MatrixFactorization.complexEquiv_of_pderiv_eq_C`: all complexes are equivalent.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

section coordinates

variable {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] {G : Type}
  (b : Module.Basis G (MvPolynomial ι ℚ) M) (i : ι)

/-- The partial derivative, with respect to the variable `x_i`, of the coordinates of an element
of a free module over a polynomial ring in a basis. -/
noncomputable def coordDeriv : M →+ M where
  toFun x := b.repr.symm ((b.repr x).mapRange (MvPolynomial.pderiv i) (map_zero _))
  map_zero' := by
    rw [map_zero, Finsupp.mapRange_zero, map_zero]
  map_add' x y := by
    rw [map_add, Finsupp.mapRange_add (fun p q => map_add _ p q), map_add]

/-- The coordinates of the derivative are the derivatives of the coordinates. -/
theorem repr_coordDeriv (x : M) (g : G) :
    b.repr (coordDeriv b i x) g = MvPolynomial.pderiv i (b.repr x g) := by
  show b.repr (b.repr.symm _) g = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]

/-- The derivative of the coordinates satisfies the rule of Leibniz. -/
theorem coordDeriv_smul (p : MvPolynomial ι ℚ) (x : M) :
    coordDeriv b i (p • x) = MvPolynomial.pderiv i p • x + p • coordDeriv b i x := by
  apply b.repr.injective
  refine Finsupp.ext fun g => ?_
  rw [repr_coordDeriv, map_add, map_smul, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, repr_coordDeriv, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The derivative of the coordinates vanishes on the elements of the basis. -/
theorem coordDeriv_basis (g : G) : coordDeriv b i (b g) = 0 := by
  classical
  apply b.repr.injective
  refine Finsupp.ext fun g' => ?_
  rw [repr_coordDeriv, Module.Basis.repr_self, map_zero, Finsupp.zero_apply,
    Finsupp.single_apply]
  split_ifs
  · exact MvPolynomial.pderiv_one
  · exact map_zero _

end coordinates

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) (i : ι)

/-- The commutator of the derivative of the coordinates with respect to `x_i` and the
differential of a graded factorization: the map whose matrix consists of the derivatives of the
entries of the matrix of the differential. -/
noncomputable def derivHomotopy : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier where
  toFun x := coordDeriv M.basis i (M.d x) - M.d (coordDeriv M.basis i x)
  map_add' x y := by
    rw [map_add, map_add, map_add, map_add]
    abel
  map_smul' p x := by
    rw [map_smul, coordDeriv_smul, coordDeriv_smul, map_add, map_smul, map_smul,
      RingHom.id_apply, smul_sub]
    abel

/-- The commutator of the derivative of the coordinates and the differential is a homotopy from
the multiplication by the derivative of the potential to zero. -/
theorem derivHomotopy_comp_d_add :
    M.derivHomotopy i ∘ₗ M.d + M.d ∘ₗ M.derivHomotopy i
      = MvPolynomial.pderiv i w • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) := by
  refine LinearMap.ext fun x => ?_
  show (coordDeriv M.basis i (M.d (M.d x)) - M.d (coordDeriv M.basis i (M.d x)))
      + M.d (coordDeriv M.basis i (M.d x) - M.d (coordDeriv M.basis i x))
    = MvPolynomial.pderiv i w • x
  rw [map_sub, M.d_sq, M.d_sq, coordDeriv_smul]
  abel

/-- The commutator of the derivative of the coordinates and the differential reverses parity
and has degree `n + 1 - 2`. -/
theorem isGradedMap_derivHomotopy :
    IsGradedMap M.basis M.parity M.deg M.basis M.parity M.deg (M.derivHomotopy i) 1
      (n + 1 - 2) := by
  intro g h
  have key : M.basis.repr (M.derivHomotopy i (M.basis g)) h
      = MvPolynomial.pderiv i (M.basis.repr (M.d (M.basis g)) h) := by
    show M.basis.repr (coordDeriv M.basis i (M.d (M.basis g)) -
      M.d (coordDeriv M.basis i (M.basis g))) h = _
    rw [coordDeriv_basis, map_zero, sub_zero, repr_coordDeriv]
  rw [key]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(M.d_graded g h).1 hne, map_zero]
  · exact MvPolynomial.IsWeightedHomogeneous.pderiv (M.d_graded g h).2 (by ring)

/-- **A potential with a constant nonzero partial derivative has only contractible
factorizations.**  If `∂w/∂x_i` is a nonzero constant, which happens for `n = 0` only, then the
identity of every graded factorization of `w` is homotopic to zero. -/
theorem homotopic_id_zero_of_pderiv_eq_C {w : MvPolynomial ι ℚ} (M : GradedFactorization ι 0 w)
    (i : ι) {c : ℚ} (hc : c ≠ 0) (hw : MvPolynomial.pderiv i w = MvPolynomial.C c) :
    Homotopic (𝟙 M) 0 := by
  refine ⟨(MvPolynomial.C c⁻¹ : MvPolynomial ι ℚ) • M.derivHomotopy i, fun g h => ?_, ?_⟩
  · have key : M.basis.repr (((MvPolynomial.C c⁻¹ : MvPolynomial ι ℚ) • M.derivHomotopy i)
          (M.basis g)) h
        = MvPolynomial.C c⁻¹ * M.basis.repr (M.derivHomotopy i (M.basis g)) h := by
      rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [key]
    refine ⟨fun hne => ?_, ?_⟩
    · rw [(M.isGradedMap_derivHomotopy i g h).1 hne, mul_zero]
    · exact ((HasDegree.C c⁻¹).mul (M.isGradedMap_derivHomotopy i g h).2).congr
        (by push_cast; ring)
  · have h1 := M.derivHomotopy_comp_d_add i
    rw [hw] at h1
    show LinearMap.id - 0 = ((MvPolynomial.C c⁻¹ : MvPolynomial ι ℚ) • M.derivHomotopy i) ∘ₗ M.d
      + M.d ∘ₗ ((MvPolynomial.C c⁻¹ : MvPolynomial ι ℚ) • M.derivHomotopy i)
    rw [sub_zero, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, h1, smul_smul,
      ← MvPolynomial.C_mul, inv_mul_cancel₀ hc, MvPolynomial.C_1, one_smul]

end GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Two complexes of graded factorizations all of whose terms are contractible are
equivalent. -/
theorem complexEquiv_of_forall_homotopic_id_zero
    (X Y : CochainComplex (GradedFactorization ι n w) ℤ)
    (hX : ∀ k, GradedFactorization.Homotopic (𝟙 (X.X k)) 0)
    (hY : ∀ k, GradedFactorization.Homotopic (𝟙 (Y.X k)) 0) : ComplexEquiv X Y := by
  have key : ∀ Z : CochainComplex (GradedFactorization ι n w) ℤ,
      (∀ k, GradedFactorization.Homotopic (𝟙 (Z.X k)) 0) → Limits.IsZero (hmfComplex Z) := by
    intro Z hZ
    rw [Limits.IsZero.iff_id_eq_zero]
    ext k
    have hk : Limits.IsZero ((toHmfAll ι n w).obj (Z.X k)) := by
      rw [Limits.IsZero.iff_id_eq_zero, ← (toHmfAll ι n w).map_id,
        (toHmfAll_map_eq_iff _ _).mpr (hZ k), Functor.map_zero]
    exact hk.eq_of_src _ _
  exact ComplexEquiv.of_hmfIso ((key X hX).iso (key Y hY))

/-- **Over a potential with a constant nonzero partial derivative all complexes are
equivalent**: every graded factorization of such a potential is contractible. -/
theorem complexEquiv_of_pderiv_eq_C {w : MvPolynomial ι ℚ} (i : ι) {c : ℚ} (hc : c ≠ 0)
    (hw : MvPolynomial.pderiv i w = MvPolynomial.C c)
    (X Y : CochainComplex (GradedFactorization ι 0 w) ℤ) : ComplexEquiv X Y :=
  complexEquiv_of_forall_homotopic_id_zero X Y
    (fun k => (X.X k).homotopic_id_zero_of_pderiv_eq_C i hc hw)
    (fun k => (Y.X k).homotopic_id_zero_of_pderiv_eq_C i hc hw)

end MatrixFactorization

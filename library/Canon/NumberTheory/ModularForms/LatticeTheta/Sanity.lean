import Canon.NumberTheory.ModularForms.LatticeTheta
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic.FinCases

open Complex Polynomial
open scoped Real UpperHalfPlane TensorProduct Polynomial.Bivariate Matrix

noncomputable section

namespace LatticeThetaSanity

/-- `ℤ` with the form `⟨x, y⟩ = xy`. -/
def zOne : LinearMap.BilinForm ℤ ℤ := LinearMap.mul ℤ ℤ

/-- `ℤ` with the form `⟨x, y⟩ = 2xy`. -/
def zTwo : LinearMap.BilinForm ℤ ℤ := 2 • LinearMap.mul ℤ ℤ

/-- The hyperbolic plane `U`: `ℤ²` with Gram matrix `[[0, 1], [1, 0]]`. -/
def hyp : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := Matrix.toLinearMap₂' ℤ !![0, 1; 1, 0]

/-- The Cartan (Gram) matrix of `E₈`. -/
def e8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, -1; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, 0; 0, 0, 0, 0, -1, 0, 0, 2]

/-- The inverse of the `E₈` Gram matrix (it has integer entries). -/
def e8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 3, 4, 5, 6, 4, 2, 3; 3, 6, 8, 10, 12, 8, 4, 6; 4, 8, 12, 15, 18, 12, 6, 9;
    5, 10, 15, 20, 24, 16, 8, 12; 6, 12, 18, 24, 30, 20, 10, 15; 4, 8, 12, 16, 20, 14, 7, 10;
    2, 4, 6, 8, 10, 7, 4, 5; 3, 6, 9, 12, 15, 10, 5, 8]

/-- The `E₈` lattice `ℤ⁸` with the form of Gram matrix `e8`. -/
def e8Form : LinearMap.BilinForm ℤ (Fin 8 → ℤ) := Matrix.toLinearMap₂' ℤ e8

lemma e8Inv_mul_e8 : e8Inv * e8 = 1 := by decide

lemma e8_mul_e8Inv : e8 * e8Inv = 1 := by decide

lemma e8Form_apply (x y : Fin 8 → ℤ) : e8Form x y =
    2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6
      + x 7 * y 7) - (x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 1 + x 2 * y 3 + x 3 * y 2
      + x 3 * y 4 + x 4 * y 3 + x 4 * y 5 + x 5 * y 4 + x 5 * y 6 + x 6 * y 5 + x 4 * y 7
      + x 7 * y 4) := by
  simp [e8Form, e8, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  ring

/-- `E₈` is a positive definite, even unimodular lattice (of rank 8). The field `free` follows
from `finite` and `posDef` (not proved here). -/
theorem e8_isPosDefEvenUnimodular : e8Form.IsPosDefEvenUnimodular := {
  finite := inferInstance
  free := inferInstance
  isSymm := ⟨fun x y => by rw [RingHom.id_apply, e8Form_apply, e8Form_apply]; ring⟩
  posDef := by
    intro x hx
    by_contra hlt
    have hle : e8Form x x ≤ 0 := not_lt.mp hlt
    have key : 840 * e8Form x x = 420 * (2 * x 0 - x 1) ^ 2 + 140 * (3 * x 1 - 2 * x 2) ^ 2
        + 70 * (4 * x 2 - 3 * x 3) ^ 2 + 42 * (5 * x 3 - 4 * x 4) ^ 2
        + 28 * (6 * x 4 - 5 * x 5 - 5 * x 7) ^ 2 + 20 * (7 * x 5 - 6 * x 6 - 5 * x 7) ^ 2
        + 15 * (8 * x 6 - 5 * x 7) ^ 2 + 105 * x 7 ^ 2 := by
      rw [e8Form_apply]; ring
    have s0 := sq_nonneg (2 * x 0 - x 1)
    have s1 := sq_nonneg (3 * x 1 - 2 * x 2)
    have s2 := sq_nonneg (4 * x 2 - 3 * x 3)
    have s3 := sq_nonneg (5 * x 3 - 4 * x 4)
    have s4 := sq_nonneg (6 * x 4 - 5 * x 5 - 5 * x 7)
    have s5 := sq_nonneg (7 * x 5 - 6 * x 6 - 5 * x 7)
    have s6 := sq_nonneg (8 * x 6 - 5 * x 7)
    have s7 := sq_nonneg (x 7)
    have t0 : 2 * x 0 - x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t1 : 3 * x 1 - 2 * x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t2 : 4 * x 2 - 3 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t3 : 5 * x 3 - 4 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t4 : 6 * x 4 - 5 * x 5 - 5 * x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t5 : 7 * x 5 - 6 * x 6 - 5 * x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t6 : 8 * x 6 - 5 * x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have t7 : x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have h6 : x 6 = 0 := by omega
    have h5 : x 5 = 0 := by omega
    have h4 : x 4 = 0 := by omega
    have h3 : x 3 = 0 := by omega
    have h2 : x 2 = 0 := by omega
    have h1 : x 1 = 0 := by omega
    have h0 : x 0 = 0 := by omega
    apply hx
    funext i
    fin_cases i <;> assumption
  even := fun x => ⟨x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
    - (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 4 * x 7),
    by rw [e8Form_apply]; ring⟩
  bijective := by
    constructor
    · intro x y hxy
      have h : x ᵥ* e8 = y ᵥ* e8 := by
        funext i
        have := LinearMap.congr_fun hxy (Pi.single i 1)
        rwa [e8Form, Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply',
          Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, dotProduct_single,
          dotProduct_single, mul_one, mul_one] at this
      have := congrArg (· ᵥ* e8Inv) h
      simpa [Matrix.vecMul_vecMul, e8_mul_e8Inv, Matrix.vecMul_one] using this
    · intro φ
      refine ⟨(fun j => φ (Pi.single j 1)) ᵥ* e8Inv, (Pi.basisFun ℤ (Fin 8)).ext fun i => ?_⟩
      rw [Pi.basisFun_apply, e8Form, Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, e8Inv_mul_e8, Matrix.vecMul_one, dotProduct_single, mul_one] }

/-- Non-instance: `ℤ` with `⟨x, y⟩ = xy` is unimodular and positive definite but odd. -/
theorem not_isPosDefEvenUnimodular_zOne : ¬ zOne.IsPosDefEvenUnimodular := fun h =>
  absurd (h.even 1) (by simp [zOne])

/-- Non-instance: `ℤ` with `⟨x, y⟩ = 2xy` is even and positive definite but not self-dual. -/
theorem not_isPosDefEvenUnimodular_zTwo : ¬ zTwo.IsPosDefEvenUnimodular := fun h => by
  obtain ⟨x, hx⟩ := h.bijective.2 LinearMap.id
  have := LinearMap.congr_fun hx 1
  simp [zTwo] at this
  omega

/-- Non-instance: the hyperbolic plane is even and unimodular but not positive definite. -/
theorem not_isPosDefEvenUnimodular_hyp : ¬ hyp.IsPosDefEvenUnimodular := fun h => by
  have := h.posDef (Pi.single 0 1) (by simp)
  simp [hyp, Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

/-- Degenerate: the zero lattice is a positive definite, even unimodular lattice. -/
theorem zeroLattice_isPosDefEvenUnimodular :
    (0 : LinearMap.BilinForm ℤ PUnit).IsPosDefEvenUnimodular := {
  finite := inferInstance
  free := inferInstance
  isSymm := ⟨fun _ _ => rfl⟩
  posDef := fun _ hl => (hl (Subsingleton.elim _ _)).elim
  even := fun _ => by simp
  bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun f =>
    ⟨0, by ext x; rw [Subsingleton.elim x 0]; exact (map_zero f).symm⟩⟩ }

/-- Agreement: the theta series of `ℤ` with `xy` is Jacobi's `θ(τ) = Σ_n e^{πin²τ}`. -/
theorem thetaSeries_zOne (τ : ℂ) : zOne.thetaSeries τ = jacobiTheta τ := by
  simp only [LinearMap.BilinForm.thetaSeries, jacobiTheta, zOne, LinearMap.mul_apply']
  exact tsum_congr fun n => by push_cast; ring_nf

/-- Degenerate: the theta series of the zero lattice is `1`. -/
theorem thetaSeries_zeroLattice (τ : ℂ) :
    (0 : LinearMap.BilinForm ℤ PUnit).thetaSeries τ = 1 := by
  simp [LinearMap.BilinForm.thetaSeries, tsum_fintype]

/-- The theta series of an even form is `1`-periodic in `τ`. -/
theorem thetaSeries_add_one {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (hB : ∀ ℓ, Even (B ℓ ℓ)) (τ : ℂ) :
    B.thetaSeries (τ + 1) = B.thetaSeries τ := by
  simp only [LinearMap.BilinForm.thetaSeries]
  refine tsum_congr fun ℓ => ?_
  obtain ⟨k, hk⟩ := hB ℓ
  exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, by rw [hk]; push_cast; ring⟩

/-- Agreement: the theta function of `ℤ` with `xy` at `w ⊗ 1` is Jacobi's `θ(w, τ)`. -/
theorem thetaFunction_zOne (w τ : ℂ) : zOne.thetaFunction (w ⊗ₜ 1) τ = jacobiTheta₂ w τ := by
  simp only [LinearMap.BilinForm.thetaFunction, jacobiTheta₂, jacobiTheta₂_term,
    LinearMap.BilinForm.baseChange_tmul, zOne, LinearMap.mul_apply']
  refine tsum_congr fun n => ?_
  congr 1
  simp [zsmul_eq_mul]
  ring

/-- The theta function at `z = 0` is the theta series. -/
theorem thetaFunction_zero {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (τ : ℂ) : B.thetaFunction 0 τ = B.thetaSeries τ := by
  simp [LinearMap.BilinForm.thetaFunction, LinearMap.BilinForm.thetaSeries]

/-- `σ` vanishes at `z = 0`. -/
theorem weierstrassSigma_zero (τ : ℂ) : weierstrassSigma 0 τ = 0 := by
  simp [weierstrassSigma]

/-- `σ` is odd in `z`. -/
theorem weierstrassSigma_neg (z τ : ℂ) : weierstrassSigma (-z) τ = -weierstrassSigma z τ := by
  have hP : ∀ u : ℂ, (∏' n : ℕ, (1 - Complex.exp (2 * π * I * τ) ^ (n + 1) * u⁻¹) *
      (1 - Complex.exp (2 * π * I * τ) ^ (n + 1) * u⁻¹⁻¹) /
      (1 - Complex.exp (2 * π * I * τ) ^ (n + 1)) ^ 2) =
      ∏' n : ℕ, (1 - Complex.exp (2 * π * I * τ) ^ (n + 1) * u) *
      (1 - Complex.exp (2 * π * I * τ) ^ (n + 1) * u⁻¹) /
      (1 - Complex.exp (2 * π * I * τ) ^ (n + 1)) ^ 2 :=
    fun u => tprod_congr fun n => by rw [inv_inv]; ring
  have hw : Complex.exp (2 * π * I * z) = Complex.exp (π * I * z) ^ 2 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have ha := Complex.exp_ne_zero (π * I * z)
  unfold weierstrassSigma
  rw [mul_neg, mul_neg, Complex.exp_neg, Complex.exp_neg, hP, inv_inv, hw]
  field_simp
  ring

/-- `σ` is antiperiodic: `σ(z + 1) = −σ(z)` (the factor `u^{1/2}` changes sign). -/
theorem weierstrassSigma_add_one (z τ : ℂ) :
    weierstrassSigma (z + 1) τ = -weierstrassSigma z τ := by
  have h1 : Complex.exp (π * I * (z + 1)) = -Complex.exp (π * I * z) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 : Complex.exp (2 * π * I * (z + 1)) = Complex.exp (2 * π * I * z) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [weierstrassSigma, h1, h2]
  ring

/-- `φ_μ(−z, τ) = φ_μ(z, τ)` for an even form `B`: the theta quotient is even in `z`. -/
theorem thetaSigmaQuotient_neg {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (hB : ∀ ℓ, Even (B ℓ ℓ)) (μ : L) (z τ : ℂ) :
    B.thetaSigmaQuotient μ (-z) τ = B.thetaSigmaQuotient μ z τ := by
  have hθ : B.thetaFunction ((-z) ⊗ₜ μ) τ = B.thetaFunction (z ⊗ₜ μ) τ := by
    simp only [LinearMap.BilinForm.thetaFunction]
    rw [← (Equiv.neg L).tsum_eq]
    refine tsum_congr fun ℓ => ?_
    simp [LinearMap.BilinForm.baseChange_tmul]
  rw [LinearMap.BilinForm.thetaSigmaQuotient, LinearMap.BilinForm.thetaSigmaQuotient, hθ,
    weierstrassSigma_neg, (hB μ).neg_zpow]

/-- `φ_0 = θ_L`: for `μ = 0` the quotient is the theta series. -/
theorem thetaSigmaQuotient_zero {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (z τ : ℂ) : B.thetaSigmaQuotient 0 z τ = B.thetaSeries τ := by
  simp [LinearMap.BilinForm.thetaSigmaQuotient, LinearMap.BilinForm.thetaFunction,
    LinearMap.BilinForm.thetaSeries]

/-- `θ_μ` is quadratic in `μ`: `θ_{2μ} = 4 θ_μ`. -/
theorem thetaSeriesMu_add_self {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (μ : L) (τ : ℂ) :
    B.thetaSeriesMu (μ + μ) τ = 4 * B.thetaSeriesMu μ τ := by
  simp only [LinearMap.BilinForm.thetaSeriesMu, map_add, LinearMap.add_apply, Int.cast_add]
  refine (tsum_congr fun ℓ => ?_).trans tsum_mul_left
  ring

/-- `θ_μ` of an even form is `1`-periodic in `τ`. -/
theorem thetaSeriesMu_add_one {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (hB : ∀ ℓ, Even (B ℓ ℓ)) (μ : L) (τ : ℂ) :
    B.thetaSeriesMu μ (τ + 1) = B.thetaSeriesMu μ τ := by
  have hq : Complex.exp (2 * π * I * (τ + 1)) = Complex.exp (2 * π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [LinearMap.BilinForm.thetaSeriesMu, hq]
  refine tsum_congr fun ℓ => ?_
  obtain ⟨k, hk⟩ := hB ℓ
  congr 1
  exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, by rw [hk]; push_cast; ring⟩

/-- Degenerate: `θ_0 = 0`. -/
theorem thetaSeriesMu_zero {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (τ : ℂ) : B.thetaSeriesMu 0 τ = 0 := by
  simp [LinearMap.BilinForm.thetaSeriesMu]

/-- `℘(z + 1, τ) = ℘(z, τ)`. -/
theorem weierstrassP_add_one (τ : ℍ) (z : ℂ) : τ.weierstrassP (z + 1) = τ.weierstrassP z :=
  τ.periodPair.weierstrassP_add_coe z ⟨_, τ.periodPair.ω₂_mem_lattice⟩

/-- `℘(z + τ, τ) = ℘(z, τ)`. -/
theorem weierstrassP_add_tau (τ : ℍ) (z : ℂ) : τ.weierstrassP (z + τ) = τ.weierstrassP z :=
  τ.periodPair.weierstrassP_add_coe z ⟨_, τ.periodPair.ω₁_mem_lattice⟩

/-- `℘` has a pole at `z = 0` (it is not continuous there). -/
theorem not_continuousAt_weierstrassP_zero (τ : ℍ) : ¬ ContinuousAt τ.weierstrassP 0 :=
  τ.periodPair.not_continuousAt_weierstrassP 0 (zero_mem _)

section Inversion

open WeierstrassCurve.Affine.CoordinateRing

variable {R : Type*} [CommRing R]

/-- `τ(y) = −y − a₁x − a₃`. -/
theorem negMap_root (W : WeierstrassCurve.Affine R) :
    negMap W (AdjoinRoot.root W.polynomial) =
      -AdjoinRoot.root W.polynomial - AdjoinRoot.of W.polynomial (C W.a₁ * X + C W.a₃) := by
  simp [negMap, WeierstrassCurve.Affine.negPolynomial]

/-- `τ` is an involution. -/
theorem negMap_negMap (W : WeierstrassCurve.Affine R) (f : W.CoordinateRing) :
    negMap W (negMap W f) = f := by
  have h : (negMap W).comp (negMap W) = AlgHom.id R[X] W.CoordinateRing := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, negMap_root, map_sub, map_neg, negMap_root,
      ← AdjoinRoot.algebraMap_eq, AlgHom.commutes, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun h f

/-- Agreement with Mathlib's point negation: at a point `(x, y)`, `τ(y)` takes the value
`negY x y = −y − a₁x − a₃`. -/
theorem negMap_eval (W : WeierstrassCurve.Affine R) (ev : W.CoordinateRing →+* R) (x y : R)
    (hR : ∀ r : R, ev (AdjoinRoot.of W.polynomial (C r)) = r)
    (hx : ev (AdjoinRoot.of W.polynomial X) = x) (hy : ev (AdjoinRoot.root W.polynomial) = y) :
    ev (negMap W (AdjoinRoot.root W.polynomial)) = W.negY x y := by
  rw [negMap_root]
  simp only [map_sub, map_neg, map_add, map_mul, hR, hx, hy, WeierstrassCurve.Affine.negY]
  ring

/-- Degenerate: for `a₁ = a₃ = 0`, `τ(y) = −y`. -/
theorem negMap_root_of_a₁_a₃_eq_zero (W : WeierstrassCurve.Affine R) (h1 : W.a₁ = 0)
    (h3 : W.a₃ = 0) :
    negMap W (AdjoinRoot.root W.polynomial) = -AdjoinRoot.root W.polynomial := by
  rw [negMap_root, h1, h3]; simp

end Inversion

end LatticeThetaSanity

namespace LatticeThetaSanity

/-- (An unfolding of `Matrix.toLinearMap₂'`, true of any matrix): on the standard basis
of `ℤ⁸` the form `e8Form` takes the entries of the matrix `e8`, `⟨eᵢ, eⱼ⟩ = e8 i j`. That `e8`
is the Cartan matrix of `E₈` is not proved here; the lattice is spanned by eight
simple roots of norm `2` joined by the Dynkin diagram. Hopkins, Algebraic topology and modular
forms (ICM 2002), §5.3, p. 296, states only the hypothesis on the lattice and the definition of
the theta series, and names no lattice; the example `E₈` does not come from the source. -/
theorem e8Form_single_single (i j : Fin 8) :
    e8Form (Pi.single i 1) (Pi.single j 1) = e8 i j := by
  simp [e8Form, Matrix.toLinearMap₂'_apply']

/-- Not the source's first assertion, only its translation half, at `E₈`: `θ_{E₈}` is invariant
under `τ ↦ τ + 1`. The source (p. 296) asserts a modularity statement for the theta series of a
positive definite even unimodular lattice; weight `4` and the `τ ↦ -1/τ` half are not proved
here. This uses the evenness field alone, holds termwise for every even form (the zero lattice
and `2 • e8Form` too), does not use unimodularity, and says nothing of convergence, self-duality
or weight. -/
theorem e8_thetaSeries_add_one (τ : ℂ) : e8Form.thetaSeries (τ + 1) = e8Form.thetaSeries τ :=
  thetaSeries_add_one e8Form e8_isPosDefEvenUnimodular.even τ

/-- The positivity field restated at `E₈`: the only vector of norm `0` in `E₈` is `0`. This holds
at every term of the structure; it names no theta series, and no coefficient `L_0` is
computed. -/
theorem e8Form_self_eq_zero_iff (ℓ : Fin 8 → ℤ) : e8Form ℓ ℓ = 0 ↔ ℓ = 0 := by
  refine ⟨fun h => by_contra fun hℓ => ?_, fun h => by simp [h]⟩
  have := e8_isPosDefEvenUnimodular.posDef ℓ hℓ
  omega

/-- Separation from the degenerate term on record, the zero lattice on `PUnit`: `E₈` has rank
`8` where the zero lattice has rank `0`, and `E₈` has a vector of norm `2` (a root), while the
zero form has no vector of nonzero norm. -/
theorem e8_separation_zeroLattice :
    Module.finrank ℤ (Fin 8 → ℤ) = 8 ∧ Module.finrank ℤ PUnit = 0 ∧
      e8Form (Pi.single 0 1) (Pi.single 0 1) = 2 ∧
      ∀ ℓ : PUnit, (0 : LinearMap.BilinForm ℤ PUnit) ℓ ℓ = 0 := by
  refine ⟨Module.finrank_fin_fun ℤ, Module.finrank_zero_of_subsingleton, ?_, fun _ => rfl⟩
  rw [e8Form_single_single]
  rfl

/-- Self-duality at the term, one functional: the vector `v = (2, 3, 4, 5, 6, 4, 2, 3)`, the
first row of `e8Inv`, pairs with every `y` to give `y 0`. So the coordinate functional
`x ↦ x 0`, which `2 • e8Form` misses, is `⟨v, -⟩` at `E₈`, and `µ₁ = v`, `µ₂ = e₀` have
`⟨µ₁, µ₂⟩ = 1`. See more: Hopkins, Algebraic topology and modular forms (ICM 2002), p. 299. -/
theorem e8Form_dual_zero (y : Fin 8 → ℤ) : e8Form ![2, 3, 4, 5, 6, 4, 2, 3] y = y 0 := by
  rw [e8Form_apply]
  simp only [Matrix.cons_val]
  ring

/-- The `E₈` Gram matrix is symmetric. -/
lemma e8_transpose : e8ᵀ = e8 := by decide

/-- The quadratic form of the matrix `e8` on `ℝ⁸`, written out. -/
lemma e8_real_quadratic (x : Fin 8 → ℝ) :
    star x ⬝ᵥ (e8.map (Int.cast : ℤ → ℝ) *ᵥ x) =
    2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 + x 6 * x 6
      + x 7 * x 7) - (x 0 * x 1 + x 1 * x 0 + x 1 * x 2 + x 2 * x 1 + x 2 * x 3 + x 3 * x 2
      + x 3 * x 4 + x 4 * x 3 + x 4 * x 5 + x 5 * x 4 + x 5 * x 6 + x 6 * x 5 + x 4 * x 7
      + x 7 * x 4) := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, Matrix.map_apply, e8,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- Over `ℝ` the matrix `e8` is positive definite. -/
lemma e8_real_posDef : (e8.map (Int.cast : ℤ → ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.transpose_map, e8_transpose]
  rw [e8_real_quadratic]
  by_contra hlt
  have hle := not_lt.mp hlt
  have key : (840 : ℝ) * (2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4
      + x 5 * x 5 + x 6 * x 6 + x 7 * x 7) - (x 0 * x 1 + x 1 * x 0 + x 1 * x 2 + x 2 * x 1
      + x 2 * x 3 + x 3 * x 2 + x 3 * x 4 + x 4 * x 3 + x 4 * x 5 + x 5 * x 4 + x 5 * x 6
      + x 6 * x 5 + x 4 * x 7 + x 7 * x 4)) = 420 * (2 * x 0 - x 1) ^ 2
      + 140 * (3 * x 1 - 2 * x 2) ^ 2 + 70 * (4 * x 2 - 3 * x 3) ^ 2
      + 42 * (5 * x 3 - 4 * x 4) ^ 2 + 28 * (6 * x 4 - 5 * x 5 - 5 * x 7) ^ 2
      + 20 * (7 * x 5 - 6 * x 6 - 5 * x 7) ^ 2 + 15 * (8 * x 6 - 5 * x 7) ^ 2
      + 105 * x 7 ^ 2 := by
    ring
  have s0 := sq_nonneg (2 * x 0 - x 1)
  have s1 := sq_nonneg (3 * x 1 - 2 * x 2)
  have s2 := sq_nonneg (4 * x 2 - 3 * x 3)
  have s3 := sq_nonneg (5 * x 3 - 4 * x 4)
  have s4 := sq_nonneg (6 * x 4 - 5 * x 5 - 5 * x 7)
  have s5 := sq_nonneg (7 * x 5 - 6 * x 6 - 5 * x 7)
  have s6 := sq_nonneg (8 * x 6 - 5 * x 7)
  have s7 := sq_nonneg (x 7)
  have t0 : 2 * x 0 - x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have t1 : 3 * x 1 - 2 * x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have t2 : 4 * x 2 - 3 * x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have t3 : 5 * x 3 - 4 * x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have t4 : 6 * x 4 - 5 * x 5 - 5 * x 7 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have t5 : 7 * x 5 - 6 * x 6 - 5 * x 7 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have t6 : 8 * x 6 - 5 * x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have t7 : x 7 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have h6 : x 6 = 0 := by linarith
  have h5 : x 5 = 0 := by linarith
  have h4 : x 4 = 0 := by linarith
  have h3 : x 3 = 0 := by linarith
  have h2 : x 2 = 0 := by linarith
  have h1 : x 1 = 0 := by linarith
  have h0 : x 0 = 0 := by linarith
  apply hx
  funext i
  fin_cases i <;> assumption

/-- Unimodularity at the term as a number: the `E₈` Gram matrix has determinant `1`. The integer
inverse `e8Inv` (self-duality) gives `det e8 = ±1`, and positivity over `ℝ` gives the sign. -/
theorem e8_det : e8.det = 1 := by
  have hmul : e8.det * e8Inv.det = 1 := by
    rw [← Matrix.det_mul, e8_mul_e8Inv, Matrix.det_one]
  have hpos : (0 : ℝ) < ((e8.det : ℤ) : ℝ) := by
    rw [Int.cast_det]
    exact e8_real_posDef.det_pos
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h
  · exact h
  · rw [h] at hpos
    norm_num at hpos

/-- Non-example: the doubled `E₈` form (still symmetric, positive definite
and even; not proved here) is not self-dual: every value `2⟨ℓ, -⟩` is even, so the
functional `x ↦ x 0` is not of the form `2⟨ℓ, -⟩`. -/
theorem not_isPosDefEvenUnimodular_two_smul_e8Form :
    ¬ (2 • e8Form).IsPosDefEvenUnimodular := fun h => by
  obtain ⟨x, hx⟩ := h.bijective.2 (LinearMap.proj 0)
  have := LinearMap.congr_fun hx (Pi.single 0 1)
  have h2 : 2 * e8Form x (Pi.single 0 1) = 1 := by
    simpa using this
  omega

/-- The standard form `⟨x, y⟩ = Σ xᵢ yᵢ` on `ℤ⁸` (Gram matrix the identity). -/
def dot8 : LinearMap.BilinForm ℤ (Fin 8 → ℤ) := Matrix.toLinearMap₂' ℤ 1

/-- Failing competitor of the same rank: `ℤ⁸` with the standard form is odd, since
`⟨e₀, e₀⟩ = 1` (that it is positive definite and unimodular is true but not proved here). -/
theorem not_isPosDefEvenUnimodular_dot8 : ¬ dot8.IsPosDefEvenUnimodular := fun h => by
  have := h.even (Pi.single 0 1)
  simp [dot8, Matrix.toLinearMap₂'_apply'] at this

end LatticeThetaSanity


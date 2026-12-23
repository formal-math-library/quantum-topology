import Canon.NumberTheory.ModularForms.ThetaSeries.QuadraticForm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Complex MvPolynomial MeasureTheory
open scoped Real UpperHalfPlane RealInnerProductSpace Matrix

noncomputable section

namespace QuadraticFormSanity

/-- Characterisation: the Gram matrix `(Q(eᵢ + eⱼ) − Q(eᵢ) − Q(eⱼ))ᵢⱼ` of any quadratic form on
`ℤⁿ` is even integral. -/
theorem isEvenIntegral_gram {n : Type*} [Fintype n] [DecidableEq n]
    (Q : QuadraticForm ℤ (n → ℤ)) : (LinearMap.toMatrix₂' ℤ Q.polarBilin).IsEvenIntegral := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => ⟨Q (Pi.single i 1), ?_⟩⟩
  · rw [LinearMap.toMatrix₂'_apply, LinearMap.toMatrix₂'_apply,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_comm]
  · rw [LinearMap.toMatrix₂'_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_self, two_nsmul]

/-- Non-instance: the identity matrix (`Q = ½(x² + y²)`) is not even integral. -/
theorem not_isEvenIntegral_one : ¬ (1 : Matrix (Fin 2) (Fin 2) ℤ).IsEvenIntegral := fun h =>
  absurd (h.2 0) (by simp)

/-- Non-instance: `[[2, 1], [0, 2]]` has even diagonal but is not symmetric. -/
theorem not_isEvenIntegral_nonsymm :
    ¬ (!![2, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsEvenIntegral := fun h => by
  have := congrFun (congrFun h.1 0) 1
  simp at this

/-- Agreement: `Θ_Q` is the theta series `Σ e^{πi⟨x,x⟩z}` of the lattice with form the polar
form `⟨x, y⟩ = Q(x + y) − Q(x) − Q(y)` (`LinearMap.BilinForm.thetaSeries`). -/
theorem thetaSeries_eq_polarBilin {Λ : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    (Q : QuadraticForm ℤ Λ) (z : ℍ) :
    Q.thetaSeries z = LinearMap.BilinForm.thetaSeries Q.polarBilin z := by
  refine tsum_congr fun x => ?_
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul]
  push_cast
  ring_nf

/-- Degenerate: the theta series of the zero lattice is the constant `1`. -/
theorem thetaSeries_punit (Q : QuadraticForm ℤ PUnit) (z : ℍ) : Q.thetaSeries z = 1 := by
  have h0 : ∀ x : PUnit, Q x = 0 := fun x => by
    rw [Subsingleton.elim x 0]; exact QuadraticMap.map_zero Q
  rw [QuadraticForm.thetaSeries, tsum_fintype]
  simp [h0]

/-- `R_Q(0) = 1` for positive definite `Q` (only `x = 0` represents `0`). -/
theorem representationNumber_zero {Λ : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    (Q : QuadraticForm ℤ Λ) (hQ : QuadraticMap.PosDef Q) : Q.representationNumber 0 = 1 := by
  rw [QuadraticForm.representationNumber, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp⟩, fun y => Subtype.ext ?_⟩
  by_contra h
  have := hQ y.1 h
  rw [y.2] at this
  simp at this

/-- The matrix `2·1` of `x₁² + ⋯ + xₘ²`. -/
def twoId (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℤ := Matrix.diagonal fun _ => 2

lemma twoId_inv (n : Type*) [Fintype n] [DecidableEq n] :
    ((twoId n).map ((↑) : ℤ → ℚ))⁻¹ = Matrix.diagonal fun _ => (1 / 2 : ℚ) := by
  apply Matrix.inv_eq_left_inv
  rw [twoId, Matrix.diagonal_map (by simp), Matrix.diagonal_mul_diagonal]
  norm_num

/-- `x₁² + ⋯ + xₘ²` (`m ≥ 1`) has level `4`. -/
theorem level_twoId (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    (twoId n).level = 4 := by
  unfold Matrix.level
  have h4 : 0 < 4 ∧ ∃ B : Matrix n n ℤ, B.IsEvenIntegral ∧
      B.map ((↑) : ℤ → ℚ) = ((4 : ℕ) : ℚ) • ((twoId n).map ((↑) : ℤ → ℚ))⁻¹ := by
    refine ⟨by norm_num, twoId n, ⟨Matrix.isSymm_diagonal _, fun i => ⟨1, by norm_num [twoId]⟩⟩,
      ?_⟩
    rw [twoId_inv]
    ext i j
    by_cases h : i = j <;> norm_num [twoId, h]
  refine le_antisymm (Nat.sInf_le h4) (le_csInf ⟨4, h4⟩ ?_)
  rintro N ⟨hN, B, hB, hBeq⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  rw [twoId_inv] at hBeq
  have h1 := congrFun (congrFun hBeq i) i
  simp at h1
  obtain ⟨r, hr⟩ := hB.2 i
  rw [hr] at h1
  push_cast at h1
  have h2 : (N : ℚ) = 4 * r := by linarith
  have h3 : (N : ℤ) = 4 * r := by exact_mod_cast h2
  omega

/-- Degenerate: the form in `0` variables has level `1`. -/
theorem level_fin_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : A.level = 1 := by
  unfold Matrix.level
  have h1 : 0 < 1 ∧ ∃ B : Matrix (Fin 0) (Fin 0) ℤ, B.IsEvenIntegral ∧
      B.map ((↑) : ℤ → ℚ) = ((1 : ℕ) : ℚ) • (A.map ((↑) : ℤ → ℚ))⁻¹ :=
    ⟨one_pos, A, ⟨Matrix.IsSymm.ext fun i => i.elim0, fun i => i.elim0⟩,
      by ext i; exact i.elim0⟩
  exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun N hN => hN.1)

/-- The matrix `[[2, 1], [1, 2]]` of `x² + xy + y²`. -/
def hexMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]

/-- `x² + xy + y²` has discriminant `−3` (not `+3`). -/
theorem quadraticDiscr_hex : hexMatrix.quadraticDiscr = -3 := by
  norm_num [Matrix.quadraticDiscr, hexMatrix, Matrix.det_fin_two_of]

/-- `χ₋₄` as a Dirichlet character modulo `4` with values in `ℂ`. -/
def chiNegFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The character of `x² + y²` (level `4`, `Δ = −4`) is `χ₋₄`. -/
theorem isDiscrCharacter_twoId : (twoId (Fin 2)).IsDiscrCharacter chiNegFour := by
  refine ⟨(level_twoId (Fin 2)).symm, fun p hp hp2 _ => ?_⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdisc : (twoId (Fin 2)).quadraticDiscr = -1 * 2 ^ 2 := by
    norm_num [Matrix.quadraticDiscr, twoId, Matrix.det_diagonal]
  have hgcd : Int.gcd 2 p = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  rw [hdisc, jacobiSym.mul_left, jacobiSym.at_neg_one hodd, jacobiSym.sq_one' hgcd, mul_one]
  rfl

/-- Non-instance: the trivial character mod `4` is not the character of `x² + y²` (at `p = 3`,
`(−4/3) = −1`). -/
theorem not_isDiscrCharacter_one :
    ¬ (twoId (Fin 2)).IsDiscrCharacter (1 : DirichletCharacter ℂ 4) := by
  rintro ⟨-, h⟩
  have h3 := h 3 Nat.prime_three (by norm_num) (by norm_num)
  have hdisc : (twoId (Fin 2)).quadraticDiscr = -1 * 2 ^ 2 := by
    norm_num [Matrix.quadraticDiscr, twoId, Matrix.det_diagonal]
  rw [hdisc, jacobiSym.mul_left, jacobiSym.sq_one' (by norm_num),
    jacobiSym.at_neg_one (by decide)] at h3
  have hχ : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
  have hu : IsUnit ((3 : ℕ) : ZMod 4) := by decide
  rw [hχ, MulChar.one_apply hu] at h3
  norm_num at h3

/-- Degenerate: the form in `0` variables has discriminant `1`. -/
theorem quadraticDiscr_fin_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : A.quadraticDiscr = 1 := by
  simp [Matrix.quadraticDiscr]

/-- Characterisation, easiest instance: a binary even integral form has `Δ ≡ 0, 1 (mod 4)`. -/
theorem quadraticDiscr_mod_four (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.IsEvenIntegral) :
    A.quadraticDiscr % 4 = 0 ∨ A.quadraticDiscr % 4 = 1 := by
  obtain ⟨hs, he⟩ := hA
  obtain ⟨r, hr⟩ := he 0
  obtain ⟨s, hs'⟩ := he 1
  have h10 : A 1 0 = A 0 1 := hs.apply 0 1
  have hd : A.quadraticDiscr = A 0 1 ^ 2 - 4 * r * s := by
    simp only [Matrix.quadraticDiscr, Fintype.card_fin, Matrix.det_fin_two, hr, hs', h10]
    ring
  rw [hd]
  rcases Int.even_or_odd (A 0 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    rw [show A 0 1 ^ 2 - 4 * r * s = 4 * (t ^ 2 - r * s) by rw [ht]; ring]
    simp
  · right
    rw [show A 0 1 ^ 2 - 4 * r * s = 1 + 4 * (t ^ 2 + t - r * s) by rw [ht]; ring]
    simp [Int.add_mul_emod_self_left]

/-- `ℤⁿ ⊂ ℝⁿ`, spanned by the standard basis, is a lattice of rank `n`. -/
theorem isZLattice_standard (n : ℕ) :
    IsZLattice ℝ (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) ∧
    Module.finrank ℤ
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) = n :=
  ⟨inferInstance, by rw [ZLattice.rank ℝ, finrank_euclideanSpace_fin]⟩

lemma covolume_span_basis {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis ι ℝ E) (b : Module.Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |e.toBasis.det b| := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume e.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
    OrthonormalBasis.coe_toBasis, measureReal_def, e.volume_parallelepiped, ENNReal.toReal_one,
    mul_one]

/-- `ℤ ⊂ ℝ` is unimodular. -/
theorem isUnimodular_int :
    ZLattice.IsUnimodular
      (Submodule.span ℤ (Set.range (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis)) := by
  have hrange : Set.range (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis = {1} := by
    rw [Set.range_unique, OrthonormalBasis.coe_toBasis, OrthonormalBasis.singleton_apply]
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · rw [hrange, Submodule.mem_span_singleton] at hx hy
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    exact ⟨k * l, by rw [Real.inner_apply]; simp⟩
  · rw [covolume_span_basis (OrthonormalBasis.singleton (Fin 1) ℝ), Module.Basis.det_self,
      abs_one]

/-- Example and degenerate case: `ℤⁿ ⊂ ℝⁿ` is unimodular for every `n`, including the zero lattice
of `ℝ⁰` (`n = 0`); for `n ≥ 1` it is odd, so outside the source's even lattices. -/
theorem isUnimodular_standard (n : ℕ) :
    ZLattice.IsUnimodular
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · rw [Module.Basis.mem_span_iff_repr_mem] at hx hy
    choose a ha using hx
    choose b hb using hy
    refine ⟨∑ i, a i * b i, ?_⟩
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      eq_intCast] at ha hb
    simp [PiLp.inner_apply, ha, hb, mul_comm]
  · rw [covolume_span_basis (EuclideanSpace.basisFun (Fin n) ℝ), Module.Basis.det_self, abs_one]

/-- Non-instance: `2ℤ ⊂ ℝ` is integral but has covolume `2`. -/
theorem not_isUnimodular_twoInt :
    ¬ ZLattice.IsUnimodular (Submodule.span ℤ (Set.range
      ((OrthonormalBasis.singleton (Fin 1) ℝ).toBasis.unitsSMul
        fun _ => Units.mk0 (2 : ℝ) two_ne_zero))) := by
  rintro ⟨-, h⟩
  rw [covolume_span_basis (OrthonormalBasis.singleton (Fin 1) ℝ),
    Module.Basis.det_unitsSMul_self] at h
  norm_num at h

/-- The basis `(2e₀, ½e₁)` of `ℝ²`. -/
def skewBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.unitsSMul
    ![Units.mk0 2 two_ne_zero, Units.mk0 (1 / 2) (by norm_num)]

/-- Non-instance: the lattice with basis `(2e₀, ½e₁)` has covolume `1` but is not integral
(`(½e₁)² = ¼`). -/
theorem not_isUnimodular_skew :
    ¬ ZLattice.IsUnimodular (Submodule.span ℤ (Set.range skewBasis)) := by
  rintro ⟨h, -⟩
  have hmem : skewBasis 1 ∈ Submodule.span ℤ (Set.range skewBasis) :=
    Submodule.subset_span ⟨1, rfl⟩
  obtain ⟨k, hk⟩ := h _ hmem _ hmem
  have hv : ⟪skewBasis 1, skewBasis 1⟫ = (1 / 4 : ℝ) := by
    rw [skewBasis, Module.Basis.unitsSMul_apply, Units.smul_def, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, OrthonormalBasis.coe_toBasis,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1]
    norm_num
  rw [hv] at hk
  have h4 : ((4 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h4' : 4 * k = 1 := by exact_mod_cast h4
  omega

/-- Characterisation, easiest instance: in rank `< 24` (bound `r = 1`) a lattice is extremal iff
it is positive definite even unimodular with a vector of `Q(x) = 1` (a root, `x² = 2`). -/
theorem isExtremal_iff_of_finrank_lt {Λ : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    (Q : QuadraticForm ℤ Λ) (hm : Module.finrank ℤ Λ < 24) :
    Q.IsExtremal ↔
      LinearMap.BilinForm.IsPosDefEvenUnimodular Q.polarBilin ∧ ∃ x, x ≠ 0 ∧ Q x = 1 := by
  have hr : Module.finrank ℤ Λ / 24 + 1 = 1 := by omega
  unfold QuadraticForm.IsExtremal
  rw [hr, Nat.cast_one]
  constructor
  · rintro ⟨h, hx, -⟩
    exact ⟨h, hx⟩
  · rintro ⟨h, hx⟩
    refine ⟨h, hx, fun y hy => ?_⟩
    have := h.posDef y hy
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul] at this
    omega

/-- Degenerate: the zero lattice is not extremal (it has no nonzero vector). -/
theorem not_isExtremal_punit (Q : QuadraticForm ℤ PUnit) : ¬ Q.IsExtremal := by
  rintro ⟨-, ⟨x, hx, -⟩, -⟩
  exact hx (Subsingleton.elim _ _)

/-- Non-instance: `ℤ` with `Q(x) = x²` attains `r = 1` but is not unimodular. -/
theorem not_isExtremal_sq : ¬ QuadraticForm.IsExtremal (QuadraticMap.sq : QuadraticForm ℤ ℤ) := by
  rintro ⟨h, -, -⟩
  obtain ⟨x, hx⟩ := h.bijective.2 LinearMap.id
  have h1 := LinearMap.congr_fun hx 1
  simp [QuadraticMap.polar] at h1
  have h2 : 2 * x = 1 := by linarith
  omega

/-- The Gram matrix of `E₈` (Dynkin diagram). -/
def e8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, -1; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, 0; 0, 0, 0, 0, -1, 0, 0, 2]

/-- The inverse of the `E₈` Gram matrix (it has integer entries). -/
def e8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 3, 4, 5, 6, 4, 2, 3; 3, 6, 8, 10, 12, 8, 4, 6; 4, 8, 12, 15, 18, 12, 6, 9;
    5, 10, 15, 20, 24, 16, 8, 12; 6, 12, 18, 24, 30, 20, 10, 15; 4, 8, 12, 16, 20, 14, 7, 10;
    2, 4, 6, 8, 10, 7, 4, 5; 3, 6, 9, 12, 15, 10, 5, 8]

/-- The upper triangular half `U` of the `E₈` Gram matrix, `Q(x) = xᵀUx`. -/
def e8Upper : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, 0, 0, 0, 0, 0, 0; 0, 1, -1, 0, 0, 0, 0, 0; 0, 0, 1, -1, 0, 0, 0, 0;
    0, 0, 0, 1, -1, 0, 0, 0; 0, 0, 0, 0, 1, -1, 0, -1; 0, 0, 0, 0, 0, 1, -1, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- The `E₈` lattice as the quadratic form `Q(x) = xᵀUx` on `ℤ⁸`. -/
def e8Quad : QuadraticForm ℤ (Fin 8 → ℤ) := Matrix.toQuadraticForm' e8Upper

/-- The `E₈` bilinear form with Gram matrix `e8`. -/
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

lemma e8Quad_polarBilin : e8Quad.polarBilin = e8Form := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [e8Form_apply, e8Quad, Matrix.toQuadraticForm', LinearMap.BilinMap.polarBilin_toQuadraticMap]
  simp [Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_eight, e8Upper]
  ring

lemma e8_isPosDefEvenUnimodular : e8Form.IsPosDefEvenUnimodular where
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
        Matrix.vecMul_vecMul, e8Inv_mul_e8, Matrix.vecMul_one, dotProduct_single, mul_one]

/-- `E₈` is extremal (rank `8`, `r = 1`, minimum `Q = 1` attained at a root). -/
theorem isExtremal_e8 : e8Quad.IsExtremal := by
  rw [isExtremal_iff_of_finrank_lt _ (by rw [Module.finrank_fin_fun]; norm_num),
    e8Quad_polarBilin]
  refine ⟨e8_isPosDefEvenUnimodular, Pi.single 0 1, by simp, ?_⟩
  have h := LinearMap.congr_fun₂ e8Quad_polarBilin (Pi.single 0 1) (Pi.single 0 1)
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul,
    e8Form_apply] at h
  simp at h
  omega

/-- `P = y² + 2xy` is spherical of degree `2` for `x² + xy + y²` (it is killed by
`Σ (A⁻¹)ᵢⱼ ∂ᵢ∂ⱼ`, not by `Σ Aᵢⱼ ∂ᵢ∂ⱼ`). -/
theorem isSpherical_hex :
    hexMatrix.IsSpherical 2 (X 1 * X 1 + X 0 * X 1 + X 0 * X 1) := by
  refine ⟨?_, ?_⟩
  · have h01 := (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))
    exact (((isHomogeneous_X ℂ (1 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))).add h01).add h01
  · simp [hexMatrix, Matrix.adjugate_fin_two_of, Fin.sum_univ_two, pderiv_X, Pi.single_apply,
      smul_eq_C_mul]
    ring

/-- Non-instance: `x²` is homogeneous but not harmonic for `x² + xy + y²`. -/
theorem not_isSpherical_hex_sq : ¬ hexMatrix.IsSpherical 2 (X 0 * X 0) := by
  rintro ⟨-, h⟩
  have h' := congrArg (MvPolynomial.eval fun _ => (0 : ℂ)) h
  have h2 : (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℂ →+* ℂ) 2 = 2 := map_ofNat _ 2
  simp [hexMatrix, Matrix.adjugate_fin_two_of, Fin.sum_univ_two, pderiv_X, Pi.single_apply,
    smul_eq_C_mul] at h'
  rw [h2] at h'
  norm_num at h'

/-- Non-instance: `x` is harmonic but not homogeneous of degree `2`. -/
theorem not_isSpherical_hex_X : ¬ hexMatrix.IsSpherical 2 (X 0) := fun h =>
  absurd (h.1.inj_right (isHomogeneous_X ℂ 0) (X_ne_zero 0)) (by norm_num)

/-- Agreement: weighting by `P = 1` gives the theta series `Θ_Q`. -/
theorem thetaSeriesWeighted_one {n : Type*} (Q : QuadraticForm ℤ (n → ℤ)) (z : ℍ) :
    Q.thetaSeriesWeighted 1 z = Q.thetaSeries z := by
  simp [QuadraticForm.thetaSeriesWeighted, QuadraticForm.thetaSeries]

/-- Characterisation, easiest instance: the weighted theta series of the odd polynomial `xᵢ`
vanishes (the terms at `x` and `−x` cancel). -/
theorem thetaSeriesWeighted_X {n : Type*} (Q : QuadraticForm ℤ (n → ℤ)) (i : n) (z : ℍ) :
    Q.thetaSeriesWeighted (X i) z = 0 := by
  set f : (n → ℤ) → ℂ := fun x =>
    MvPolynomial.eval (fun j => (x j : ℂ)) (X i) * cexp (2 * π * I * Q x * z) with hf
  have hneg : ∀ x, f (-x) = -f x := fun x => by simp [hf, QuadraticMap.map_neg]
  have h := (Equiv.neg (n → ℤ)).tsum_eq f
  simp only [Equiv.neg_apply, hneg, tsum_neg] at h
  change ∑' x, f x = 0
  linear_combination (-1 / 2 : ℂ) * h

end QuadraticFormSanity

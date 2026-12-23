import Canon.Lemmas.PerronFrobenius.UnitalBased
import Canon.Lemmas.PerronFrobenius.ZPlusRing
import Canon.Lemmas.ZPlusRing.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Frobenius–Perron dimensions in fusion rings

For the notions of `Canon.RingTheory.ZPlusRing` and `Canon.RingTheory.FrobeniusPerronDim` this
file states the results of Etingof–Gelaki–Nikshych–Ostrik, Exercise 3.3.2, Corollary 3.3.10,
Propositions 3.3.11 and 3.3.13 (3) and the remarks after Definition 3.3.12.  The proofs are in
`Canon.Lemmas.PerronFrobenius.UnitalBased`, which does not import these notions.

* `ZPlusRingB.tau_eq_repr_of_basis_eq_one`: when `1` is the basis element `b i₀`, the map
  `tau b` is the coordinate at `i₀`.
* `ZPlusRingB.isTransitive_of_isBasedRing`, `ZPlusRingB.isTransitive_of_isFusionRing`: a unital
  based ring is transitive.
* `ZPlusRingB.FusionRing.FPdim_mul`, `ZPlusRingB.FusionRing.FPdim_one`,
  `ZPlusRingB.FusionRing.one_le_FPdim_basis`: the Frobenius–Perron dimension of a fusion ring
  is a ring homomorphism with values `≥ 1` on the basis.
* `ZPlusRingB.FusionRing.exists_inverse_of_FPdim_eq_one`: a basis element of dimension `1` is
  invertible.
* `ZPlusRingB.FusionRing.leftMulReal_mulVec_FPdim`,
  `ZPlusRingB.FusionRing.rightMulReal_mulVec_FPdim`: the vector of the dimensions of the basis
  elements is a regular vector.
* `ZPlusRingB.FPdimRing_eq_sum`, `ZPlusRingB.FusionRing.one_le_FPdimRing`,
  `ZPlusRingB.FusionRing.isIntegral_FPdimRing`.
* `ZPlusRingB.FusionRing.map_FPdim_basis`, `ZPlusRingB.FusionRing.isIntegral_FPdimRing_div`:
  homomorphisms of fusion rings and canonical regular elements (Proposition 3.3.13 (3)).
* `ZPlusRingB.FusionRing.exists_nonneg_of_aeval_minpoly_FPdimRing_sub_one`: the Frobenius–Perron
  dimension of a fusion ring minus `1` is totally non-negative.
-/

open Module Matrix

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- In a ring whose identity is the basis element `b i₀`, the map `tau b` is the coordinate at
`i₀`. -/
theorem tau_eq_repr_of_basis_eq_one (b : Basis ι ℤ A) {i₀ : ι} (h1 : b i₀ = 1) (x : A) :
    tau b x = b.repr x i₀ := by
  classical
  have hlin : b.constr ℤ ((unitIndices b).indicator fun _ => (1 : ℤ))
      = (Finsupp.lapply i₀ : (ι →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (b.repr : A →ₗ[ℤ] ι →₀ ℤ) := by
    refine b.ext fun i => ?_
    rw [Basis.constr_basis]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Basis.repr_self,
      Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hi : i = i₀
    · subst hi
      have : i ∈ unitIndices b := by
        simp [unitIndices, ← h1]
      simp [Set.indicator_of_mem this]
    · have : i ∉ unitIndices b := by
        simp only [unitIndices, Set.mem_ofPred_eq, not_not, ← h1, Basis.repr_self,
          Finsupp.single_apply]
        rw [if_neg (Ne.symm hi)]
      simp [Set.indicator_of_notMem this, hi]
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F x) hlin

/-- The involution of a based ring whose identity is the basis element `b i₀`, with the two
conditions on `tau` read as conditions on the coefficient of `1`. -/
theorem exists_star_of_isBasedRing (b : Basis ι ℤ A) (hb : IsBasedRing b) {i₀ : ι}
    (h1 : b i₀ = 1) :
    ∃ star : ι → ι, Function.Involutive star ∧
      (∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
        b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x) ∧
      (∀ j, b.repr (b (star j) * b j) i₀ = 1) ∧
      ∀ i j, i ≠ star j → b.repr (b i * b j) i₀ = 0 := by
  obtain ⟨-, star, hinv, hanti, hτ1, hτ0⟩ := hb
  refine ⟨star, hinv, hanti, fun j => ?_, fun i j hij => ?_⟩
  · rw [← tau_eq_repr_of_basis_eq_one b h1]
    exact hτ1 j
  · rw [← tau_eq_repr_of_basis_eq_one b h1]
    exact hτ0 i j hij

/-- **A unital based ring is transitive** (no finiteness is needed). -/
theorem isTransitive_of_isBasedRing (b : Basis ι ℤ A) (hb : IsBasedRing b)
    (h1 : ∃ i, b i = 1) : IsTransitiveZPlusRing b := by
  obtain ⟨i₀, h1⟩ := h1
  obtain ⟨star, hinv, -, hτ1, -⟩ := exists_star_of_isBasedRing b hb h1
  exact UnitalBased.transitive_of_involutive b hb.1.1 h1 star hinv hτ1

/-- A fusion ring is transitive. -/
theorem isTransitive_of_isFusionRing (b : Basis ι ℤ A) (hb : IsFusionRing b) :
    IsTransitiveZPlusRing b :=
  isTransitive_of_isBasedRing b hb.1 hb.2.1

/-- The Frobenius–Perron dimension of a ring with a finite basis is the finite sum of the squares
of the dimensions of the basis elements. -/
theorem FPdimRing_eq_sum [Fintype ι] (b : Basis ι ℤ A) :
    FPdimRing b = ∑ i, FPdim b (b i) ^ 2 :=
  finsum_eq_sum_of_fintype _

/-- For a ring with a finite `ℤ`-basis, a ring homomorphism to a commutative ring sends every
element to a root of the characteristic polynomial of its matrix of left multiplication. -/
theorem aeval_ringHom_charpoly_leftMulMatrix [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (b : Basis ι ℤ A) (χ : A →+* R) (x : A) :
    Polynomial.aeval (χ x) (Algebra.leftMulMatrix b x).charpoly = 0 := by
  have h0 : Polynomial.aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly _
  have := Polynomial.aeval_algHom_apply χ.toIntAlgHom x (Algebra.leftMulMatrix b x).charpoly
  rw [h0, map_zero] at this
  exact this

namespace FusionRing

variable {b : Basis ι ℤ A}

/-- The basis of a fusion ring is a `ℤ₊`-basis. -/
theorem isZPlusBasis (hb : IsFusionRing b) : IsZPlusBasis b :=
  hb.1.1.1

/-- The basis of a fusion ring is nonempty. -/
theorem nonempty (hb : IsFusionRing b) : Nonempty ι :=
  let ⟨i, _⟩ := hb.2.1
  ⟨i⟩

/-- **The Frobenius–Perron dimension of a fusion ring is multiplicative.** -/
theorem FPdim_mul (hb : IsFusionRing b) (x y : A) : FPdim b (x * y) = FPdim b x * FPdim b y :=
  have := hb.2.2
  ZPlusRingB.FPdim_mul b (isZPlusBasis hb) (isTransitive_of_isFusionRing b hb) x y

/-- **The Frobenius–Perron dimension of a fusion ring sends `1` to `1`.** -/
theorem FPdim_one (hb : IsFusionRing b) : FPdim b 1 = 1 :=
  have := hb.2.2
  have := nonempty hb
  ZPlusRingB.FPdim_one b (isZPlusBasis hb) (isTransitive_of_isFusionRing b hb)

/-- **Basis elements of a fusion ring have Frobenius–Perron dimension at least `1`.** -/
theorem one_le_FPdim_basis (hb : IsFusionRing b) (i : ι) : 1 ≤ FPdim b (b i) :=
  have := hb.2.2
  ZPlusRingB.one_le_FPdim_basis b (isZPlusBasis hb) (isTransitive_of_isFusionRing b hb) i

/-- **The Frobenius–Perron dimension of a fusion ring is invariant under its involution**: every
map `star` with the properties asked in the definition of a based ring satisfies
`FPdim b (b (star i)) = FPdim b (b i)`. -/
theorem FPdim_star (hb : IsFusionRing b) (star : ι → ι) (hinv : Function.Involutive star)
    (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
    (hτ1 : ∀ j, tau b (b (star j) * b j) = 1) (i : ι) :
    FPdim b (b (star i)) = FPdim b (b i) := by
  have := hb.2.2
  obtain ⟨i₀, h1⟩ := hb.2.1
  refine UnitalBased.map_star b (isZPlusBasis hb) h1 star hinv hanti (fun j => ?_) (FPdim b)
    (FPdim_basis_eq_sSup b) i
  rw [← tau_eq_repr_of_basis_eq_one b h1]
  exact hτ1 j

/-- **Basis elements of dimension `1` are invertible.**  If a basis element `b i` of a fusion
ring has Frobenius–Perron dimension `1`, then some basis element is a two-sided inverse of
`b i`. -/
theorem exists_inverse_of_FPdim_eq_one (hb : IsFusionRing b) (i : ι)
    (hi : FPdim b (b i) = 1) : ∃ j, b i * b j = 1 ∧ b j * b i = 1 := by
  have := hb.2.2
  obtain ⟨i₀, h1⟩ := hb.2.1
  obtain ⟨star, hinv, hanti, hτ1, -⟩ := exists_star_of_isBasedRing b hb.1 h1
  exact ⟨star i, UnitalBased.mul_star_eq_one b (isZPlusBasis hb) h1 star hinv hanti hτ1 (FPdim b)
    (FPdim_basis_eq_sSup b) i hi⟩

/-- **The canonical regular vector of a fusion ring, left multiplication.**  Left multiplication
by `x` multiplies the vector of the Frobenius–Perron dimensions of the basis elements by
`FPdim b x`. -/
theorem leftMulReal_mulVec_FPdim [Fintype ι] [DecidableEq ι] (hb : IsFusionRing b) (x : A) :
    leftMulReal b x *ᵥ (fun i => FPdim b (b i)) = FPdim b x • fun i => FPdim b (b i) := by
  obtain ⟨i₀, h1⟩ := hb.2.1
  obtain ⟨star, hinv, hanti, hτ1, hτ0⟩ := exists_star_of_isBasedRing b hb.1 h1
  exact UnitalBased.leftMulReal_mulVec_basis_values b (isZPlusBasis hb) h1 star hinv hanti hτ1 hτ0
    (FPdim b) (FPdim_basis_eq_sSup b) x

/-- **The canonical regular vector of a fusion ring, right multiplication.**  Right
multiplication by `y` multiplies the vector of the Frobenius–Perron dimensions of the basis
elements by `FPdim b y`. -/
theorem rightMulReal_mulVec_FPdim [Fintype ι] [DecidableEq ι] (hb : IsFusionRing b) (y : A) :
    rightMulReal b y *ᵥ (fun i => FPdim b (b i)) = FPdim b y • fun i => FPdim b (b i) := by
  obtain ⟨i₀, h1⟩ := hb.2.1
  obtain ⟨star, hinv, hanti, hτ1, hτ0⟩ := exists_star_of_isBasedRing b hb.1 h1
  exact UnitalBased.rightMulReal_mulVec_basis_values b (isZPlusBasis hb) h1 star hinv hanti hτ1 hτ0
    (FPdim b) (FPdim_basis_eq_sSup b) y

/-- The Frobenius–Perron dimension of a fusion ring is at least `1`. -/
theorem one_le_FPdimRing (hb : IsFusionRing b) : 1 ≤ FPdimRing b := by
  have := hb.2.2
  cases nonempty_fintype ι
  obtain ⟨i₀, -⟩ := hb.2.1
  rw [FPdimRing_eq_sum]
  have h0 : (1 : ℝ) ≤ FPdim b (b i₀) ^ 2 := one_le_pow₀ (one_le_FPdim_basis hb i₀)
  exact h0.trans (Finset.single_le_sum (f := fun i => FPdim b (b i) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))

/-- The Frobenius–Perron dimension of a fusion ring is an algebraic integer. -/
theorem isIntegral_FPdimRing (hb : IsFusionRing b) : IsIntegral ℤ (FPdimRing b) := by
  have := hb.2.2
  cases nonempty_fintype ι
  rw [FPdimRing_eq_sum]
  exact IsIntegral.sum _ fun i _ => (isIntegral_FPdim_basis b (isZPlusBasis hb) i).pow 2

/-- **Images of canonical regular elements** (Proposition 3.3.13 (3)).  Let `f` be a ring
homomorphism between fusion rings whose matrix has entries `≥ 0` and such that every basis
element of the target occurs in the image of a basis element of the source.  Then `f` carries
the vector of the Frobenius–Perron dimensions of the basis elements of the source to that of
the target, multiplied by the quotient of the Frobenius–Perron dimensions of the two rings. -/
theorem map_FPdim_basis {ι' A' : Type*} [Ring A'] {b' : Basis ι' ℤ A'} [Fintype ι]
    (hb : IsFusionRing b) (hb' : IsFusionRing b') (f : A →+* A')
    (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j) (hsurj : ∀ j, ∃ i, b'.repr (f (b i)) j ≠ 0)
    (j : ι') :
    ∑ i, (b'.repr (f (b i)) j : ℝ) * FPdim b (b i)
      = FPdimRing b / FPdimRing b' * FPdim b' (b' j) := by
  classical
  have := hb'.2.2
  cases nonempty_fintype ι'
  obtain ⟨i₀, h1⟩ := hb.2.1
  obtain ⟨star, hinv, hanti, hτ1, hτ0⟩ := exists_star_of_isBasedRing b hb.1 h1
  obtain ⟨j₀, h1'⟩ := hb'.2.1
  obtain ⟨star', hinv', hanti', hτ1', hτ0'⟩ := exists_star_of_isBasedRing b' hb'.1 h1'
  rw [FPdimRing_eq_sum, FPdimRing_eq_sum]
  exact UnitalBased.map_basis_values b (isZPlusBasis hb) h1 star hinv hanti hτ1 hτ0 (FPdim b)
    (FPdim_basis_eq_sSup b) b' (isZPlusBasis hb') h1' star' hinv' hanti' hτ1' hτ0' (FPdim b')
    (FPdim_basis_eq_sSup b') f hf hsurj j

/-- In the situation of `map_FPdim_basis` the quotient of the Frobenius–Perron dimensions of the
two fusion rings is an algebraic integer (Proposition 3.3.13 (3)). -/
theorem isIntegral_FPdimRing_div {ι' A' : Type*} [Ring A'] {b' : Basis ι' ℤ A'}
    (hb : IsFusionRing b) (hb' : IsFusionRing b') (f : A →+* A')
    (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j) (hsurj : ∀ j, ∃ i, b'.repr (f (b i)) j ≠ 0) :
    IsIntegral ℤ (FPdimRing b / FPdimRing b') := by
  classical
  have := hb.2.2
  have := hb'.2.2
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  obtain ⟨i₀, h1⟩ := hb.2.1
  obtain ⟨star, hinv, hanti, hτ1, hτ0⟩ := exists_star_of_isBasedRing b hb.1 h1
  obtain ⟨j₀, h1'⟩ := hb'.2.1
  obtain ⟨star', hinv', hanti', hτ1', hτ0'⟩ := exists_star_of_isBasedRing b' hb'.1 h1'
  rw [FPdimRing_eq_sum, FPdimRing_eq_sum]
  exact UnitalBased.isIntegral_sum_sq_div_sum_sq b (isZPlusBasis hb) h1 star hinv hanti hτ1 hτ0
    (FPdim b) (FPdim_basis_eq_sSup b) b' (isZPlusBasis hb') h1' star' hinv' hanti' hτ1' hτ0'
    (FPdim b') (FPdim_basis_eq_sSup b') f hf hsurj

/-- **`FPdim(A) - 1` is totally non-negative** (remark after Definition 3.3.12): for a fusion
ring, every complex root of the minimal polynomial of `FPdimRing b - 1` over `ℤ` is a
non-negative real number.  Indeed `FPdimRing b - 1` is the Frobenius–Perron dimension of the sum
of the elements `b i * b (i*)` over the basis elements `b i ≠ 1`, whose matrix of left
multiplication is the sum of the matrices `L i * (L i)ᵀ`. -/
theorem exists_nonneg_of_aeval_minpoly_FPdimRing_sub_one (hb : IsFusionRing b) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (FPdimRing b - 1)) = 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  classical
  have := hb.2.2
  cases nonempty_fintype ι
  have := nonempty hb
  obtain ⟨i₀, hi₀⟩ := hb.2.1
  obtain ⟨-, star, hinv, hanti, h1, h0⟩ := hb.1
  set s : Finset ι := Finset.univ.erase i₀ with hs
  set Y : A := ∑ i ∈ s, b i * b (star i) with hY
  have hFP : FPdim b Y = FPdimRing b - 1 := by
    rw [hY, map_sum, FPdimRing_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      hi₀, FPdim_one hb, one_pow, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FPdim_mul hb, FPdim_star hb star hinv hanti h1, sq]
  have hmat : Algebra.leftMulMatrix b Y =
      ∑ i ∈ s, Algebra.leftMulMatrix b (b i) * (Algebra.leftMulMatrix b (b i))ᵀ := by
    rw [hY, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, leftMulMatrix_star hinv hanti h1 h0]
  have hroot : Polynomial.aeval (FPdim b Y) (Algebra.leftMulMatrix b Y).charpoly = 0 :=
    aeval_ringHom_charpoly_leftMulMatrix b
      (FPdimHom b (isZPlusBasis hb) (isTransitive_of_isFusionRing b hb)) Y
  have hint : IsIntegral ℤ (FPdim b Y) :=
    ⟨_, Matrix.charpoly_monic _, hroot⟩
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hroot
  rw [← hFP] at hz
  obtain ⟨q, hq⟩ := hdvd
  refine PerronFrobenius.exists_nonneg_of_aeval_charpoly_sum_mul_transpose s
    (fun i => Algebra.leftMulMatrix b (b i)) ?_
  rw [← hmat, hq, map_mul, hz, zero_mul]

end FusionRing

end ZPlusRingB

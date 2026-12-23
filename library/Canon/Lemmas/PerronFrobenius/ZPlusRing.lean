import Canon.Lemmas.PerronFrobenius.LeftMul
import Canon.RingTheory.FrobeniusPerronDim

/-!
# Frobenius–Perron dimensions in `ℤ₊`-rings: the basic theorems

This file states, for the notions of `Canon.RingTheory.ZPlusRing` and
`Canon.RingTheory.FrobeniusPerronDim`, the results of Etingof–Gelaki–Nikshych–Ostrik,
Propositions 3.3.4, 3.3.6, 3.3.9 and 3.3.13 (1), (2).  The proofs are in
`Canon.Lemmas.PerronFrobenius.LeftMul`, which does not import these notions.

Throughout, `A` is a ring with a `ℤ`-basis `b` indexed by a finite type; `hb : IsZPlusBasis b`
and `ht : IsTransitiveZPlusRing b`.  No basis element is assumed to be `1`.

## Computing

* `ZPlusRingB.perronEigenvalue_eq_perronRoot`: for an element `x` whose left multiplication has
  a matrix with entries `≥ 0`, `perronEigenvalue x` is the Perron root of that matrix.
* `ZPlusRingB.FPdim_eq_of_ringHom_pos`: a ring homomorphism to `ℝ` that is positive on the basis
  is `FPdim b` (no transitivity needed).

## Transitive rings

* `ZPlusRingB.FPdim_mul`, `ZPlusRingB.FPdim_one`, `ZPlusRingB.FPdimHom`: `FPdim b` is a ring
  homomorphism (Proposition 3.3.6 (1)).
* `ZPlusRingB.FPdim_basis_pos`, `ZPlusRingB.one_le_FPdim_basis` (Proposition 3.3.4 (2)).
* `ZPlusRingB.isIntegral_FPdim`, `ZPlusRingB.isIntegral_FPdim_basis`,
  `ZPlusRingB.norm_le_FPdim_basis_of_aeval_minpoly` (Proposition 3.3.4 (1), Remark 3.3.5).
* `ZPlusRingB.exists_regular_vector`, `ZPlusRingB.regular_vector_unique`: the coordinates of a
  regular element (Proposition 3.3.6 (2)).
* `ZPlusRingB.FPdim_eq_of_ringHom_nonneg`: uniqueness of the character (Proposition 3.3.6 (3)).
* `ZPlusRingB.FPdim_eq_perronEigenvalue`: elements with coordinates `≥ 0`
  (Proposition 3.3.6 (4)).
* `ZPlusRingB.FPdim_antiHom`: invariance under anti-automorphisms that permute the basis
  (Proposition 3.3.9).
* `ZPlusRingB.FPdim_map`: homomorphisms with matrix entries `≥ 0` preserve dimensions
  (Proposition 3.3.13 (1)).
* `ZPlusRingB.map_regular_vector`, `ZPlusRingB.map_regular_vector_ne_zero`: such homomorphisms
  carry regular elements to regular elements when every basis element of the target occurs in
  the image of a basis element of the source (Proposition 3.3.13 (2)).

## Matrix units

* `ZPlusRingB.not_FPdim_mul_stdBasis`: on the ring of integer matrices of size at least `2` with
  its basis of matrix units, which has no unit among its basis elements, `FPdim` is not
  multiplicative (Remark 3.3.7).
-/

open Module Matrix

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- The Frobenius–Perron dimension of a basis element is its `perronEigenvalue`. -/
theorem FPdim_basis (b : Basis ι ℤ A) (i : ι) : FPdim b (b i) = perronEigenvalue (b i) := by
  simp [FPdim]

/-- The Frobenius–Perron dimension of a basis element is the supremum of the eigenvalues `≥ 0`
of its left multiplication on `ℝ ⊗ A`. -/
theorem FPdim_basis_eq_sSup (b : Basis ι ℤ A) (i : ι) :
    FPdim b (b i) = sSup {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r} :=
  FPdim_basis b i

/-- For an element `x` of a ring with a finite nonempty `ℤ`-basis whose products `x * b j` have
coordinates `≥ 0`, the number `perronEigenvalue x` is the Perron root of the real matrix of left
multiplication by `x`. -/
theorem perronEigenvalue_eq_perronRoot [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Basis ι ℤ A) (x : A) (hx : ∀ j k, 0 ≤ b.repr (x * b j) k) :
    perronEigenvalue x = PerronFrobenius.perronRoot (leftMulReal b x) :=
  sSup_eigenvalues_mul_eq_perronRoot b x hx

/-- **Computing lemma for the largest eigenvalue.**  Let `b` be a finite `ℤ₊`-basis and `d` a
function on the index set with values `> 0` such that `∑ k, c i j k * d k = d i * d j`, where
`c i j k` is the coordinate at `k` of `b i * b j`.  Then `perronEigenvalue (b i) = d i`. -/
theorem perronEigenvalue_basis_eq_of_pos [Fintype ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ∑ k, (b.repr (b i * b j) k : ℝ) * d k = d i * d j) (i : ι) :
    perronEigenvalue (b i) = d i :=
  have : Nonempty ι := ⟨i⟩
  sSup_eigenvalues_mul_eq_of_pos_left b (b i) (fun j k => hb i j k) d hd (d i) (h i)

/-- **A positive character is the Frobenius–Perron dimension.**  If `b` is a finite `ℤ₊`-basis
of the ring `A` and `χ : A →+* ℝ` is a ring homomorphism with `χ (b i) > 0` for all `i`, then
`FPdim b x = χ x` for every `x`. -/
theorem FPdim_eq_of_ringHom_pos [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b) (χ : A →+* ℝ)
    (hχ : ∀ i, 0 < χ (b i)) (x : A) : FPdim b x = χ x :=
  PerronMap.eq_of_ringHom_pos b hb (FPdim b) (FPdim_basis_eq_sSup b) χ hχ x

/-- In a transitive ring with a finite `ℤ₊`-basis, the matrix of right multiplication by the sum
of the basis elements has entries `> 0`. -/
theorem rightMulReal_sum_pos [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (k j : ι) : 0 < rightMulReal b (∑ i, b i) k j :=
  PerronMap.rightMulReal_sum_pos b hb ht k j

/-- In a transitive ring with a finite `ℤ₊`-basis, the matrix of left multiplication by the sum
of the basis elements has entries `> 0`. -/
theorem leftMulReal_sum_pos [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (k j : ι) : 0 < leftMulReal b (∑ i, b i) k j :=
  PerronMap.leftMulReal_sum_pos b hb ht k j

/-- The matrix of left multiplication by a basis element of a `ℤ₊`-basis has entries `≥ 0`. -/
theorem leftMulReal_basis_nonneg [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (i k j : ι) : 0 ≤ leftMulReal b (b i) k j :=
  PerronMap.leftMulReal_basis_nonneg b hb i k j

/-- The matrix of right multiplication by a basis element of a `ℤ₊`-basis has entries `≥ 0`. -/
theorem rightMulReal_basis_nonneg [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (i k j : ι) : 0 ≤ rightMulReal b (b i) k j :=
  PerronMap.rightMulReal_basis_nonneg b hb i k j

/-- **Existence of the dimension character.**  Let `b` be a finite nonempty `ℤ₊`-basis of a
transitive ring `A`.  There are a vector `r` with entries `> 0` and sum `1` and a ring
homomorphism `χ : A →+* ℝ` with `χ (b i) > 0` such that left multiplication by every `x` sends
`r` to `χ x • r`. -/
theorem exists_pos_vector_ringHom [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) :
    ∃ (r : ι → ℝ) (χ : A →+* ℝ), (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧ (∀ i, 0 < χ (b i)) ∧
      ∀ x, leftMulReal b x *ᵥ r = χ x • r :=
  PerronMap.exists_pos_vector_ringHom b hb ht

/-- **The Frobenius–Perron dimension is multiplicative** in a transitive ring with a finite
`ℤ₊`-basis. -/
theorem FPdim_mul [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (x y : A) : FPdim b (x * y) = FPdim b x * FPdim b y :=
  PerronMap.map_mul b hb ht (FPdim b) (FPdim_basis_eq_sSup b) x y

/-- **The Frobenius–Perron dimension of `1` is `1`** in a transitive ring with a finite nonempty
`ℤ₊`-basis. -/
theorem FPdim_one [Finite ι] [Nonempty ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) : FPdim b 1 = 1 :=
  PerronMap.map_one b hb ht (FPdim b) (FPdim_basis_eq_sSup b)

/-- The Frobenius–Perron dimension of a transitive ring with a finite nonempty `ℤ₊`-basis, as a
ring homomorphism to the reals. -/
noncomputable def FPdimHom [Finite ι] [Nonempty ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) : A →+* ℝ :=
  { FPdim b with
    map_one' := FPdim_one b hb ht
    map_mul' := FPdim_mul b hb ht }

/-- **Basis elements have positive Frobenius–Perron dimension** in a transitive ring with a
finite `ℤ₊`-basis. -/
theorem FPdim_basis_pos [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (i : ι) : 0 < FPdim b (b i) :=
  PerronMap.basis_pos b hb ht (FPdim b) (FPdim_basis_eq_sSup b) i

/-- **Basis elements have Frobenius–Perron dimension at least `1`** in a transitive ring with a
finite `ℤ₊`-basis. -/
theorem one_le_FPdim_basis [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (i : ι) : 1 ≤ FPdim b (b i) :=
  PerronMap.one_le_basis b hb ht (FPdim b) (FPdim_basis_eq_sSup b) i

/-- **Uniqueness of the dimension character.**  In a transitive ring with a finite `ℤ₊`-basis, a
ring homomorphism to the reals with values `≥ 0` on the basis is the Frobenius–Perron
dimension. -/
theorem FPdim_eq_of_ringHom_nonneg [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (χ : A →+* ℝ) (hχ : ∀ i, 0 ≤ χ (b i)) (x : A) :
    FPdim b x = χ x :=
  PerronMap.eq_of_ringHom_nonneg b hb ht (FPdim b) (FPdim_basis_eq_sSup b) χ hχ x

/-- **The Frobenius–Perron dimension of an element with coordinates `≥ 0`** in a transitive ring
with a finite nonempty `ℤ₊`-basis is the largest eigenvalue `≥ 0` of its left multiplication. -/
theorem FPdim_eq_perronEigenvalue [Finite ι] [Nonempty ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) :
    FPdim b x = perronEigenvalue x :=
  PerronMap.eq_sSup_of_nonneg b hb ht (FPdim b) (FPdim_basis_eq_sSup b) hx

/-- **Invariance under anti-automorphisms.**  In a transitive ring with a finite `ℤ₊`-basis, the
Frobenius–Perron dimension is invariant under every additive map `σ` that reverses products,
fixes `1` and sends basis elements to basis elements. -/
theorem FPdim_antiHom [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (σ : A →+ A) (h1 : σ 1 = 1)
    (hmul : ∀ x y, σ (x * y) = σ y * σ x) (hσ : ∀ i, ∃ j, σ (b i) = b j) (x : A) :
    FPdim b (σ x) = FPdim b x :=
  PerronMap.antiHom b hb ht (FPdim b) (FPdim_basis_eq_sSup b) σ h1 hmul hσ x

/-- **Homomorphisms with matrix entries `≥ 0` preserve Frobenius–Perron dimensions.**  Let
`f : A →+* A'` be a ring homomorphism between transitive rings with finite `ℤ₊`-bases `b`, `b'`,
the second nonempty, such that each `f (b i)` has coordinates `≥ 0`.  Then
`FPdim b' (f x) = FPdim b x`. -/
theorem FPdim_map {ι' A' : Type*} [Ring A'] [Finite ι] [Finite ι'] [Nonempty ι']
    (b : Basis ι ℤ A) (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b)
    (b' : Basis ι' ℤ A') (hb' : IsZPlusBasis b') (ht' : IsTransitiveZPlusRing b')
    (f : A →+* A') (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j) (x : A) :
    FPdim b' (f x) = FPdim b x :=
  PerronMap.comp_ringHom b hb ht (FPdim b) (FPdim_basis_eq_sSup b) b' hb' ht' (FPdim b')
    (FPdim_basis_eq_sSup b') f hf x

/-- **Frobenius–Perron dimensions are algebraic integers**: in a transitive ring with a finite
nonempty `ℤ₊`-basis every value of `FPdim` is integral over `ℤ`. -/
theorem isIntegral_FPdim [Finite ι] [Nonempty ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (x : A) : IsIntegral ℤ (FPdim b x) :=
  PerronMap.isIntegral b hb ht (FPdim b) (FPdim_basis_eq_sSup b) x

/-- **Uniqueness of the regular vector.**  In a transitive ring with a finite `ℤ₊`-basis, let
`r` be a vector with entries `> 0` that left multiplication by the sum `s` of the basis elements
multiplies by `FPdim b s`.  Then every vector `w` with the same property is a multiple of
`r`. -/
theorem regular_vector_unique [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) {r w : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hreq : leftMulReal b (∑ i, b i) *ᵥ r = FPdim b (∑ i, b i) • r)
    (hweq : leftMulReal b (∑ i, b i) *ᵥ w = FPdim b (∑ i, b i) • w) : ∃ c : ℝ, w = c • r :=
  PerronMap.regular_vector_unique b hb ht hr hreq hweq

/-- **Existence of the regular vector.**  In a transitive ring with a finite nonempty
`ℤ₊`-basis there is a vector `r` with entries `> 0` and sum `1` such that left multiplication by
every `x` and right multiplication by every `y` multiply `r` by `FPdim b x` and by `FPdim b y`:
the coordinates of a regular element. -/
theorem exists_regular_vector [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      (∀ x, leftMulReal b x *ᵥ r = FPdim b x • r) ∧
      ∀ y, rightMulReal b y *ᵥ r = FPdim b y • r :=
  PerronMap.exists_regular_vector b hb ht (FPdim b) (FPdim_basis_eq_sSup b)

/-- The Frobenius–Perron dimension of a basis element of a finite `ℤ₊`-basis is an algebraic
integer. -/
theorem isIntegral_FPdim_basis [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b) (i : ι) :
    IsIntegral ℤ (FPdim b (b i)) :=
  PerronMap.isIntegral_basis b hb (FPdim b) (FPdim_basis_eq_sSup b) i

/-- **The Frobenius–Perron dimension dominates its conjugates.**  For a basis element `b i` of a
finite `ℤ₊`-basis, every complex root of the minimal polynomial over `ℤ` of `FPdim b (b i)` has
norm at most `FPdim b (b i)`. -/
theorem norm_le_FPdim_basis_of_aeval_minpoly [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (i : ι) {z : ℂ} (hz : Polynomial.aeval z (minpoly ℤ (FPdim b (b i))) = 0) :
    ‖z‖ ≤ FPdim b (b i) :=
  PerronMap.norm_le_basis_of_aeval_minpoly b hb (FPdim b) (FPdim_basis_eq_sSup b) i hz

/-- **Homomorphisms carry regular elements to regular elements** (Proposition 3.3.13 (2)).  Let
`f : A →+* A'` be a ring homomorphism between transitive rings with finite `ℤ₊`-bases `b`, `b'`
whose matrix has entries `≥ 0` and such that every basis element of `A'` occurs in the image of
a basis element of `A`.  If left multiplication by every `x` multiplies the vector `r` by
`FPdim b x`, then left multiplication by every `y` multiplies the image of `r` under the matrix
of `f` by `FPdim b' y`. -/
theorem map_regular_vector {ι' A' : Type*} [Ring A'] [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [Nonempty ι'] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (b' : Basis ι' ℤ A') (hb' : IsZPlusBasis b')
    (ht' : IsTransitiveZPlusRing b') (f : A →+* A') (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j)
    (hsurj : ∀ j, ∃ i, b'.repr (f (b i)) j ≠ 0) {r : ι → ℝ}
    (hr : ∀ x, leftMulReal b x *ᵥ r = FPdim b x • r) (y : A') :
    leftMulReal b' y *ᵥ (homMatrixReal b b' f *ᵥ r)
      = FPdim b' y • (homMatrixReal b b' f *ᵥ r) :=
  PerronMap.map_regular_vector b hb ht (FPdim b) (FPdim_basis_eq_sSup b) b' hb' ht' (FPdim b')
    (FPdim_basis_eq_sSup b') f hf hsurj hr y

/-- In the situation of `map_regular_vector`, the image of a nonzero regular vector is not
zero. -/
theorem map_regular_vector_ne_zero {ι' A' : Type*} [Ring A'] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [Nonempty ι] [Nonempty ι'] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (b' : Basis ι' ℤ A') (f : A →+* A')
    (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j) (hsurj : ∀ j, ∃ i, b'.repr (f (b i)) j ≠ 0)
    {r : ι → ℝ} (hr : ∀ x, leftMulReal b x *ᵥ r = FPdim b x • r) (hr0 : r ≠ 0) :
    homMatrixReal b b' f *ᵥ r ≠ 0 :=
  PerronMap.map_regular_vector_ne_zero b hb ht (FPdim b) (FPdim_basis_eq_sSup b) b' f hf hsurj
    hr hr0

/-- **The unit is needed** (Remark 3.3.7): on the ring of integer matrices of size at least `2`
with its basis of matrix units, `FPdim` is not multiplicative.  It takes the value `1` at two
distinct diagonal matrix units, whose product is zero. -/
theorem not_FPdim_mul_stdBasis {n : Type*} [Fintype n] [DecidableEq n] {i j : n} (h : i ≠ j) :
    FPdim (Matrix.stdBasis ℤ n n) (Matrix.stdBasis ℤ n n (i, i) * Matrix.stdBasis ℤ n n (j, j))
      ≠ FPdim (Matrix.stdBasis ℤ n n) (Matrix.stdBasis ℤ n n (i, i))
        * FPdim (Matrix.stdBasis ℤ n n) (Matrix.stdBasis ℤ n n (j, j)) :=
  not_map_mul_stdBasis (FPdim (Matrix.stdBasis ℤ n n)) (FPdim_basis_eq_sSup _) h

end ZPlusRingB

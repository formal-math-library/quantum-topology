/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The ring of the cells of the `2221` connection

The cells of the connection on the two `2221` graphs lie, in a suitable gauge, in the ring
`ℤ[θ][ω][u]` with `θ² = θ + 5` (so that the index `(5 + √21) / 2` is `θ + 2`), `ω² = -1 - ω`
and `u² = u - (θ + 2)`. This file builds the ring as an iterated quadratic algebra, with its
embedding in the complex numbers and the conjugation that this embedding carries to complex
conjugation.

## Main definitions

* `SmallIndexSubfactors.Izumi2221.IndexRing`, `CellRing`: the rings `ℤ[θ]` and `ℤ[θ][ω][u]`.
* `SmallIndexSubfactors.Izumi2221.toReal`, `toComplex`: their embeddings.
* `SmallIndexSubfactors.Izumi2221.cellConj`: the conjugation on coordinates.
* `SmallIndexSubfactors.Izumi2221.cellMul`: the product on coordinates.
-/

open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

/-- The ring homomorphism out of a quadratic algebra that sends its generator to a given root:
`QuadraticAlgebra.lift` for the algebra structure of a homomorphism of the coefficients. -/
noncomputable def quadraticAlgebraHom {A B : Type} [CommRing A] [CommRing B] {a b : A}
    (f : A →+* B) (x : B) (hx : x * x = f a + f b * x) : QuadraticAlgebra A a b →+* B :=
  letI := f.toAlgebra
  (QuadraticAlgebra.lift ⟨x, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    exact hx⟩).toRingHom

/-- The value of `quadraticAlgebraHom`. -/
theorem quadraticAlgebraHom_apply {A B : Type} [CommRing A] [CommRing B] {a b : A} (f : A →+* B)
    (x : B) (hx : x * x = f a + f b * x) (z : QuadraticAlgebra A a b) :
    quadraticAlgebraHom f x hx z = f z.re + f z.im * x := by
  let := f.toAlgebra
  change z.re • (1 : B) + z.im • x = _
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

namespace Izumi2221

/-- The ring `ℤ[θ]`, `θ² = θ + 5`. -/
abbrev IndexRing : Type :=
  QuadraticAlgebra ℤ 5 1

/-- The ring `ℤ[θ][ω]`, `ω² = -1 - ω`. -/
abbrev CubeRootRing : Type :=
  QuadraticAlgebra IndexRing ⟨-1, 0⟩ ⟨-1, 0⟩

/-- The ring `ℤ[θ][ω][u]`, `u² = u - (θ + 2)`. -/
abbrev CellRing : Type :=
  QuadraticAlgebra CubeRootRing ⟨⟨-2, -1⟩, 0⟩ ⟨⟨1, 0⟩, 0⟩

/-- The product in `ℤ[θ]`, on coordinates. -/
def indexMul (x y : IndexRing) : IndexRing :=
  ⟨x.re * y.re + 5 * (x.im * y.im), x.re * y.im + x.im * y.re + x.im * y.im⟩

/-- `indexMul` is the product. -/
theorem indexMul_eq (x y : IndexRing) : indexMul x y = x * y := by
  ext <;> simp [indexMul] <;> ring

/-- The product in `ℤ[θ][ω]`, on coordinates. -/
def cubeMul (x y : CubeRootRing) : CubeRootRing :=
  ⟨indexMul x.re y.re - indexMul x.im y.im,
    indexMul x.re y.im + indexMul x.im y.re - indexMul x.im y.im⟩

/-- `cubeMul` is the product. -/
theorem cubeMul_eq (x y : CubeRootRing) : cubeMul x y = x * y := by
  ext <;> simp [cubeMul, indexMul] <;> ring

/-- The product in the ring of the cells, on coordinates and with zero factors first: it is
cheaper for the kernel than the product of the nested quadratic algebras. -/
def cellMul (x y : CellRing) : CellRing :=
  if x = 0 ∨ y = 0 then 0 else
  ⟨cubeMul x.re y.re + cubeMul ⟨⟨-2, -1⟩, 0⟩ (cubeMul x.im y.im),
    cubeMul x.re y.im + cubeMul x.im y.re + cubeMul x.im y.im⟩

/-- `cellMul` is the product. -/
theorem cellMul_eq (x y : CellRing) : cellMul x y = x * y := by
  rw [cellMul]
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · apply QuadraticAlgebra.ext
    · simp only [cubeMul_eq, QuadraticAlgebra.re_mul]
      ring
    · simp only [cubeMul_eq, QuadraticAlgebra.im_mul]
      have h1 : (⟨⟨1, 0⟩, 0⟩ : CubeRootRing) = 1 := rfl
      simp only [h1, one_mul, mul_assoc]

/-- An element of `ℤ[θ]` in the ring of the cells. -/
def ofIndex (x : IndexRing) : CellRing :=
  ⟨⟨x, 0⟩, 0⟩

/-- The conjugation `ω ↦ -1 - ω`, `u ↦ 1 - u` on coordinates. -/
def cellConj (z : CellRing) : CellRing :=
  ⟨⟨z.re.re - z.re.im + z.im.re - z.im.im, -z.re.im - z.im.im⟩,
    ⟨z.im.im - z.im.re, z.im.im⟩⟩

/-- The embedding of `ℤ[θ]` in the real numbers, `θ = (1 + √21) / 2`. -/
noncomputable def toReal : IndexRing →+* ℝ :=
  quadraticAlgebraHom (Int.castRingHom ℝ) ((1 + Real.sqrt 21) / 2) (by
    have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 21 by norm_num)
    simp only [Int.coe_castRingHom, Int.cast_ofNat, Int.cast_one]
    linear_combination h / 4)

/-- The real value of an element of `ℤ[θ]`. -/
theorem toReal_apply (x : IndexRing) :
    toReal x = (x.re : ℝ) + x.im * ((1 + Real.sqrt 21) / 2) :=
  quadraticAlgebraHom_apply _ _ _ x

/-- The image of `θ + 2` is `(5 + √21) / 2`. -/
theorem toReal_index : toReal ⟨2, 1⟩ = (5 + Real.sqrt 21) / 2 := by
  rw [toReal_apply]
  push_cast
  ring

/-- A sufficient condition, decidable on the coordinates, for positivity in `ℤ[θ]`. -/
def IsPos (x : IndexRing) : Prop :=
  0 ≤ x.re ∧ 0 ≤ x.im ∧ 0 < x.re + x.im

/-- The condition `IsPos` is decidable. -/
instance : DecidablePred IsPos := fun x => by
  unfold IsPos
  infer_instance

/-- An element with `IsPos` has positive real value. -/
theorem toReal_pos {x : IndexRing} (h : IsPos x) : 0 < toReal x := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : (0 : ℝ) ≤ x.re := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ x.im := by exact_mod_cast h2
  have h3' : (0 : ℝ) < x.re + x.im := by exact_mod_cast h3
  have hθ : (1 : ℝ) ≤ (1 + Real.sqrt 21) / 2 := by
    have := Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 21 by norm_num)
    linarith
  rw [toReal_apply]
  nlinarith [mul_le_mul_of_nonneg_left hθ h2']

/-- The square root of `4 (θ + 2) - 1`, twice the imaginary part of `u`. -/
noncomputable def uIm : ℝ :=
  Real.sqrt (4 * toReal ⟨2, 1⟩ - 1)

/-- The square of `uIm`. -/
theorem uIm_mul_self : uIm * uIm = 4 * toReal ⟨2, 1⟩ - 1 := by
  refine Real.mul_self_sqrt ?_
  rw [toReal_index]
  have := Real.sqrt_nonneg 21
  linarith

/-- The embedding of `ℤ[θ][ω]` in the complex numbers, `ω = (-1 + √3 i) / 2`. -/
noncomputable def cubeRootHom : CubeRootRing →+* ℂ :=
  quadraticAlgebraHom (Complex.ofRealHom.comp toReal)
    ((-1 + (Real.sqrt 3 : ℝ) * Complex.I) / 2) (by
      have h : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hI := Complex.I_mul_I
      simp only [RingHom.comp_apply, toReal_apply, Complex.ofRealHom_eq_coe]
      push_cast
      linear_combination ((Real.sqrt 3 : ℂ) * Real.sqrt 3 / 4) * hI - h / 4)

/-- The embedding of the ring of the cells in the complex numbers. -/
noncomputable def toComplex : CellRing →+* ℂ :=
  quadraticAlgebraHom cubeRootHom ((1 + (uIm : ℝ) * Complex.I) / 2) (by
    have h := congrArg Complex.ofReal uIm_mul_self
    have hI := Complex.I_mul_I
    simp only [cubeRootHom, quadraticAlgebraHom_apply, RingHom.comp_apply, toReal_apply,
      Complex.ofRealHom_eq_coe, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at *
    push_cast at *
    linear_combination ((uIm : ℂ) * uIm / 4) * hI - h / 4)

/-- The complex value of an element of `ℤ[θ]` is its real value. -/
theorem toComplex_ofIndex (x : IndexRing) : toComplex (ofIndex x) = (toReal x : ℂ) := by
  simp [toComplex, cubeRootHom, ofIndex, quadraticAlgebraHom_apply]

/-- An element of `ℤ[θ]` with `IsPos` has positive complex value. -/
theorem toComplex_pos {x : IndexRing} (h : IsPos x) : 0 < toComplex (ofIndex x) := by
  rw [toComplex_ofIndex]
  exact_mod_cast toReal_pos h

/-- The conjugation on coordinates is carried to complex conjugation. -/
theorem conj_toComplex (z : CellRing) : conj (toComplex z) = toComplex (cellConj z) := by
  simp only [toComplex, cubeRootHom, cellConj, quadraticAlgebraHom_apply, RingHom.comp_apply,
    Complex.ofRealHom_eq_coe, map_add, map_sub, map_neg, map_mul, map_div₀, Complex.conj_ofReal,
    Complex.conj_I, map_one, map_ofNat]
  ring

end Izumi2221

end SmallIndexSubfactors

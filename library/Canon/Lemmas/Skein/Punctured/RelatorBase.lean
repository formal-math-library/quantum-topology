/-
The relator of the once-punctured torus at the basic pair of slopes .
-/
import Canon.Lemmas.Skein.Punctured.FillCompare
import Canon.Lemmas.Skein.Punctured.DoubleCross

/-!
# The relator at the basic pair of slopes

For the classes `x_u`, `x_v`, `x_w` of the curves of slopes `u = (1, 0)`, `v = (0, 1)` and
`w = u + ε v` of the once-punctured torus, `ε = ± 1`, the relator
`A² x_u² + A⁻² x_v² + A² x_w² - A x_u x_v x_w - 2 (A² + A⁻²)` is a unit multiple of
`∂ + A² + A⁻²`, `∂` the class of the loop round the puncture.  This is proved over a ring in
which `A² + A⁻²` is no unit, from the product `x_u x_v = A x_w + A⁻¹ x_z`, `z = u - ε v`, from
the resolution of the two crossings of `x_z x_w`, and from the filling of the puncture, under
which `x_z x_w` becomes `A² x_u² + A⁻² x_v² - 2 (A² + A⁻²)`.

## Main results

* `Skein.Punctured.exists_unit_relator_base_of_mul`: the statement, from a resolution of
  `x_z x_w`.
* `Skein.Punctured.exists_unit_relator_base`: the statement for `ε = ± 1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-! ### Computations in an arbitrary algebra -/

section Algebra

variable {R}

/-- If an algebra map `φ` sends `b` to `-d` and the product `x_z x_w` to
`a² (φ x_u)² + a'² (φ x_v)² - (2 a² + 2 a'²)`, and `x_z x_w = r + s b + y + y'`, then
`φ (y + y') = a² φ (x_u²) + a'² φ (x_v²) + (s d - r - (2 a² + 2 a'²)) φ 1`. -/
theorem map_add_eq_of_mul_eq {K K' : Type*} [Ring K] [Ring K'] [Algebra R K] [Algebra R K']
    (φ : K →ₐ[R] K') {a a' r s d : R} {xu xv xw xz b y y' : K}
    (hb : φ b = -(d • (1 : K')))
    (h2 : φ xz * φ xw =
      a ^ 2 • φ xu ^ 2 + a' ^ 2 • φ xv ^ 2 - algebraMap R K' (2 * a ^ 2 + 2 * a' ^ 2))
    (hG : xz * xw = r • (1 : K) + s • b + y + y') :
    φ (y + y') = a ^ 2 • φ (xu ^ 2) + a' ^ 2 • φ (xv ^ 2) +
      (s * d - r - (2 * a ^ 2 + 2 * a' ^ 2)) • φ 1 := by
  have h4 : φ (r • (1 : K) + s • b + y + y') =
      r • (1 : K') + s • -(d • (1 : K')) + φ (y + y') := by
    rw [add_assoc, map_add φ, map_add φ, map_smul, map_smul, map_one, hb]
  have h3 := congrArg φ hG
  rw [map_mul, h2, h4, Algebra.algebraMap_eq_smul_one] at h3
  rw [map_pow, map_pow, map_one, ← sub_eq_iff_eq_add'.2 h3]
  module

/-- If `x_u x_v = a x_w + a' x_z` with `a a' = 1` and
`x_z x_w = r + s b + a² x_u² + a'² x_v²` with `r = s (a² + a'²) - (2 a² + 2 a'²)`, then
`a² x_u² + a'² x_v² + a² x_w² - a x_u x_v x_w - (2 a² + 2 a'²) = -s (b + a² + a'²)`. -/
theorem relator_eq_neg_smul {K : Type*} [Ring K] [Algebra R K] {a a' r s : R} (ha : a * a' = 1)
    {xu xv xw xz b : K} (hP1 : xu * xv = a • xw + a' • xz)
    (hzw : xz * xw = r • (1 : K) + s • b + (a ^ 2 • xu ^ 2 + a' ^ 2 • xv ^ 2))
    (hr : s * (a ^ 2 + a' ^ 2) - r - (2 * a ^ 2 + 2 * a' ^ 2) = 0) :
    a ^ 2 • xu ^ 2 + a' ^ 2 • xv ^ 2 + a ^ 2 • xw ^ 2 - a • (xu * xv * xw) -
        algebraMap R K (2 * a ^ 2 + 2 * a' ^ 2) =
      -(s • (b + (a ^ 2 + a' ^ 2) • (1 : K))) := by
  have hr' : r = s * (a ^ 2 + a' ^ 2) - (2 * a ^ 2 + 2 * a' ^ 2) := by linear_combination -hr
  have h5 : a • (xu * xv * xw) = a ^ 2 • xw ^ 2 + xz * xw := by
    rw [hP1, add_mul, smul_mul_assoc, smul_mul_assoc, smul_add, smul_smul, smul_smul, ha,
      one_smul, ← sq, ← sq]
  rw [h5, hzw, hr', Algebra.algebraMap_eq_smul_one]
  module

end Algebra

/-! ### The relator -/

/-- The relator at the slopes `u = (1, 0)`, `v = (0, 1)`, `w = u + ε v` is a unit multiple of
`∂ + A² + A⁻²`, given the product `x_u x_v`, a resolution of the product `x_z x_w`, `z = u - ε v`,
into a multiple of the unit, a unit multiple of `∂` and two multiples of monomials, and a map to
the skein algebra of the torus which sends `∂` to `-(A² + A⁻²)`, the family `slopeBasis` to a
linearly independent family and `x_z x_w` to `A² x_u² + A⁻² x_v² - 2 (A² + A⁻²)`. -/
theorem exists_unit_relator_base_of_mul [Nontrivial R]
    (hδ : ¬ IsUnit ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) {ε : ℤ}
    {φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A}
    (hli : LinearIndependent R (fun i => φ (slopeBasis o' R A i)))
    (hpun : φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)))
    (h2 : φ (slopeClass o' R A ((1, 0) - ε • (0, 1))) *
          φ (slopeClass o' R A ((1, 0) + ε • (0, 1))) =
          (A : R) ^ 2 • φ (slopeClass o' R A (1, 0)) ^ 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • φ (slopeClass o' R A (0, 1)) ^ 2 -
            algebraMap R (SkeinAlgebra Surface.torusOrientation R A)
              (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2))
    (hP1 : slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) =
      (A : R) • slopeClass o' R A ((1, 0) + ε • (0, 1)) +
        ((A⁻¹ : Rˣ) : R) • slopeClass o' R A ((1, 0) - ε • (0, 1)))
    (hG : ∃ (n : ℕ) (r : R) (s : Rˣ) (y₃ y₄ : SkeinAlgebra o' R A),
      IsStd o' R A n y₃ ∧ IsStd o' R A n y₄ ∧
      slopeClass o' R A ((1, 0) - ε • (0, 1)) * slopeClass o' R A ((1, 0) + ε • (0, 1)) =
        r • (1 : SkeinAlgebra o' R A) + (s : R) • punctureClass o' R A + y₃ + y₄) :
    ∃ c : Rˣ,
      (A : R) ^ 2 • slopeClass o' R A (1, 0) ^ 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • slopeClass o' R A (0, 1) ^ 2 +
            (A : R) ^ 2 • slopeClass o' R A ((1, 0) + ε • (0, 1)) ^ 2 -
          (A : R) • (slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) *
            slopeClass o' R A ((1, 0) + ε • (0, 1))) -
          algebraMap R (SkeinAlgebra o' R A) (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) =
        -((c : R) • (punctureClass o' R A +
          ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : SkeinAlgebra o' R A))) := by
  obtain ⟨n, r, s, y₃, y₄, h₃, h₄, hG⟩ := hG
  -- the indices of `x_u ^ 2` and `x_v ^ 2` in the family `slopeBasis`
  let iu : Option (ℕ × Slope) := some (1, ⟨(1, 0), isCoprime_one_left, Or.inl one_pos⟩)
  let iv : Option (ℕ × Slope) := some (1, ⟨(0, 1), isCoprime_one_right, Or.inr ⟨rfl, one_pos⟩⟩)
  have hiuv : iu ≠ iv := by
    intro h
    have h' := congrArg (fun i : Option (ℕ × Slope) => i.elim (0 : ℤ) fun p => p.2.1.1) h
    simp [iu, iv] at h'
  -- the image of `y₃ + y₄` under the filling, and the comparison of coefficients
  have himg : φ (y₃ + y₄) = (A : R) ^ 2 • φ (slopeBasis o' R A iu) +
      ((A⁻¹ : Rˣ) : R) ^ 2 • φ (slopeBasis o' R A iv) +
      ((s : R) * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) - r -
        (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2)) • φ (slopeBasis o' R A none) :=
    map_add_eq_of_mul_eq φ hpun h2 hG
  obtain ⟨hc, hsum⟩ := add_eq_of_map_add_eq hδ hli hpun h₃ h₄ hiuv (by simp [iu]) (by simp [iv])
    (A.isUnit.pow 2) ((A⁻¹).isUnit.pow 2) himg
  refine ⟨s, relator_eq_neg_smul (by simp) hP1 ?_ hc⟩
  rw [hG, add_assoc, hsum]
  rfl

/-- **The relator at the basic pair of slopes.**  Over a ring in which `A² + A⁻²` is no unit,
the relator at the slopes `u = (1, 0)`, `v = (0, 1)`, `w = u + ε v`, `ε = ± 1`, is a unit
multiple of `∂ + A² + A⁻²`. -/
theorem exists_unit_relator_base [Nontrivial R]
    (hδ : ¬ IsUnit ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) {ε : ℤ}
    {φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A}
    (hε : ε = 1 ∨ ε = -1)
    (hli : LinearIndependent R (fun i => φ (slopeBasis o' R A i)))
    (hpun : φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)))
    (h2 : φ (slopeClass o' R A ((1, 0) - ε • (0, 1))) *
          φ (slopeClass o' R A ((1, 0) + ε • (0, 1))) =
          (A : R) ^ 2 • φ (slopeClass o' R A (1, 0)) ^ 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • φ (slopeClass o' R A (0, 1)) ^ 2 -
            algebraMap R (SkeinAlgebra Surface.torusOrientation R A)
              (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2))
    (hP1 : slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) =
      (A : R) • slopeClass o' R A ((1, 0) + ε • (0, 1)) +
        ((A⁻¹ : Rˣ) : R) • slopeClass o' R A ((1, 0) - ε • (0, 1))) :
    ∃ c : Rˣ,
      (A : R) ^ 2 • slopeClass o' R A (1, 0) ^ 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • slopeClass o' R A (0, 1) ^ 2 +
            (A : R) ^ 2 • slopeClass o' R A ((1, 0) + ε • (0, 1)) ^ 2 -
          (A : R) • (slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) *
            slopeClass o' R A ((1, 0) + ε • (0, 1))) -
          algebraMap R (SkeinAlgebra o' R A) (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) =
        -((c : R) • (punctureClass o' R A +
          ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : SkeinAlgebra o' R A))) := by
  refine exists_unit_relator_base_of_mul o' R A hδ hli hpun h2 hP1 ?_
  rcases hε with rfl | rfl
  · have e₁ : ((1, 0) : ℤ × ℤ) - (1 : ℤ) • ((0, 1) : ℤ × ℤ) = (1, -1) := by simp
    have e₂ : ((1, 0) : ℤ × ℤ) + (1 : ℤ) • ((0, 1) : ℤ × ℤ) = (1, 1) := by simp
    rw [e₁, e₂]
    exact exists_isStd_slopeClass_mul_slopeClass_two o' R A
  · have e₁ : ((1, 0) : ℤ × ℤ) - (-1 : ℤ) • ((0, 1) : ℤ × ℤ) = (1, 1) := by simp
    have e₂ : ((1, 0) : ℤ × ℤ) + (-1 : ℤ) • ((0, 1) : ℤ × ℤ) = (1, -1) := by simp
    rw [e₁, e₂]
    exact exists_isStd_slopeClass_mul_slopeClass_two' o' R A

end Skein.Punctured

/-
The products of the classes of the curves of the once-punctured torus which cross once, and the
relator of the filling of the puncture.
-/
import Canon.Lemmas.Skein.Punctured.FillRelations
import Canon.Lemmas.Skein.Punctured.ProductBase
import Canon.Lemmas.Skein.Punctured.RelatorBase
import Canon.Lemmas.Skein.AlgebraBaseChange
import Canon.Lemmas.Skein.Punctured.ClassifyIsotopy

/-!
# Products of curves crossing once in the once-punctured torus

In the skein algebra of the once-punctured torus the classes `x_u` of the curves of slopes `u`
satisfy, for `det (u, v) = 1` and a sign `ε` fixed by the orientation,
`x_u x_v = A x_(u + ε v) + A⁻¹ x_(u - ε v)`, and the relator
`A² x_u² + A⁻² x_v² + A² x_(u + ε v)² - A x_u x_v x_(u + ε v) - 2 A² - 2 A⁻²` is a unit multiple
of `∂ + A² + A⁻²`, where `∂` is the class of the loop round the puncture.

Both relations are proved for the pair `(1, 0)`, `(0, 1)` over the ring of integral Laurent
polynomials, where `A² + A⁻²` is not a unit; the automorphisms of the skein algebra induced by
the integer matrices of determinant `1` carry them to every pair, and the change of coefficients
carries them to every ring.

## Main results

* `Skein.Punctured.linAlgEquiv_punctureClass`: the automorphisms induced by the integer matrices
  of determinant `1` fix the class of the loop round the puncture.
* `Skein.Punctured.exists_sign_unit_slopeClass_relations`: the two relations.
-/

open scoped Manifold ContDiff LaurentPolynomial

open LaurentPolynomial

noncomputable section

namespace Skein.Punctured

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The automorphism of the skein algebra induced by an integer matrix of determinant `1` fixes
the class of the loop round the puncture: the image of the loop is a simple closed curve which
is not contractible and whose lift closes up. -/
theorem linAlgEquiv_punctureClass {a b c d : ℤ} (h : a * d - b * c = 1) :
    linAlgEquiv o' R A h (punctureClass o' R A) = punctureClass o' R A := by
  have hl := isPLoop_punctureLoop
  have hl' : IsPLoop (fun s => Torus.linLift a b c d (punctureLoop s)) 0 := by
    have h2 := hl.linLift h
    have h0 : ((a * (0 : ℤ × ℤ).1 + b * (0 : ℤ × ℤ).2, c * (0 : ℤ × ℤ).1 + d * (0 : ℤ × ℤ).2) :
        ℤ × ℤ) = 0 := by
      simp
    rwa [h0] at h2
  rw [punctureClass, linAlgEquiv_pClass_single o' R A h hl]
  refine hl'.pClass_eq_punctureClass o' R A fun hcon => ?_
  have hρ0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hρ1 : 1 / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hess : ¬ Surface.IsContractibleCurve (Set.range fun s => proj (punctureLoop s)) :=
    not_isContractibleCurve_circleLoop hρ0 hρ1
  refine hess ((Surface.isContractibleCurve_image_homeomorph (linDiffeomorph h).toHomeomorph
    _).1 ?_)
  have himg : (linDiffeomorph h).toHomeomorph '' (Set.range fun s => proj (punctureLoop s)) =
      Set.range fun s => proj (Torus.linLift a b c d (punctureLoop s)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun s => linDiffeomorph_proj h (hl.2.2.2.1 s))
  rw [himg]
  exact hcon

/-- The two relations for the pair `(1, 0)`, `(0, 1)` give them for every pair of determinant
`1`, through the automorphisms of the skein algebra induced by the integer matrices of
determinant `1`. -/
theorem relations_of_base {ε : ℤ} {c : Rˣ}
    (hP1 : slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) =
      (A : R) • slopeClass o' R A ((1, 0) + ε • (0, 1)) +
        ((A⁻¹ : Rˣ) : R) • slopeClass o' R A ((1, 0) - ε • (0, 1)))
    (hP2 : (A : R) ^ 2 • slopeClass o' R A (1, 0) ^ 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • slopeClass o' R A (0, 1) ^ 2 +
            (A : R) ^ 2 • slopeClass o' R A ((1, 0) + ε • (0, 1)) ^ 2 -
          (A : R) • (slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) *
            slopeClass o' R A ((1, 0) + ε • (0, 1))) -
          algebraMap R (SkeinAlgebra o' R A) (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) =
        -((c : R) • (punctureClass o' R A +
          ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : SkeinAlgebra o' R A)))) :
    (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        slopeClass o' R A u * slopeClass o' R A v =
          (A : R) • slopeClass o' R A (u + ε • v) +
            ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (u - ε • v)) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        (A : R) ^ 2 • slopeClass o' R A u ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 • slopeClass o' R A v ^ 2 +
              (A : R) ^ 2 • slopeClass o' R A (u + ε • v) ^ 2 -
            (A : R) •
              (slopeClass o' R A u * slopeClass o' R A v * slopeClass o' R A (u + ε • v)) -
            algebraMap R (SkeinAlgebra o' R A) (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) =
          -((c : R) • (punctureClass o' R A +
            ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : SkeinAlgebra o' R A))) := by
  -- the automorphism of the pair `(u, v)` and its values on the four classes
  have key : ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
      ∃ Φ : SkeinAlgebra o' R A ≃ₐ[R] SkeinAlgebra o' R A,
        Φ (slopeClass o' R A (1, 0)) = slopeClass o' R A u ∧
        Φ (slopeClass o' R A (0, 1)) = slopeClass o' R A v ∧
        Φ (slopeClass o' R A ((1, 0) + ε • (0, 1))) = slopeClass o' R A (u + ε • v) ∧
        Φ (slopeClass o' R A ((1, 0) - ε • (0, 1))) = slopeClass o' R A (u - ε • v) ∧
        Φ (punctureClass o' R A) = punctureClass o' R A := by
    intro u v huv
    have h : u.1 * v.2 - v.1 * u.2 = 1 := by linarith
    have hval : ∀ w : ℤ × ℤ, IsCoprime w.1 w.2 →
        linAlgEquiv o' R A h (slopeClass o' R A w) = slopeClass o' R A (w.1 • u + w.2 • v) := by
      intro w hw
      rw [linAlgEquiv_slopeClass o' R A h hw]
      congr 1
      ext <;> simp [mul_comm]
    refine ⟨linAlgEquiv o' R A h, ?_, ?_, ?_, ?_, linAlgEquiv_punctureClass o' R A h⟩
    · rw [hval (1, 0) isCoprime_one_left]
      congr 1
      ext <;> simp
    · rw [hval (0, 1) isCoprime_one_right]
      congr 1
      ext <;> simp
    · have e1 : ((1 : ℤ), (0 : ℤ)) + ε • ((0 : ℤ), (1 : ℤ)) = (1, ε) := by
        ext <;> simp
      rw [e1, hval (1, ε) isCoprime_one_left]
      congr 1
      ext <;> simp
    · have e1 : ((1 : ℤ), (0 : ℤ)) - ε • ((0 : ℤ), (1 : ℤ)) = (1, -ε) := by
        ext <;> simp
      rw [e1, hval (1, -ε) isCoprime_one_left]
      congr 1
      ext <;> simp [sub_eq_add_neg]
  refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
  · obtain ⟨Φ, h1, h2, h3, h4, -⟩ := key u v huv
    have h := congrArg Φ hP1
    rwa [map_mul, map_add, map_smul, map_smul, h1, h2, h3, h4] at h
  · obtain ⟨Φ, h1, h2, h3, -, h5⟩ := key u v huv
    obtain ⟨r, hr⟩ : ∃ r : R, r = 2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2 := ⟨_, rfl⟩
    rw [← hr] at hP2 ⊢
    have h := congrArg Φ hP2
    simp only [map_sub, map_add, map_smul, map_pow, map_mul, map_neg, map_one,
      AlgEquiv.commutes, h1, h2, h3, h5] at h
    exact h

/-- The two relations are carried along a change of coefficients. -/
theorem relations_map (R' : Type*) [CommRing R'] [Algebra R R'] {ε : ℤ} {c : Rˣ}
    (hP1 : ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        slopeClass o' R A u * slopeClass o' R A v =
          (A : R) • slopeClass o' R A (u + ε • v) +
            ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (u - ε • v))
    (hP2 : ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        (A : R) ^ 2 • slopeClass o' R A u ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 • slopeClass o' R A v ^ 2 +
              (A : R) ^ 2 • slopeClass o' R A (u + ε • v) ^ 2 -
            (A : R) •
              (slopeClass o' R A u * slopeClass o' R A v * slopeClass o' R A (u + ε • v)) -
            algebraMap R (SkeinAlgebra o' R A) (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) =
          -((c : R) • (punctureClass o' R A +
            ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : SkeinAlgebra o' R A)))) :
    ∃ c' : R'ˣ,
      (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) u *
            slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) v =
          ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') •
              slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) (u + ε • v) +
            (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') •
              slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) (u - ε • v)) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 2 •
                slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) u ^ 2 +
              (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') ^ 2 •
                slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) v ^ 2 +
              ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 2 •
                slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) (u + ε • v) ^ 2 -
            ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') •
              (slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) u *
                slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) v *
                slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) (u + ε • v)) -
            algebraMap R' (SkeinAlgebra o' R' (Units.map (algebraMap R R' : R →* R') A))
              (2 * ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 2 +
                2 * (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') ^ 2) =
          -((c' : R') • (punctureClass o' R' (Units.map (algebraMap R R' : R →* R') A) +
            (((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 2 +
              (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') ^ 2) •
              (1 : SkeinAlgebra o' R' (Units.map (algebraMap R R' : R →* R') A)))) := by
  have hslope : ∀ u : ℤ × ℤ, SkeinAlgebra.coeffHom o' R A R' (slopeClass o' R A u) =
      slopeClass o' R' (Units.map (algebraMap R R' : R →* R') A) u := fun u =>
    SkeinAlgebra.coeffHom_curveClass o' R A R' _
  have hpun : SkeinAlgebra.coeffHom o' R A R' (punctureClass o' R A) =
      punctureClass o' R' (Units.map (algebraMap R R' : R →* R') A) :=
    SkeinAlgebra.coeffHom_curveClass o' R A R' _
  have hA : algebraMap R R' (A : R) = ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') :=
    rfl
  have hAinv : algebraMap R R' ((A⁻¹ : Rˣ) : R) =
      (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') := by
    rw [← map_inv]
    rfl
  have halg : ∀ r : R, SkeinAlgebra.coeffHom o' R A R' (algebraMap R (SkeinAlgebra o' R A) r) =
      algebraMap R' (SkeinAlgebra o' R' (Units.map (algebraMap R R' : R →* R') A))
        (algebraMap R R' r) := fun r =>
    congrArg (fun f : R →+* SkeinAlgebra o' R' (Units.map (algebraMap R R' : R →* R') A) => f r)
      (SkeinAlgebra.coeffHom_comp_algebraMap o' R A R')
  refine ⟨Units.map (algebraMap R R' : R →* R') c, fun u v huv => ?_, fun u v huv => ?_⟩
  · have h := congrArg (SkeinAlgebra.coeffHom o' R A R') (hP1 u v huv)
    rwa [map_mul, map_add, SkeinAlgebra.coeffHom_smul, SkeinAlgebra.coeffHom_smul, hslope,
      hslope, hslope, hslope, hA, hAinv] at h
  · have h0 := hP2 u v huv
    obtain ⟨r, hr⟩ : ∃ r : R, r = 2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2 := ⟨_, rfl⟩
    have hr' : algebraMap R R' r =
        2 * ((Units.map (algebraMap R R' : R →* R') A : R'ˣ) : R') ^ 2 +
          2 * (((Units.map (algebraMap R R' : R →* R') A)⁻¹ : R'ˣ) : R') ^ 2 := by
      rw [hr, map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat, hA, hAinv]
    rw [← hr] at h0
    have h := congrArg (SkeinAlgebra.coeffHom o' R A R') h0
    simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_one, SkeinAlgebra.coeffHom_smul,
      hslope, hpun, halg, hA, hAinv] at h
    rw [hr'] at h
    exact h

/-- In the ring of integral Laurent polynomials `T² + T⁻²` is not a unit: the evaluation at `1`
sends it to `2`. -/
theorem not_isUnit_laurent_sq_add_sq :
    ¬ IsUnit ((((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
      ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) := by
  intro h
  have e1 : LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)
      (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := by
    rw [IsUnit.unit_spec, eval₂_T]
    simp
  have e2 : LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)
      ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := by
    have h3 : LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)
          (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rwa [e1, mul_one] at h3
  have h' := h.map (LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (1 : ℤˣ))
  rw [map_add, map_pow, map_pow, e1, e2] at h'
  rcases Int.isUnit_iff.1 h' with h4 | h4 <;> norm_num at h4

/-- The two relations over the ring of integral Laurent polynomials, at the parameter `T`. -/
theorem exists_sign_unit_slopeClass_relations_laurent :
    ∃ (ε : ℤ) (c : ℤ[T;T⁻¹]ˣ), (ε = 1 ∨ ε = -1) ∧
      (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit u *
            slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit v =
          (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
              slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u + ε • v) +
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
              slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u - ε • v)) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 •
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit u ^ 2 +
              ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 •
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit v ^ 2 +
              (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 •
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u + ε • v) ^ 2 -
            (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
              (slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit u *
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit v *
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u + ε • v)) -
            algebraMap ℤ[T;T⁻¹] (SkeinAlgebra o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit)
              (2 * (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
                2 * ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) =
          -((c : ℤ[T;T⁻¹]) • (punctureClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit +
            ((((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
              ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) •
              (1 : SkeinAlgebra o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit))) := by
  obtain ⟨ε, φ, hε, hli, hpun, h1, h2⟩ :=
    exists_algHom_torus_relations o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
  have hP1 := slopeClass_mul_slopeClass_base o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
    not_isUnit_laurent_sq_add_sq hε hli hpun (h1 (1, 0) (0, 1) (by norm_num))
  obtain ⟨c, hc⟩ := exists_unit_relator_base o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
    not_isUnit_laurent_sq_add_sq hε hli hpun (h2 (1, 0) (0, 1) (by norm_num)) hP1
  exact ⟨ε, c, hε, relations_of_base o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit hP1 hc⟩

/-- **Products of curves crossing once, and the relator.**  In the skein algebra of the
once-punctured torus there are a sign `ε`, fixed by the orientation, and a unit `c` such that for
all `u`, `v` with `det (u, v) = 1` the classes `x_u`, `x_v` of the curves of slopes `u`, `v`
satisfy `x_u x_v = A x_(u + ε v) + A⁻¹ x_(u - ε v)` and
`A² x_u² + A⁻² x_v² + A² x_(u + ε v)² - A x_u x_v x_(u + ε v) - 2 A² - 2 A⁻² =
  -c (∂ + A² + A⁻²)`, where `∂` is the class of the loop round the puncture. -/
theorem exists_sign_unit_slopeClass_relations :
    ∃ (ε : ℤ) (c : Rˣ), (ε = 1 ∨ ε = -1) ∧
      (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        slopeClass o' R A u * slopeClass o' R A v =
          (A : R) • slopeClass o' R A (u + ε • v) +
            ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (u - ε • v)) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        (A : R) ^ 2 • slopeClass o' R A u ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 • slopeClass o' R A v ^ 2 +
              (A : R) ^ 2 • slopeClass o' R A (u + ε • v) ^ 2 -
            (A : R) •
              (slopeClass o' R A u * slopeClass o' R A v * slopeClass o' R A (u + ε • v)) -
            algebraMap R (SkeinAlgebra o' R A) (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) =
          -((c : R) • (punctureClass o' R A +
            ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : SkeinAlgebra o' R A))) := by
  let _ : Algebra ℤ[T;T⁻¹] R := (LaurentPolynomial.eval₂ (Int.castRingHom R) A).toAlgebra
  have hA : Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit = A := by
    apply Units.ext
    rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, RingHom.algebraMap_toAlgebra,
      eval₂_T, zpow_one]
  obtain ⟨ε, c, hε, h1, h2⟩ := exists_sign_unit_slopeClass_relations_laurent o'
  obtain ⟨c', h1', h2'⟩ := relations_map o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit R h1 h2
  rw [hA] at h1' h2'
  exact ⟨ε, c', hε, h1', h2'⟩

end Skein.Punctured

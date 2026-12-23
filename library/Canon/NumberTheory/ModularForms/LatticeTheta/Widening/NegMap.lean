import Canon.NumberTheory.ModularForms.LatticeTheta
import Mathlib.Algebra.Field.ZMod

open Polynomial

noncomputable section

namespace LatticeThetaWidening.NegMap

open WeierstrassCurve.Affine.CoordinateRing

/-- The curve `y² + xy + y = x³` over `ZMod 2` (`a₁ = a₃ = 1`, `a₂ = a₄ = a₆ = 0`).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), (4.5) (p. 290), pdf p. 8.
Catalogue: ht-def-inversion-involution-of-the-group-law-on-a-weierstrass-curve. -/
def curve : WeierstrassCurve.Affine (ZMod 2) :=
  (⟨1, 0, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)).toAffine

/-- Fact (1), evaluated: on `curve` over `ZMod 2`, `τ(y) = y + x + 1`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), (5.7) (p. 293), pdf p. 11.
Catalogue: ht-def-inversion-involution-of-the-group-law-on-a-weierstrass-curve. -/
theorem negMap_curve_root :
    negMap curve (AdjoinRoot.root curve.polynomial) =
      AdjoinRoot.root curve.polynomial + AdjoinRoot.of curve.polynomial (X + 1) := by
  have h2 : (2 : curve.CoordinateRing) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) curve.CoordinateRing) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have hτ : negMap curve (AdjoinRoot.root curve.polynomial) =
      -AdjoinRoot.root curve.polynomial -
        AdjoinRoot.of curve.polynomial (C curve.a₁ * X + C curve.a₃) := by
    simp [negMap, WeierstrassCurve.Affine.negPolynomial]
  have ha : C curve.a₁ * X + C curve.a₃ = (X + 1 : (ZMod 2)[X]) := by
    rw [show curve.a₁ = 1 from rfl, show curve.a₃ = 1 from rfl, map_one, one_mul]
  rw [hτ, ha]
  linear_combination
    (-AdjoinRoot.root curve.polynomial - AdjoinRoot.of curve.polynomial (X + 1)) * h2

/-- Fact (1), non-degenerate: on `curve` the involution moves `y`, `τ(y) ≠ y`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), (5.7) (p. 293), pdf p. 11.
Catalogue: ht-def-inversion-involution-of-the-group-law-on-a-weierstrass-curve. -/
theorem negMap_curve_root_ne :
    negMap curve (AdjoinRoot.root curve.polynomial) ≠ AdjoinRoot.root curve.polynomial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [negMap_curve_root]
  intro h
  have h0 : AdjoinRoot.of curve.polynomial (X + 1) = AdjoinRoot.of curve.polynomial 0 := by
    rw [map_zero]
    exact add_eq_left.mp h
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero
    (f := curve.polynomial) (by rw [WeierstrassCurve.Affine.degree_polynomial]; decide)
  have hX : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
    simpa using (monic_X_add_C (1 : ZMod 2)).ne_zero
  exact hX (hinj h0)

/-- Fact (2), at the same instance: the base ring `ZMod 2` of `curve` is not isomorphic to the
source's ring `A = ℤ[a₁, a₂, a₃, a₄, a₆]`, since `2 = 0` in `ZMod 2` and `2 ≠ 0` in `A`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §4.1 (p. 290), pdf p. 8.
Catalogue: ht-def-inversion-involution-of-the-group-law-on-a-weierstrass-curve. -/
theorem not_nonempty_ringEquiv_zmod_two :
    ¬ Nonempty (ZMod 2 ≃+* MvPolynomial (Fin 5) ℤ) := by
  rintro ⟨e⟩
  have h : (2 : MvPolynomial (Fin 5) ℤ) = 0 := by
    rw [← map_ofNat e 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have h' := congrArg (MvPolynomial.eval (fun _ : Fin 5 => (0 : ℤ))) h
  rw [map_ofNat, map_zero] at h'
  exact absurd h' (by norm_num)

/-- The printed case given back: on the curve (4.5) over `A = ℤ[a₁, a₂, a₃, a₄, a₆]`, with the
variables as coefficients, `τ(y) = −y − a₁x − a₃`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), (5.7) (p. 293), pdf p. 11.
Catalogue: ht-def-inversion-involution-of-the-group-law-on-a-weierstrass-curve. -/
theorem negMap_universal_root :
    let W : WeierstrassCurve.Affine (MvPolynomial (Fin 5) ℤ) :=
      (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3,
        MvPolynomial.X 4⟩ : WeierstrassCurve (MvPolynomial (Fin 5) ℤ)).toAffine
    negMap W (AdjoinRoot.root W.polynomial) = -AdjoinRoot.root W.polynomial -
      AdjoinRoot.of W.polynomial (C (MvPolynomial.X 0) * X + C (MvPolynomial.X 2)) := by
  intro W
  simp [negMap, WeierstrassCurve.Affine.negPolynomial, W]

end LatticeThetaWidening.NegMap

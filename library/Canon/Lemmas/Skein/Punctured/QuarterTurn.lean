/-
The quarter turn of the plane acts on the skein algebra of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Shear

/-!
# The quarter turn of the plane and the skein algebra of the once-punctured torus

The quarter turn `(x, y) ↦ (-y, x)` of the plane has an integer matrix of determinant `1`, so it
induces an automorphism of the skein algebra of the once-punctured torus
(`Skein.Punctured.linAlgEquiv`).  It carries the circle round the origin onto itself, so the
automorphism fixes the class of the loop round the puncture, and it carries the class of the
curve of slope `(p, q)` to the class of the curve of slope `(-q, p)`.  Hence it carries multiples
of monomials to multiples of monomials, and it exchanges the two products of the classes of the
curves of slopes `(1, -1)` and `(1, 1)`.

## Main results

* `Skein.Punctured.linAlgEquiv_quarter_punctureClass`: the automorphism of the quarter turn
  fixes the class of the loop round the puncture.
* `Skein.Punctured.isStd_linAlgEquiv`: an automorphism of an integer matrix which fixes that
  class keeps the multiples of monomials.
* `Skein.Punctured.exists_isStd_slopeClass_mul_slopeClass_two'_of`: an expansion of the product
  `x_(1,-1) x_(1,1)` gives one of the product `x_(1,1) x_(1,-1)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The quarter turn `(x, y) ↦ (-y, x)` carries the circle round the origin onto itself,
advancing the parameter by a quarter of a turn. -/
theorem linLift_quarter_punctureLoop (s : ℝ) :
    Torus.linLift 0 (-1) 1 0 (punctureLoop s) = punctureLoop (s + 1 / 4) := by
  have e : 2 * Real.pi * (s + 1 / 4) = 2 * Real.pi * s + Real.pi / 2 := by ring
  rw [Torus.linLift_apply, punctureLoop, punctureLoop, e, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  ext <;> simp

/-- A plane curve and the same curve with a shifted parameter cover the same subset of the
punctured torus. -/
theorem pSet_single_comp_add (c : ℝ → ℝ × ℝ) (t : ℝ) :
    pSet ![fun s => c (s + t)] = pSet ![c] := by
  unfold pSet
  refine iUnion_congr fun i => ?_
  rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
  exact (Equiv.addRight t).surjective.range_comp fun s => proj (c s)

/-- The automorphism of the skein algebra induced by the quarter turn fixes the class of the
loop round the puncture: the circle round the origin is carried onto itself. -/
theorem linAlgEquiv_quarter_punctureClass (h : (0 : ℤ) * 0 - -1 * 1 = 1) :
    linAlgEquiv o' R A h (punctureClass o' R A) = punctureClass o' R A := by
  rw [punctureClass, linAlgEquiv_pClass_single o' R A h isPLoop_punctureLoop,
    funext linLift_quarter_punctureLoop, pClass, pClass, pSet_single_comp_add]

/-- An automorphism of the skein algebra induced by an integer matrix of determinant `1` which
fixes the class of the loop round the puncture carries a multiple of a monomial
`∂ ^ m * x_u ^ c` to a multiple of the monomial with the image slope. -/
theorem isStd_linAlgEquiv {a b c d : ℤ} (h : a * d - b * c = 1)
    (hd : linAlgEquiv o' R A h (punctureClass o' R A) = punctureClass o' R A) {n : ℕ}
    {y : SkeinAlgebra o' R A} (hy : IsStd o' R A n y) :
    IsStd o' R A n (linAlgEquiv o' R A h y) := by
  obtain ⟨r, m, k, u, hmk, hu, rfl⟩ := hy
  refine ⟨r, m, k, (a * u.1 + b * u.2, c * u.1 + d * u.2), hmk, isCoprime_linLift h hu, ?_⟩
  rw [map_smul, map_mul, map_pow, map_pow, hd, linAlgEquiv_slopeClass o' R A h hu]

/-- The automorphism of the quarter turn carries the class of the curve of slope `(1, -1)` to
the class of the curve of slope `(1, 1)`. -/
theorem linAlgEquiv_quarter_slopeClass_one_neg_one (h : (0 : ℤ) * 0 - -1 * 1 = 1) :
    linAlgEquiv o' R A h (slopeClass o' R A (1, -1)) = slopeClass o' R A (1, 1) := by
  rw [linAlgEquiv_slopeClass o' R A h (w := (1, -1)) isCoprime_one_left]
  norm_num

/-- The automorphism of the quarter turn carries the class of the curve of slope `(1, 1)` to
the class of the curve of slope `(1, -1)`: the slopes `(-1, 1)` and `(1, -1)` are opposite. -/
theorem linAlgEquiv_quarter_slopeClass_one_one (h : (0 : ℤ) * 0 - -1 * 1 = 1) :
    linAlgEquiv o' R A h (slopeClass o' R A (1, 1)) = slopeClass o' R A (1, -1) := by
  rw [linAlgEquiv_slopeClass o' R A h (w := (1, 1)) isCoprime_one_left,
    ← slopeClass_neg o' R A (u := (1, -1)) isCoprime_one_left]
  norm_num

/-- **The quarter turn exchanges the two products.**  If the product `x_(1,-1) x_(1,1)` of the
classes of the curves of slopes `(1, -1)` and `(1, 1)` is a multiple of the unit plus a unit
multiple of the class of the loop round the puncture plus two multiples of monomials, then so
is the product `x_(1,1) x_(1,-1)` in the other order, with the same scalars: apply the
automorphism of the quarter turn. -/
theorem exists_isStd_slopeClass_mul_slopeClass_two'_of
    (hG : ∃ (n : ℕ) (r : R) (s : Rˣ) (y₃ y₄ : SkeinAlgebra o' R A),
      IsStd o' R A n y₃ ∧ IsStd o' R A n y₄ ∧
      slopeClass o' R A (1, -1) * slopeClass o' R A (1, 1) =
        r • (1 : SkeinAlgebra o' R A) + (s : R) • punctureClass o' R A + y₃ + y₄) :
    ∃ (n : ℕ) (r : R) (s : Rˣ) (y₃ y₄ : SkeinAlgebra o' R A),
      IsStd o' R A n y₃ ∧ IsStd o' R A n y₄ ∧
      slopeClass o' R A (1, 1) * slopeClass o' R A (1, -1) =
        r • (1 : SkeinAlgebra o' R A) + (s : R) • punctureClass o' R A + y₃ + y₄ := by
  obtain ⟨n, r, s, y₃, y₄, h₃, h₄, heq⟩ := hG
  have h : (0 : ℤ) * 0 - -1 * 1 = 1 := by norm_num
  have hd := linAlgEquiv_quarter_punctureClass o' R A h
  refine ⟨n, r, s, linAlgEquiv o' R A h y₃, linAlgEquiv o' R A h y₄,
    isStd_linAlgEquiv o' R A h hd h₃, isStd_linAlgEquiv o' R A h hd h₄, ?_⟩
  have key := congrArg (linAlgEquiv o' R A h) heq
  rwa [map_mul, linAlgEquiv_quarter_slopeClass_one_neg_one, linAlgEquiv_quarter_slopeClass_one_one,
    map_add, map_add, map_add, map_smul, map_smul, map_one, hd] at key

end Skein.Punctured

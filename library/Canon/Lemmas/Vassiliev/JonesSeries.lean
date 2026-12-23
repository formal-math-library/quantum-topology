import Canon.Knot.JonesPolynomial
import Canon.Lemmas.Vassiliev.JonesExpansion
import Canon.Lemmas.ColoredJones.JonesPolynomial
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.LinkPoly.JonesSkein

/-!
# The Jones polynomial of a knot from a braid word, and its expansion at `t = e^{c h}`

The Jones polynomial `Knot.Link.jonesPolynomial` of a knot of `ℝ³` is read off a diagram, and is
a Laurent polynomial in `t^{1/2}`. For a knot presented by a braid word it is the coloured Jones
polynomial of the word for the colour `2`, a Laurent polynomial in `T`, at `t^{1/2} = T²`. This
gives the expansion of the Jones polynomial into a power series: for the unknot and for the
right-handed trefoil, with the polynomial `t + t³ - t⁴`.

## Main statements

* `Knot.Link.eval₂_jonesPolynomial_of_isClosure`: the Jones polynomial of a closure of the braid
  of a word, at `t^{1/2} = T⁻²`, is the polynomial of the word for the colour `2` at `T⁻¹`.
* `Knot.Link.expExpansion_jonesPolynomial_of_isClosure`: the expansion of the Jones polynomial at
  `t^{1/2} = e^{c h}` is the expansion of the polynomial of the word at `T = e^{c h / 2}`.
* `Knot.Link.coeff_expExpansion_jonesPolynomial_unknot`,
  `Knot.Link.coeff_expExpansion_jonesPolynomial_rightTrefoil`: the coefficients for the unknot
  and for the right-handed trefoil.
-/

open scoped Manifold

open LaurentPolynomial PowerSeries

namespace Knot.Link

/-- The Jones polynomial of a knot that is a closure of the braid of the word `w`, with the value
`T⁻²` for its variable `t^{1/2}`, is the normalised coloured Jones polynomial of `w` for the
colour `2` with `T⁻¹` in place of `T`. -/
theorem eval₂_jonesPolynomial_of_isClosure
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-2)).unit K.jonesPolynomial =
      invert (ColoredJones.normalized 2 m w) := by
  have hm : 1 ≤ m := ColoredJones.one_le_of_isClosure h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨w₂, hw₂, hD⟩ := h.exists_isDiagramOf
  have hP := (Diagram.PD.exists_isDiagramOf_link K).choose_spec.choose_spec
  have hc : (Braid.closureDiagram w₂).numComponentsB = 1 := hD.numComponents_eq
  have h1 : ColoredJones.normalized 2 (n + 1) w =
      LinkPoly.jonesAt ColoredJones.v (Braid.closureDiagram w₂) (Braid.closureOrientation w₂) := by
    rw [← ColoredJones.normalized_congr 2 (n + 1) hw₂, ColoredJones.normalized_two_eq_jonesAt]
    have h2 := LinkPoly.jonesSum_neg ColoredJones.v (Braid.isPlanar_closureDiagram w₂) (by omega)
      (Braid.closureOrientation w₂)
    rw [hc, Nat.sub_self, pow_zero, one_mul] at h2
    exact h2
  have hunit : Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-2)).unit :
      ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit = ColoredJones.v⁻¹ := by
    ext1
    have e3 : (T 1 : ℤ[T;T⁻¹]) = T ((1 : ℕ) : ℤ) := by rw [Nat.cast_one]
    rw [Units.coe_map]
    show eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-2)).unit (T 1) = T (-2)
    rw [e3, eval₂_T_n, IsUnit.unit_spec, pow_one]
  have hinv : ∀ (P : Diagram.PD) (o : P.Orientation),
      invert (LinkPoly.jonesAt ColoredJones.v P o) = LinkPoly.jonesAt ColoredJones.v⁻¹ P o := by
    intro P o
    have h2 := LinkPoly.map_jonesAt ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) :
      ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) ColoredJones.v P o
    rw [ColoredJones.units_map_invert_v] at h2
    exact h2
  rw [h1, LinkPoly.jonesAt_eq_of_isDiagramOf ColoredJones.v hD hP, hinv, jonesPolynomial,
    LinkPoly.jones, LinkPoly.map_jonesAt, hunit]

/-- The expansion at `t^{1/2} = e^{c h}` of the Jones polynomial of a knot that is a closure of
the braid of the word `w` is the expansion at `T = e^{c h / 2}` of the normalised coloured Jones
polynomial of `w` for the colour `2`. -/
theorem expExpansion_jonesPolynomial_of_isClosure
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (c : ℚ) :
    expExpansion c K.jonesPolynomial = expExpansion (c / 2) (ColoredJones.normalized 2 m w) := by
  have h1 := congrArg (expExpansion (-(c / 2))) (eval₂_jonesPolynomial_of_isClosure h)
  rw [expExpansion_eval₂_T, expExpansion_invert_eq, neg_neg] at h1
  rw [← h1]
  congr 2
  push_cast
  ring

/-- The Jones polynomial of the unknot is `1`: its expansion has the constant term `1` and no
other term. -/
theorem coeff_expExpansion_jonesPolynomial_unknot (c : ℚ) (n : ℕ) :
    coeff n (expExpansion c unknot.jonesPolynomial) = if n = 0 then 1 else 0 := by
  rw [expExpansion_jonesPolynomial_of_isClosure ColoredJones.isClosure_mk_nil_unknot,
    ColoredJones.normalized_one_nil 2 one_le_two, map_one, coeff_one]

/-- The coefficients of the expansion at `t^{1/2} = e^{c h}` of the Jones polynomial
`t + t³ - t⁴` of the right-handed trefoil. -/
theorem coeff_expExpansion_jonesPolynomial_rightTrefoil (c : ℚ) (n : ℕ) :
    coeff n (expExpansion c rightTrefoil.jonesPolynomial) =
      ((2 * c) ^ n + (6 * c) ^ n - (8 * c) ^ n) / (n.factorial : ℚ) := by
  rw [expExpansion_jonesPolynomial_of_isClosure ColoredJones.isClosure_mk_cube_rightTrefoil,
    ColoredJones.normalized_two_rightTrefoil]
  simp only [map_add, map_sub, expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  push_cast
  ring

end Knot.Link

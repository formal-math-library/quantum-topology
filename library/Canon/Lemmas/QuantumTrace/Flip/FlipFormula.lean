import Canon.Skein.ChekhovFock.HiattFlip
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.QuantumTorus.DilogRatioProduct
import Canon.Lemmas.QuantumTrace.GluingHom

/-!
# The flip formula on Laurent polynomials

Let `side` label the sides of finitely many triangles and let the faces `f₁`, `f₂` be glued
along the edge `i = side f₁ k₁ = side f₂ k₂`, with the sides `i, a, b` and `i, c, d` read
counterclockwise.  Hiatt's coordinate change for the exchange of the diagonal `i` is given on
the balanced monomials of the labelling after the exchange by one closed formula
(`Skein.ChekhovFock.IsHiattFlip`).  This file extends that formula linearly to all Laurent
polynomials in the edge variables and proves the algebra needed to compare the quantum traces of
Bonahon and Wong before and after a diagonal exchange.

## Main definitions

* `Skein.ChekhovFock.flipValue ω side f₁ k₁ f₂ k₂ k`: the value of the formula on the monomial
  with exponent `k`.
* `Skein.ChekhovFock.flipFormula ω side side' f₁ k₁ f₂ k₂`: the linear map from the Chekhov–Fock
  algebra of a labelling `side'` on the same edges to the skew field of fractions of the
  Chekhov–Fock algebra of `side` that sends every monomial to the value of the formula.

## Main statements

* `Skein.ChekhovFock.IsHiattFlip.coe_apply_eq_flipFormula`: Hiatt's coordinate change sends a
  balanced Laurent polynomial, read as a fraction, to its image under the flip formula; so the
  flip formula is multiplicative on balanced Laurent polynomials
  (`Skein.ChekhovFock.IsHiattFlip.flipFormula_mul`).
* `Surface.IdealTriangulation.SelfGluing.map_flipFormula`: the flip formula commutes with the
  embeddings of Chekhov–Fock algebras induced by a self-gluing that does not glue the diagonal.
* `Skein.ChekhovFock.flipFormula_monomial_of_eq_zero`: the flip formula fixes the monomials that
  do not involve the five edges of the square.
* `Skein.ChekhovFock.flipFormula_monomial_of_shift_eq_zero`,
  `Skein.ChekhovFock.flipFormula_monomial_of_shift_eq_two`,
  `Skein.ChekhovFock.flipFormula_monomial_add_of_shift_eq_neg_two`: the formula written out when
  the factor is `1`, `1 + ω ^ 4 X i` or the inverse of `1 + ω ^ (-4) X i`.
* `Skein.ChekhovFock.flipFormula_monomial_square_of_shift_eq_zero`,
  `Skein.ChekhovFock.flipFormula_monomial_square_of_shift_eq_two`,
  `Skein.ChekhovFock.flipFormula_monomial_square_add_of_shift_eq_neg_two`: the same for the
  monomials in the generators of the five edges of a square with four distinct sides.
* `Skein.ChekhovFock.flipFormula_arc_ad_pos_neg` and the nine theorems next to it: in a square
  with four distinct sides, the flip formula sends the sums of monomials attached to the arcs
  that join the side `a` to the sides `b`, `c`, `d` in the triangulation after the exchange to
  the sums attached to the same arcs before the exchange.
-/

namespace Skein

namespace ChekhovFock

open QuantumTorus

section Formula

variable {F E F' : Type*} [Fintype F] [Fintype F'] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (side' : F' → Fin 3 → E) (f₁ : F) (k₁ : Fin 3)
  (f₂ : F) (k₂ : Fin 3)

/-- The value of the flip formula on the monomial with exponent `k`, for the square of the faces
`f₁`, `f₂` of `side` with diagonal `i = side f₁ k₁`, whose sides `a, b` and `c, d` follow the
diagonal counterclockwise in `f₁` and in `f₂`: the factor `flipFactor (ω ^ 4) (X i) s`, with
`X i` the square of the generator of `i` and `s` the half of `k a - k b + k c - k d`, times the
monomial of `side` whose exponent is `k` away from `i` and `k b + k d - k i` at `i`.  For a
balanced `k` this is the value of Hiatt's coordinate change on the monomial with exponent `k`
of the labelling after the exchange; when `k a - k b + k c - k d` is odd the half is rounded
down. -/
noncomputable def flipValue (k : E → ℤ) :
    QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  flipFactor (ω ^ 4)
      (toFractionField ω (Surface.edgeForm side)
        (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
      ((k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
        k (side f₂ (k₂ + 2))) / 2) *
    toFractionField ω (Surface.edgeForm side)
      (monomial ω side (Function.update k (side f₁ k₁)
        (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁))))

/-- The *flip formula*: the linear map from the Chekhov–Fock algebra of a labelling `side'` with
the edges of `side` to the skew field of fractions of the Chekhov–Fock algebra of `side` that
sends the monomial with exponent `k` to `flipValue ω side f₁ k₁ f₂ k₂ k`.  When `side'` is the
labelling after the diagonal exchange in the square of `f₁` and `f₂`, its restriction to the
balanced subalgebra is Hiatt's coordinate change, read on Laurent polynomials
(`Skein.ChekhovFock.IsHiattFlip.coe_apply_eq_flipFormula`); only this restriction is
meaningful. -/
noncomputable def flipFormula :
    ChekhovFock R ω side' →ₗ[R] QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  (QuantumTorus.basis ω (Surface.edgeForm side')).constr R (flipValue ω side f₁ k₁ f₂ k₂)

/-- The flip formula on a monomial. -/
theorem flipFormula_monomial (k : E → ℤ) :
    flipFormula ω side side' f₁ k₁ f₂ k₂ (monomial ω side' k) =
      flipValue ω side f₁ k₁ f₂ k₂ k := by
  rw [monomial_eq_e, ← QuantumTorus.basis_apply]
  exact Module.Basis.constr_basis _ R _ k

end Formula

/-! ### Hiatt's coordinate change on Laurent polynomials -/

section Hiatt

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R] {ω : Rˣ} {side side' : F → Fin 3 → E} {f₁ : F} {k₁ : Fin 3} {f₂ : F}
  {k₂ : Fin 3} {θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side}

/-- **Hiatt's coordinate change on Laurent polynomials.**  The coordinate change of a diagonal
exchange sends a balanced Laurent polynomial `P` of the labelling after the exchange, read as a
fraction, to the image of `P` under the flip formula. -/
theorem IsHiattFlip.coe_apply_eq_flipFormula (hθ : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    {P : ChekhovFock R ω side'} (hP : P ∈ balanced ω side') (y : balancedFraction ω side')
    (hy : (y : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') P) :
    (θ y : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      flipFormula ω side side' f₁ k₁ f₂ k₂ P := by
  have key : ∀ Q (hQ : Q ∈ balanced ω side'),
      (θ ⟨toFractionField ω (Surface.edgeForm side') Q,
          toFractionField_mem_balancedFraction ω side' hQ⟩ :
        QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
        flipFormula ω side side' f₁ k₁ f₂ k₂ Q := by
    intro Q hQ
    refine Submodule.span_induction
      (p := fun x hx => (θ ⟨toFractionField ω (Surface.edgeForm side') x,
          toFractionField_mem_balancedFraction ω side'
            ((mem_balanced_iff ω side').2 hx)⟩ :
        QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
        flipFormula ω side side' f₁ k₁ f₂ k₂ x) ?_ ?_ ?_ ?_
      ((mem_balanced_iff ω side').1 hQ)
    · rintro _ ⟨k, hk, rfl⟩
      rw [flipFormula_monomial]
      exact hθ.2.2.2 k hk _ rfl
    · have h0 : (⟨toFractionField ω (Surface.edgeForm side') (0 : ChekhovFock R ω side'),
          toFractionField_mem_balancedFraction ω side' (Subalgebra.zero_mem _)⟩ :
          balancedFraction ω side') = 0 := Subtype.ext (map_zero _)
      rw [h0, map_zero, map_zero]
      rfl
    · intro u v hu hv ihu ihv
      have h0 : (⟨toFractionField ω (Surface.edgeForm side') (u + v),
          toFractionField_mem_balancedFraction ω side'
            ((mem_balanced_iff ω side').2 (Submodule.add_mem _ hu hv))⟩ :
          balancedFraction ω side') =
          ⟨toFractionField ω (Surface.edgeForm side') u,
            toFractionField_mem_balancedFraction ω side' ((mem_balanced_iff ω side').2 hu)⟩ +
          ⟨toFractionField ω (Surface.edgeForm side') v,
            toFractionField_mem_balancedFraction ω side' ((mem_balanced_iff ω side').2 hv)⟩ :=
        Subtype.ext (map_add _ u v)
      rw [h0, map_add, map_add, ← ihu, ← ihv]
      rfl
    · intro r u hu ihu
      have h0 : (⟨toFractionField ω (Surface.edgeForm side') (r • u),
          toFractionField_mem_balancedFraction ω side'
            ((mem_balanced_iff ω side').2 (Submodule.smul_mem _ r hu))⟩ :
          balancedFraction ω side') =
          r • ⟨toFractionField ω (Surface.edgeForm side') u,
            toFractionField_mem_balancedFraction ω side' ((mem_balanced_iff ω side').2 hu)⟩ :=
        Subtype.ext (map_smul _ r u)
      rw [h0, map_smul, map_smul, ← ihu]
      rfl
  have hy' : y = ⟨toFractionField ω (Surface.edgeForm side') P,
      toFractionField_mem_balancedFraction ω side' hP⟩ := Subtype.ext hy
  rw [hy']
  exact key P hP

/-- A balanced Laurent polynomial `P` of the labelling after a diagonal exchange, read as the
fraction with numerator `P` and denominator `1`, is an element of the square root fraction
algebra, and Hiatt's coordinate change sends it to the image of `P` under the flip formula. -/
theorem IsHiattFlip.exists_coe_eq_numeratorRingHom
    (hθ : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) (P : balanced (R := R) ω side') :
    ∃ y : balancedFraction ω side',
      (y : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
          OreLocalization.numeratorRingHom (R := QuantumTorus R ω (Surface.edgeForm side'))
            (P : ChekhovFock R ω side') ∧
        (θ y : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          flipFormula ω side side' f₁ k₁ f₂ k₂ (P : ChekhovFock R ω side') :=
  ⟨⟨toFractionField ω (Surface.edgeForm side') (P : ChekhovFock R ω side'),
      toFractionField_mem_balancedFraction ω side' P.2⟩, rfl,
    hθ.coe_apply_eq_flipFormula P.2 _ rfl⟩

/-- When the diagonal exchange has a coordinate change of Hiatt, the flip formula is
multiplicative on the balanced Laurent polynomials. -/
theorem IsHiattFlip.flipFormula_mul (hθ : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    {P Q : ChekhovFock R ω side'} (hP : P ∈ balanced ω side') (hQ : Q ∈ balanced ω side') :
    flipFormula ω side side' f₁ k₁ f₂ k₂ (P * Q) =
      flipFormula ω side side' f₁ k₁ f₂ k₂ P * flipFormula ω side side' f₁ k₁ f₂ k₂ Q := by
  rw [← hθ.coe_apply_eq_flipFormula hP ⟨_, toFractionField_mem_balancedFraction ω side' hP⟩ rfl,
    ← hθ.coe_apply_eq_flipFormula hQ ⟨_, toFractionField_mem_balancedFraction ω side' hQ⟩ rfl,
    ← hθ.coe_apply_eq_flipFormula (Subalgebra.mul_mem _ hP hQ)
      ⟨_, toFractionField_mem_balancedFraction ω side' (Subalgebra.mul_mem _ hP hQ)⟩ rfl,
    ← MulMemClass.coe_mul, ← map_mul]
  exact congrArg (fun z => ((θ z : balancedFraction ω side) :
    QuantumTorus.FractionField R ω (Surface.edgeForm side))) (Subtype.ext (map_mul _ P Q))

/-- When the diagonal exchange has a coordinate change of Hiatt, the flip formula sends `1` to
`1`. -/
theorem IsHiattFlip.flipFormula_one (hθ : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) :
    flipFormula ω side side' f₁ k₁ f₂ k₂ (1 : ChekhovFock R ω side') = 1 := by
  rw [← hθ.coe_apply_eq_flipFormula (Subalgebra.one_mem _)
    ⟨_, toFractionField_mem_balancedFraction ω side' (Subalgebra.one_mem _)⟩ rfl]
  have h1 : (⟨toFractionField ω (Surface.edgeForm side') (1 : ChekhovFock R ω side'),
      toFractionField_mem_balancedFraction ω side' (Subalgebra.one_mem _)⟩ :
      balancedFraction ω side') = 1 := Subtype.ext (map_one _)
  rw [h1, map_one]
  rfl

end Hiatt

/-! ### The formula written out for small factors -/

section Shift

variable {F E F' : Type*} [Fintype F] [Fintype F'] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (side' : F' → Fin 3 → E) (f₁ : F) (k₁ : Fin 3)
  (f₂ : F) (k₂ : Fin 3)

/-- When `k a - k b + k c - k d = 0` the flip formula sends the monomial with exponent `k` to
the monomial whose exponent is `k` away from the diagonal and `k b + k d - k i` at the
diagonal. -/
theorem flipFormula_monomial_of_shift_eq_zero {k : E → ℤ}
    (hs : k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
      k (side f₂ (k₂ + 2)) = 0) :
    flipFormula ω side side' f₁ k₁ f₂ k₂ (monomial ω side' k) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Function.update k (side f₁ k₁)
          (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))) := by
  rw [flipFormula_monomial, flipValue, hs, Int.zero_ediv, flipFactor, ← dilogRatio_eq_prod,
    dilogRatio_zero, one_mul]

/-- The flip formula fixes the monomials that do not involve the five edges of the square: it
sends the monomial of `side'` with an exponent vanishing at the diagonal and at the four sides
of the square to the monomial of `side` with the same exponent. -/
theorem flipFormula_monomial_of_eq_zero {k : E → ℤ} (hi : k (side f₁ k₁) = 0)
    (ha : k (side f₁ (k₁ + 1)) = 0) (hb : k (side f₁ (k₁ + 2)) = 0)
    (hc : k (side f₂ (k₂ + 1)) = 0) (hd : k (side f₂ (k₂ + 2)) = 0) :
    flipFormula ω side side' f₁ k₁ f₂ k₂ (monomial ω side' k) =
      toFractionField ω (Surface.edgeForm side) (monomial ω side k) := by
  rw [flipFormula_monomial_of_shift_eq_zero ω side side' f₁ k₁ f₂ k₂
      (by rw [ha, hb, hc, hd]; rfl),
    hb, hd, hi, add_zero, sub_zero, ← hi, Function.update_eq_self]

variable (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
  (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
include hf h₁₂ hi

/-- When the diagonal is a side at two places only, the square of its generator times the
monomial with exponent `m` is the monomial with two more at the diagonal, multiplied by `ω` to
the power `-2 (m a - m b + m c - m d)`. -/
theorem toFractionField_diag_sq_mul (m : E → ℤ) :
    toFractionField ω (Surface.edgeForm side)
        (monomial (R := R) ω side (2 • Pi.single (side f₁ k₁) 1)) *
        toFractionField ω (Surface.edgeForm side) (monomial ω side m) =
      ((ω ^ (-(2 * (m (side f₁ (k₁ + 1)) - m (side f₁ (k₁ + 2)) + m (side f₂ (k₂ + 1)) -
        m (side f₂ (k₂ + 2))))) : Rˣ) : R) •
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Function.update m (side f₁ k₁) (m (side f₁ k₁) + 2))) := by
  have h1 : Surface.edgeForm side (2 • Pi.single (side f₁ k₁) 1) m =
      -(2 * (m (side f₁ (k₁ + 1)) - m (side f₁ (k₁ + 2)) + m (side f₂ (k₂ + 1)) -
        m (side f₂ (k₂ + 2)))) := by
    rw [← Surface.edgeForm_single_diag side f₁ k₁ f₂ k₂ hf h₁₂ hi m]
    exact Surface.edgeForm_flipDirection_left side f₁ k₁ m
  have h2 : (2 • Pi.single (side f₁ k₁) 1 + m : E → ℤ) =
      Function.update m (side f₁ k₁) (m (side f₁ k₁) + 2) := by
    funext e
    by_cases he : e = side f₁ k₁
    · subst he
      simp [add_comm]
    · simp [Function.update_of_ne he, Pi.single_eq_of_ne he]
  rw [toFractionField_monomial_mul, h1, h2]

/-- When the diagonal is a side at two places only and `k a - k b + k c - k d = 2`, the factor
of the flip formula is `1 + ω ^ 4 X i`, and the monomial with exponent `k` is sent to the sum of
the two monomials whose exponents are `k` away from the diagonal and `k b + k d - k i`,
`k b + k d - k i + 2` at the diagonal. -/
theorem flipFormula_monomial_of_shift_eq_two {k : E → ℤ}
    (hs : k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
      k (side f₂ (k₂ + 2)) = 2) :
    flipFormula ω side side' f₁ k₁ f₂ k₂ (monomial ω side' k) =
      toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Function.update k (side f₁ k₁)
            (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))) +
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Function.update k (side f₁ k₁)
            (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁) + 2))) := by
  obtain ⟨ha, hb, hc, hd, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  rw [flipFormula_monomial, flipValue, hs, Int.ediv_self (by norm_num), flipFactor,
    ← dilogRatio_eq_prod, dilogRatio_one, add_mul, one_mul, smul_mul_assoc,
    toFractionField_diag_sq_mul ω side f₁ k₁ f₂ k₂ hf h₁₂ hi,
    Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
    Function.update_of_ne hd, hs, Function.update_self, Function.update_idem, smul_smul,
    ← Units.val_mul, ← zpow_natCast ω 4, ← zpow_add]
  norm_num

/-- When the diagonal is a side at two places only and `k a - k b + k c - k d = -2`, the factor
of the flip formula is the inverse of `1 + ω ^ (-4) X i`, and the sum of the monomials with
exponents `k` and `k` lowered by two at the diagonal is sent to the monomial whose exponent is
`k` away from the diagonal and `k b + k d - k i` at the diagonal. -/
theorem flipFormula_monomial_add_of_shift_eq_neg_two {k : E → ℤ}
    (hs : k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
      k (side f₂ (k₂ + 2)) = -2) :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' k +
          monomial ω side' (Function.update k (side f₁ k₁) (k (side f₁ k₁) - 2))) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Function.update k (side f₁ k₁)
          (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))) := by
  obtain ⟨ha, hb, hc, hd, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  have hne : (2 • Pi.single (side f₁ k₁) 1 : E → ℤ) ≠ 0 := by
    intro h0
    have := congrFun h0 (side f₁ k₁)
    simp at this
  have hden := one_add_smul_toFractionField_monomial_ne_zero ω side
    (((ω ^ 4)⁻¹ : Rˣ) : R) hne
  rw [map_add, flipFormula_monomial, flipFormula_monomial, flipValue, flipValue,
    Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
    Function.update_of_ne hd, hs, Function.update_self, Function.update_idem,
    show (-2 : ℤ) / 2 = -1 by norm_num, flipFactor, ← dilogRatio_eq_prod, dilogRatio_neg_one,
    ← mul_add]
  refine (inv_mul_eq_iff_eq_mul₀ hden).2 ?_
  rw [add_mul, one_mul, smul_mul_assoc,
    toFractionField_diag_sq_mul ω side f₁ k₁ f₂ k₂ hf h₁₂ hi,
    Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
    Function.update_of_ne hd, hs, Function.update_self, Function.update_idem, smul_smul,
    ← Units.val_mul, ← zpow_natCast ω 4, ← zpow_neg, ← zpow_add]
  norm_num
  congr 3
  ring

end Shift

/-! ### The square with four distinct sides

In this section the four sides `a`, `b`, `c`, `d` of the square are distinct edges and the
diagonal `i` is a side at two places only.  Before the exchange the faces are `(i, a, b)` and
`(i, c, d)`, after it they are `(i, b, c)` and `(i, d, a)`.  An arc of the square that joins two
of its sides stays in one face or crosses the diagonal once, and the State Sum Property and the
Elementary Cases of the quantum trace attach to it, for given states `±` at its two ends, a
Weyl ordered monomial in the generators of the edges it meets, or a sum of two such monomials,
or `0`.  Below `Z'` and `Z` are the generators after and before the exchange and `[⋯]` is the
Weyl ordered monomial.  For the arcs from `a` to `d`, to `b` and to `c` and for each pair of
states for which the value is not `0`, the flip formula sends the value after the exchange to
the value before the exchange. -/

section Square

variable {E : Type*} [DecidableEq E]

/-- The values at five distinct edges `a`, `i`, `b`, `c`, `d` of a weight supported on them, and
the effect of changing its value at `i`. -/
theorem single_add_apply_of_ne {i a b c d : E} (hai : a ≠ i) (hbi : b ≠ i) (hci : c ≠ i)
    (hdi : d ≠ i) (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) (xa xi xb xc xd : ℤ) :
    (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd :
        E → ℤ) a = xa ∧
      (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd :
        E → ℤ) b = xb ∧
      (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd :
        E → ℤ) c = xc ∧
      (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd :
        E → ℤ) d = xd ∧
      (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd :
        E → ℤ) i = xi ∧
      ∀ v : ℤ, Function.update (Pi.single a xa + Pi.single i xi + Pi.single b xb +
          Pi.single c xc + Pi.single d xd : E → ℤ) i v =
        Pi.single a xa + Pi.single i v + Pi.single b xb + Pi.single c xc + Pi.single d xd := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have ei : (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc +
      Pi.single d xd : E → ℤ) i = xi := by
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hai.symm,
      Pi.single_eq_of_ne hbi.symm, Pi.single_eq_of_ne hci.symm, Pi.single_eq_of_ne hdi.symm,
      add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ei, fun v => ?_⟩
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hai, Pi.single_eq_of_ne hab,
      Pi.single_eq_of_ne hac, Pi.single_eq_of_ne had, add_zero]
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm,
      Pi.single_eq_of_ne hbi, Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hbd, add_zero,
      zero_add]
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hac.symm,
      Pi.single_eq_of_ne hci, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_of_ne hcd, add_zero,
      zero_add]
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne had.symm,
      Pi.single_eq_of_ne hdi, Pi.single_eq_of_ne hbd.symm, Pi.single_eq_of_ne hcd.symm,
      zero_add]
  · funext e
    by_cases he : e = i
    · subst he
      simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hai.symm, Pi.single_eq_of_ne hbi.symm, Pi.single_eq_of_ne hci.symm,
        Pi.single_eq_of_ne hdi.symm, add_zero, zero_add]
    · simp only [Function.update_of_ne he, Pi.add_apply, Pi.single_eq_of_ne he]

end Square

section Arcs

variable {F E F' : Type*} [Fintype F] [Fintype F'] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (side' : F' → Fin 3 → E) (f₁ : F) (k₁ : Fin 3)
  (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
  (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
  {i a b c d : E} (hi' : side f₁ k₁ = i) (ha : side f₁ (k₁ + 1) = a)
  (hb : side f₁ (k₁ + 2) = b) (hc : side f₂ (k₂ + 1) = c) (hd : side f₂ (k₂ + 2) = d)
  (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
include hf h₁₂ hi hi' ha hb hc hd hne

omit h₁₂ in
/-- In a square with four distinct sides, the flip formula on a monomial in the generators of
the five edges of the square with exponents `xa`, `xi`, `xb`, `xc`, `xd`, when
`xa - xb + xc - xd = 0`: the exponent of the diagonal becomes `xb + xd - xi`. -/
theorem flipFormula_monomial_square_of_shift_eq_zero {xa xi xb xc xd : ℤ}
    (hs : xa - xb + xc - xd = 0) :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc +
          Pi.single d xd)) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a xa + Pi.single i (xb + xd - xi) + Pi.single b xb +
          Pi.single c xc + Pi.single d xd)) := by
  obtain ⟨hai, hbi, hci, hdi, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  rw [ha, hi'] at hai
  rw [hb, hi'] at hbi
  rw [hc, hi'] at hci
  rw [hd, hi'] at hdi
  obtain ⟨ea, eb, ec, ed, ei, eu⟩ := single_add_apply_of_ne hai hbi hci hdi hne xa xi xb xc xd
  have h := flipFormula_monomial_of_shift_eq_zero (R := R) ω side side' f₁ k₁ f₂ k₂
    (k := Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd)
  rw [hi', ha, hb, hc, hd, ea, eb, ec, ed, ei, eu] at h
  exact h hs

/-- In a square with four distinct sides, the flip formula on a monomial in the generators of
the five edges of the square with exponents `xa`, `xi`, `xb`, `xc`, `xd`, when
`xa - xb + xc - xd = 2`: the sum of the two monomials in which the exponent of the diagonal is
`xb + xd - xi` and `xb + xd - xi + 2`. -/
theorem flipFormula_monomial_square_of_shift_eq_two {xa xi xb xc xd : ℤ}
    (hs : xa - xb + xc - xd = 2) :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc +
          Pi.single d xd)) =
      toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Pi.single a xa + Pi.single i (xb + xd - xi) + Pi.single b xb +
            Pi.single c xc + Pi.single d xd)) +
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Pi.single a xa + Pi.single i (xb + xd - xi + 2) + Pi.single b xb +
            Pi.single c xc + Pi.single d xd)) := by
  obtain ⟨hai, hbi, hci, hdi, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  rw [ha, hi'] at hai
  rw [hb, hi'] at hbi
  rw [hc, hi'] at hci
  rw [hd, hi'] at hdi
  obtain ⟨ea, eb, ec, ed, ei, eu⟩ := single_add_apply_of_ne hai hbi hci hdi hne xa xi xb xc xd
  have h := flipFormula_monomial_of_shift_eq_two (R := R) ω side side' f₁ k₁ f₂ k₂ hf h₁₂ hi
    (k := Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd)
  rw [hi', ha, hb, hc, hd, ea, eb, ec, ed, ei, eu, eu] at h
  exact h hs

/-- In a square with four distinct sides, the flip formula on the sum of two monomials in the
generators of the five edges of the square with exponents `xa`, `xb`, `xc`, `xd` at the sides
and `xi`, `xi - 2` at the diagonal, when `xa - xb + xc - xd = -2`: the monomial in which the
exponent of the diagonal is `xb + xd - xi`. -/
theorem flipFormula_monomial_square_add_of_shift_eq_neg_two {xa xi xb xc xd : ℤ}
    (hs : xa - xb + xc - xd = -2) :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc +
            Pi.single d xd) +
          monomial ω side' (Pi.single a xa + Pi.single i (xi - 2) + Pi.single b xb +
            Pi.single c xc + Pi.single d xd)) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a xa + Pi.single i (xb + xd - xi) + Pi.single b xb +
          Pi.single c xc + Pi.single d xd)) := by
  obtain ⟨hai, hbi, hci, hdi, -⟩ := Surface.side_ne_diag_of_only side f₁ k₁ f₂ k₂ hf hi
  rw [ha, hi'] at hai
  rw [hb, hi'] at hbi
  rw [hc, hi'] at hci
  rw [hd, hi'] at hdi
  obtain ⟨ea, eb, ec, ed, ei, eu⟩ := single_add_apply_of_ne hai hbi hci hdi hne xa xi xb xc xd
  have h := flipFormula_monomial_add_of_shift_eq_neg_two (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    h₁₂ hi
    (k := Pi.single a xa + Pi.single i xi + Pi.single b xb + Pi.single c xc + Pi.single d xd)
  rw [hi', ha, hb, hc, hd, ea, eb, ec, ed, ei, eu, eu] at h
  exact h hs

omit h₁₂ in
/-- The arc from `a` to `d` with the states `(+, +)`: the flip formula sends `[Z' a Z' d]` to
`[Z a Z i Z d]`. -/
theorem flipFormula_arc_ad_pos_pos :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a 1 + Pi.single d 1)) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a 1 + Pi.single i 1 + Pi.single d 1)) := by
  have h := flipFormula_monomial_square_of_shift_eq_zero (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    hi hi' ha hb hc hd hne (xa := 1) (xi := 0) (xb := 0) (xc := 0) (xd := 1)
    (by norm_num)
  simpa using h

/-- The arc from `a` to `d` with the states `(+, -)`: the flip formula sends `[Z' a (Z' d)⁻¹]`
to `[Z a Z i (Z d)⁻¹] + [Z a (Z i)⁻¹ (Z d)⁻¹]`. -/
theorem flipFormula_arc_ad_pos_neg :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a 1 + Pi.single d (-1))) =
      toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Pi.single a 1 + Pi.single i 1 + Pi.single d (-1))) +
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Pi.single a 1 + Pi.single i (-1) + Pi.single d (-1))) := by
  have h := flipFormula_monomial_square_of_shift_eq_two (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    h₁₂ hi hi' ha hb hc hd hne (xa := 1) (xi := 0) (xb := 0) (xc := 0) (xd := -1)
    (by norm_num)
  simpa using h.trans (add_comm _ _)

omit h₁₂ in
/-- The arc from `a` to `d` with the states `(-, -)`: the flip formula sends
`[(Z' a)⁻¹ (Z' d)⁻¹]` to `[(Z a)⁻¹ (Z i)⁻¹ (Z d)⁻¹]`. -/
theorem flipFormula_arc_ad_neg_neg :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a (-1) + Pi.single d (-1))) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a (-1) + Pi.single i (-1) + Pi.single d (-1))) := by
  have h := flipFormula_monomial_square_of_shift_eq_zero (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    hi hi' ha hb hc hd hne (xa := -1) (xi := 0) (xb := 0) (xc := 0) (xd := -1)
    (by norm_num)
  simpa using h

omit h₁₂ in
/-- The arc from `a` to `b` with the states `(+, +)`: the flip formula sends `[Z' a Z' i Z' b]`
to `[Z a Z b]`. -/
theorem flipFormula_arc_ab_pos_pos :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a 1 + Pi.single i 1 + Pi.single b 1)) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a 1 + Pi.single b 1)) := by
  have h := flipFormula_monomial_square_of_shift_eq_zero (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    hi hi' ha hb hc hd hne (xa := 1) (xi := 1) (xb := 1) (xc := 0) (xd := 0)
    (by norm_num)
  simpa using h

omit h₁₂ in
/-- The arc from `a` to `b` with the states `(-, -)`: the flip formula sends
`[(Z' a)⁻¹ (Z' i)⁻¹ (Z' b)⁻¹]` to `[(Z a)⁻¹ (Z b)⁻¹]`. -/
theorem flipFormula_arc_ab_neg_neg :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a (-1) + Pi.single i (-1) + Pi.single b (-1))) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a (-1) + Pi.single b (-1))) := by
  have h := flipFormula_monomial_square_of_shift_eq_zero (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    hi hi' ha hb hc hd hne (xa := -1) (xi := -1) (xb := -1) (xc := 0) (xd := 0)
    (by norm_num)
  simpa using h

/-- The arc from `a` to `b` with the states `(-, +)`: the flip formula sends
`[(Z' a)⁻¹ Z' i Z' b] + [(Z' a)⁻¹ (Z' i)⁻¹ Z' b]` to `[(Z a)⁻¹ Z b]`. -/
theorem flipFormula_arc_ab_neg_pos :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a (-1) + Pi.single i 1 + Pi.single b 1) +
          monomial ω side' (Pi.single a (-1) + Pi.single i (-1) + Pi.single b 1)) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a (-1) + Pi.single b 1)) := by
  have h := flipFormula_monomial_square_add_of_shift_eq_neg_two (R := R) ω side side' f₁ k₁ f₂
    k₂ hf h₁₂ hi hi' ha hb hc hd hne (xa := -1) (xi := 1) (xb := 1) (xc := 0)
    (xd := 0) (by norm_num)
  simpa using h

/-- The arc from `a` to `c` with the states `(+, +)`: the flip formula sends `[Z' a Z' i Z' c]`
to `[Z a Z i Z c] + [Z a (Z i)⁻¹ Z c]`. -/
theorem flipFormula_arc_ac_pos_pos :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a 1 + Pi.single i 1 + Pi.single c 1)) =
      toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Pi.single a 1 + Pi.single i 1 + Pi.single c 1)) +
        toFractionField ω (Surface.edgeForm side)
          (monomial ω side (Pi.single a 1 + Pi.single i (-1) + Pi.single c 1)) := by
  have h := flipFormula_monomial_square_of_shift_eq_two (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    h₁₂ hi hi' ha hb hc hd hne (xa := 1) (xi := 1) (xb := 0) (xc := 1) (xd := 0)
    (by norm_num)
  simpa using h.trans (add_comm _ _)

omit h₁₂ in
/-- The arc from `a` to `c` with the states `(+, -)`: the flip formula sends
`[Z' a Z' i (Z' c)⁻¹]` to `[Z a (Z i)⁻¹ (Z c)⁻¹]`. -/
theorem flipFormula_arc_ac_pos_neg :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a 1 + Pi.single i 1 + Pi.single c (-1))) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a 1 + Pi.single i (-1) + Pi.single c (-1))) := by
  have h := flipFormula_monomial_square_of_shift_eq_zero (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    hi hi' ha hb hc hd hne (xa := 1) (xi := 1) (xb := 0) (xc := -1) (xd := 0)
    (by norm_num)
  simpa using h

omit h₁₂ in
/-- The arc from `a` to `c` with the states `(-, +)`: the flip formula sends
`[(Z' a)⁻¹ Z' i Z' c]` to `[(Z a)⁻¹ (Z i)⁻¹ Z c]`. -/
theorem flipFormula_arc_ac_neg_pos :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a (-1) + Pi.single i 1 + Pi.single c 1)) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a (-1) + Pi.single i (-1) + Pi.single c 1)) := by
  have h := flipFormula_monomial_square_of_shift_eq_zero (R := R) ω side side' f₁ k₁ f₂ k₂ hf
    hi hi' ha hb hc hd hne (xa := -1) (xi := 1) (xb := 0) (xc := 1) (xd := 0)
    (by norm_num)
  simpa using h

/-- The arc from `a` to `c` with the states `(-, -)`: the flip formula sends
`[(Z' a)⁻¹ Z' i (Z' c)⁻¹] + [(Z' a)⁻¹ (Z' i)⁻¹ (Z' c)⁻¹]` to `[(Z a)⁻¹ (Z i)⁻¹ (Z c)⁻¹]`. -/
theorem flipFormula_arc_ac_neg_neg :
    flipFormula ω side side' f₁ k₁ f₂ k₂
        (monomial ω side' (Pi.single a (-1) + Pi.single i 1 + Pi.single c (-1)) +
          monomial ω side' (Pi.single a (-1) + Pi.single i (-1) + Pi.single c (-1))) =
      toFractionField ω (Surface.edgeForm side)
        (monomial ω side (Pi.single a (-1) + Pi.single i (-1) + Pi.single c (-1))) := by
  have h := flipFormula_monomial_square_add_of_shift_eq_neg_two (R := R) ω side side' f₁ k₁ f₂
    k₂ hf h₁₂ hi hi' ha hb hc hd hne (xa := -1) (xi := 1) (xb := 0) (xc := -1)
    (xd := 0) (by norm_num)
  simpa using h

end Arcs

end ChekhovFock

end Skein

namespace Surface.IdealTriangulation

open Skein Skein.ChekhovFock Skein.QuantumTorus

universe u v w

variable {S₁ S S₁' S' : Type u} [TopologicalSpace S₁] [TopologicalSpace S]
  [TopologicalSpace S₁'] [TopologicalSpace S'] {F₁ F F₁' F' : Type v} [Fintype F₁] [Fintype F]
  [Fintype F₁'] [Fintype F'] {E₁ E : Type w} [DecidableEq E₁] [DecidableEq E]
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
  {T₁' : IdealTriangulation S₁' F₁' E₁} {T' : IdealTriangulation S' F' E}
  {R : Type*} [CommRing R] [IsDomain R]

/-- **The flip formula commutes with a self-gluing that does not glue the diagonal.**  Let `G`
be a self-gluing of `T₁` into `T` and `G'` a self-gluing of `T₁'` into `T'` with the same map of
edges, and let the faces `g₁`, `g₂` of `T₁` become the faces `f₁`, `f₂` of `T`, the side `k₁` of
`g₁` not lying on one of the two glued edges.  Then the embedding of skew fields of fractions
induced by `G` carries the flip formula of `T`, `T'` for the square of `f₁`, `f₂` to the flip
formula of `T₁`, `T₁'` for the square of `g₁`, `g₂`, through the embedding of Chekhov–Fock
algebras induced by `G'`. -/
theorem SelfGluing.map_flipFormula (G : SelfGluing T₁ T) (G' : SelfGluing T₁' T')
    (hE : G'.edgeMap = G.edgeMap) (w : Rˣ) {g₁ g₂ : F₁} {f₁ f₂ : F} (k₁ k₂ : Fin 3)
    (hg₁ : G.faceMap g₁ = f₁) (hg₂ : G.faceMap g₂ = f₂)
    (h₁ : T₁.side g₁ k₁ ≠ G.edge₁) (h₂ : T₁.side g₁ k₁ ≠ G.edge₂)
    (P' : ChekhovFock R w T'.side) :
    FractionField.map (G.chekhovFockHom w) (G.chekhovFockHom_injective w)
        (flipFormula w T.side T'.side f₁ k₁ f₂ k₂ P') =
      flipFormula w T₁.side T₁'.side g₁ k₁ g₂ k₂ (G'.chekhovFockHom w P') := by
  subst hg₁ hg₂
  have key : (FractionField.map (G.chekhovFockHom w)
        (G.chekhovFockHom_injective w)).toLinearMap ∘ₗ
        flipFormula w T.side T'.side (G.faceMap g₁) k₁ (G.faceMap g₂) k₂ =
      flipFormula w T₁.side T₁'.side g₁ k₁ g₂ k₂ ∘ₗ (G'.chekhovFockHom w).toLinearMap := by
    refine (QuantumTorus.basis w (edgeForm T'.side)).ext fun k => ?_
    have hupd : ∀ v : ℤ, Function.update k (G.edgeMap (T₁.side g₁ k₁)) v ∘ G.edgeMap =
        Function.update (k ∘ G.edgeMap) (T₁.side g₁ k₁) v := by
      intro v
      funext e
      by_cases he : e = T₁.side g₁ k₁
      · subst he
        simp
      · have he' : G.edgeMap e ≠ G.edgeMap (T₁.side g₁ k₁) := by
          intro h
          rcases (G.edgeMap_eq_iff _ _).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
          · exact he h
          · exact h₂ h
          · exact h₁ h
        simp [Function.update_of_ne he, Function.update_of_ne he']
    rw [QuantumTorus.basis_apply, ← monomial_eq_e, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, flipFormula_monomial,
      G'.chekhovFockHom_monomial, flipFormula_monomial, flipValue, flipValue, map_mul,
      flipFactor, flipFactor, ← dilogRatio_eq_prod, ← dilogRatio_eq_prod, DilogTwist.map_ratio,
      FractionField.map_toFractionField, FractionField.map_toFractionField,
      G.chekhovFockHom_monomial, G.chekhovFockHom_monomial, hE]
    simp only [G.side_faceMap, hupd, Function.comp_apply]
    rw [show (2 • Pi.single (G.edgeMap (T₁.side g₁ k₁)) 1 : E → ℤ) ∘ G.edgeMap =
      2 • Pi.single (T₁.side g₁ k₁) 1 from by
        rw [← G.single_comp_edgeMap h₁ h₂ 1]
        rfl]
  exact DFunLike.congr_fun key P'

/-- The flip formula commutes with a self-gluing that does not glue the diagonal, on the
balanced subalgebras: the embedding of skew fields of fractions induced by `G` carries the image
of a balanced Laurent polynomial `P'` of `T'` under the flip formula to the image under the flip
formula of the balanced Laurent polynomial `G'.balancedHom w P'` of `T₁'`. -/
theorem SelfGluing.map_flipFormula_balancedHom (G : SelfGluing T₁ T) (G' : SelfGluing T₁' T')
    (hE : G'.edgeMap = G.edgeMap) (w : Rˣ) {g₁ g₂ : F₁} {f₁ f₂ : F} (k₁ k₂ : Fin 3)
    (hg₁ : G.faceMap g₁ = f₁) (hg₂ : G.faceMap g₂ = f₂)
    (h₁ : T₁.side g₁ k₁ ≠ G.edge₁) (h₂ : T₁.side g₁ k₁ ≠ G.edge₂)
    (P' : balanced (R := R) w T'.side) :
    FractionField.map (G.chekhovFockHom w) (G.chekhovFockHom_injective w)
        (flipFormula w T.side T'.side f₁ k₁ f₂ k₂ (P' : ChekhovFock R w T'.side)) =
      flipFormula w T₁.side T₁'.side g₁ k₁ g₂ k₂
        (G'.balancedHom w P' : ChekhovFock R w T₁'.side) := by
  rw [G'.coe_balancedHom]
  exact G.map_flipFormula G' hE w k₁ k₂ hg₁ hg₂ h₁ h₂ _

end Surface.IdealTriangulation

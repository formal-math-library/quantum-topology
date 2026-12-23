/-
The variable `s` with `s - s⁻¹ = z` as a series in `z` with rational coefficients.
-/
import Canon.Homfly.CoefficientRing
import Canon.Lemmas.Hecke.Seminormal.QNum
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The skein coefficient ring in series in `z`

Over a `ℚ`-algebra `A` the series `s = z / 2 + (1 + z² / 4) ^ (1/2)` is a unit of `A((z))` with
`s - s⁻¹ = z`, and every `s ^ (2 r) - 1`, `r ≥ 1`, is a unit.  So the coefficient ring of the
framed Homfly skein maps to `A((z))` with `z = s - s⁻¹` the series variable.

* `LowDimensionalTopology.OoguriVafa.halfPower`: the unit `s`.
* `LowDimensionalTopology.OoguriVafa.admissible_halfPower_sq`: `s²` is admissible.
* `LowDimensionalTopology.OoguriVafa.exists_ringHom_laurentSeries`: the map of the coefficient ring.
-/

noncomputable section

namespace LowDimensionalTopology.OoguriVafa

open PowerSeries

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The series `(1 + z² / 4) ^ (1/2)`. -/
def evenRoot : PowerSeries A :=
  rescale (algebraMap ℚ A (1 / 2)) (expand 2 two_ne_zero (binomialSeries A (1 / 2 : ℚ)))

/-- The series squares to `1 + z² / 4`. -/
theorem evenRoot_mul_self :
    evenRoot A * evenRoot A = 1 + (C (algebraMap ℚ A (1 / 2)) * X) ^ 2 := by
  have h : binomialSeries A (1 / 2 : ℚ) * binomialSeries A (1 / 2 : ℚ) = 1 + X := by
    rw [← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
      binomialSeries_nat, pow_one]
  rw [evenRoot, ← map_mul, ← map_mul, h, map_add, map_one, expand_X, map_add, map_one, map_pow,
    rescale_X]

/-- The constant coefficient of the root is one. -/
theorem constantCoeff_evenRoot : constantCoeff (evenRoot A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, evenRoot, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, binomialSeries_constantCoeff]

/-- The linear coefficient of the root is zero. -/
theorem coeff_one_evenRoot : coeff 1 (evenRoot A) = 0 := by
  rw [evenRoot, coeff_rescale, coeff_expand_of_not_dvd 2 two_ne_zero _ (by norm_num), mul_zero]

/-- The unit `s = z / 2 + (1 + z² / 4) ^ (1/2)` of the power series in `z`. -/
def halfPowerSeries : (PowerSeries A)ˣ where
  val := evenRoot A + C (algebraMap ℚ A (1 / 2)) * X
  inv := evenRoot A - C (algebraMap ℚ A (1 / 2)) * X
  val_inv := by linear_combination evenRoot_mul_self A
  inv_val := by linear_combination evenRoot_mul_self A

/-- The defining relation `s - s⁻¹ = z`. -/
theorem halfPowerSeries_sub_inv :
    ((halfPowerSeries A : (PowerSeries A)ˣ) : PowerSeries A) -
      (((halfPowerSeries A)⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = X := by
  have h : C (algebraMap ℚ A (1 / 2)) + C (algebraMap ℚ A (1 / 2)) = 1 := by
    rw [← map_add, ← map_add, add_halves, map_one, map_one]
  show (evenRoot A + _) - (evenRoot A - _) = X
  linear_combination (X : PowerSeries A) * h

/-- The power `s ^ m` is `1 + m z / 2` to first order. -/
theorem coeff_halfPowerSeries_pow (m : ℕ) :
    constantCoeff ((halfPowerSeries A : PowerSeries A) ^ m) = 1 ∧
      coeff 1 ((halfPowerSeries A : PowerSeries A) ^ m) = (m : A) * algebraMap ℚ A (1 / 2) := by
  have h0 : constantCoeff (halfPowerSeries A : PowerSeries A) = 1 := by
    show constantCoeff (evenRoot A + _) = 1
    simp [constantCoeff_evenRoot]
  have h1 : coeff 1 (halfPowerSeries A : PowerSeries A) = algebraMap ℚ A (1 / 2) := by
    show coeff 1 (evenRoot A + _) = _
    simp [coeff_one_evenRoot]
  refine ⟨by rw [map_pow, h0, one_pow], ?_⟩
  rw [coeff_one_pow, h0, h1, one_pow, mul_one]

/-- For `r ≥ 1`, `s ^ (2 r) - 1` is `z` times a unit. -/
theorem exists_halfPowerSeries_pow_sub_one {r : ℕ} (hr : 0 < r) :
    ∃ u : (PowerSeries A)ˣ,
      (halfPowerSeries A : PowerSeries A) ^ (2 * r) - 1 = X * (u : PowerSeries A) := by
  obtain ⟨h0, h1⟩ := coeff_halfPowerSeries_pow A (2 * r)
  obtain ⟨v, hv⟩ := X_dvd_iff.2
    (show constantCoeff ((halfPowerSeries A : PowerSeries A) ^ (2 * r) - 1) = 0 by
      rw [map_sub, map_one, h0, sub_self])
  have hv1 : constantCoeff v = algebraMap ℚ A r := by
    have h := congrArg (coeff 1) hv
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_sub, h1, coeff_one,
      if_neg one_ne_zero, sub_zero] at h
    rw [← h, ← map_natCast (algebraMap ℚ A), ← map_mul]
    congr 1
    push_cast
    ring
  have hu : IsUnit v := isUnit_iff_constantCoeff.2
    (hv1 ▸ (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hr.ne')).map (algebraMap ℚ A))
  exact ⟨hu.unit, hv⟩

/-- The unit `s` of `A((z))`. -/
def halfPower : (LaurentSeries A)ˣ :=
  Units.map (HahnSeries.ofPowerSeries ℤ A).toMonoidHom (halfPowerSeries A)

/-- In `A((z))` the variable `z` is `s - s⁻¹`. -/
theorem halfPower_sub_inv :
    (halfPower A : LaurentSeries A) -
      (((halfPower A)⁻¹ : (LaurentSeries A)ˣ) : LaurentSeries A) = HahnSeries.single 1 1 := by
  rw [← HahnSeries.ofPowerSeries_X, ← halfPowerSeries_sub_inv, map_sub]
  rfl

/-- Every `s ^ (2 r) - 1`, `r ≥ 1`, is a unit of `A((z))`. -/
theorem isUnit_halfPower_pow_sub_one {r : ℕ} (hr : 0 < r) :
    IsUnit ((halfPower A : LaurentSeries A) ^ (2 * r) - 1) := by
  obtain ⟨u, hu⟩ := exists_halfPowerSeries_pow_sub_one A hr
  have h := congrArg (HahnSeries.ofPowerSeries ℤ A) hu
  rw [map_sub, map_one, map_pow, map_mul, HahnSeries.ofPowerSeries_X] at h
  rw [show (halfPower A : LaurentSeries A) = HahnSeries.ofPowerSeries ℤ A (halfPowerSeries A)
    from rfl, h]
  refine IsUnit.mul ?_ (u.isUnit.map _)
  exact IsUnit.of_mul_eq_one (HahnSeries.single (-1) 1)
    (by rw [HahnSeries.single_mul_single]; simp)

/-- The square of `s` is admissible in `A((z))`: the closed idempotents of Aiston and Morton
exist there. -/
theorem admissible_halfPower_sq :
    HeckeAlgebraB.ContentRep.Admissible (halfPower A * halfPower A) := fun k => by
  have h := HeckeAlgebraB.ContentRep.sub_one_mul_qnum (halfPower A * halfPower A) ((k + 1 : ℕ) : ℤ)
  rw [HeckeAlgebraB.ContentRep.zp_natCast, Units.val_mul, ← pow_two, ← pow_mul,
    Nat.cast_add, Nat.cast_one] at h
  exact isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_halfPower_pow_sub_one A k.succ_pos :
    IsUnit (((halfPower A : LaurentSeries A) ^ 2 - 1) *
      HeckeAlgebraB.ContentRep.qnum (halfPower A * halfPower A) ((k : ℤ) + 1)))

/-- The coefficient ring of the framed Homfly skein maps to `A((z))` for any choice of the images
of `x` and `v`, with `s` going to the series whose difference from its inverse is `z`. -/
theorem exists_ringHom_laurentSeries {R : Type*} [CommRing R] {x v s : Rˣ}
    (h : Homfly.IsCoefficientRing x v s) (x' v' : (LaurentSeries A)ˣ) :
    ∃ f : R →+* LaurentSeries A, Units.map f.toMonoidHom x = x' ∧
      Units.map f.toMonoidHom v = v' ∧ Units.map f.toMonoidHom s = halfPower A ∧
        f ((s : R) - ((s⁻¹ : Rˣ) : R)) = HahnSeries.single 1 1 := by
  let g : MvPolynomial (Fin 3) ℤ →+* LaurentSeries A :=
    MvPolynomial.eval₂Hom (Int.castRingHom _)
      ![(x' : LaurentSeries A), (v' : LaurentSeries A), (halfPower A : LaurentSeries A)]
  let _ : Algebra (MvPolynomial (Fin 3) ℤ) R :=
    (MvPolynomial.eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]).toAlgebra
  have : IsLocalization (Submonoid.closure (Set.range
      (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
      Set.range fun r : ℕ =>
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1)) R := h
  have hg : ∀ y : Submonoid.closure (Set.range
      (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
      Set.range fun r : ℕ => (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1),
      IsUnit (g y) := by
    rintro ⟨y, hy⟩
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨r, rfl⟩
      · fin_cases i <;> simp [g]
      · simpa [g] using isUnit_halfPower_pow_sub_one A r.succ_pos
    | one => simp
    | mul a b _ _ ha hb => simpa using ha.mul hb
  let f : R →+* LaurentSeries A := IsLocalization.lift hg
  have hf : ∀ i : Fin 3, f (![(x : R), (v : R), (s : R)] i) =
      ![(x' : LaurentSeries A), (v' : LaurentSeries A), (halfPower A : LaurentSeries A)] i := by
    intro i
    have := IsLocalization.lift_eq (S := R) hg (MvPolynomial.X i)
    simpa [f, g, RingHom.algebraMap_toAlgebra] using this
  have hs : Units.map f.toMonoidHom s = halfPower A := Units.ext (hf 2)
  refine ⟨f, Units.ext (hf 0), Units.ext (hf 1), hs, ?_⟩
  rw [map_sub, ← halfPower_sub_inv A, ← hs]
  simp [RingHom.toMonoidHom_eq_coe]

end LowDimensionalTopology.OoguriVafa

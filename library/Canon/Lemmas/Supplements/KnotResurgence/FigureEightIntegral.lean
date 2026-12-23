/-
The integrality of the q-series of the figure-eight knot.
-/
import Canon.Lemmas.Supplements.KnotResurgence.RationalSeries
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightSeries

/-!
# The coefficients of the q-series of the figure-eight knot

The q-series `G⁰` and `G¹` of Garoufalidis, Gu and Mariño have integral coefficients.

## Main results

* `Supplements.FigureEight.seriesZero_mem_range`
* `Supplements.FigureEight.seriesOne_mem_range`
* `Supplements.FigureEight.descendant`: the two series with coefficients in `ℚ`.
-/

noncomputable section

open scoped Matrix

namespace Supplements.FigureEight

open FurtherTheorems.StateIntegral.FigureEight

/-- The extension of the coefficients of Laurent series from `ℤ` to `ℂ`. -/
def ofInt : LaurentSeries ℤ →+* LaurentSeries ℂ where
  toFun x := x.map (Int.castRingHom ℂ)
  map_one' := HahnSeries.map_one (Int.castRingHom ℂ).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (Int.castRingHom ℂ : ℤ →ₙ+* ℂ)
  map_zero' := HahnSeries.map_zero (Int.castRingHom ℂ : ZeroHom ℤ ℂ)
  map_add' _ _ := HahnSeries.map_add (Int.castRingHom ℂ : ℤ →+ ℂ)

/-- A Laurent series comes from one over `ℤ` as soon as its coefficients are integers. -/
theorem mem_range_ofInt {x : LaurentSeries ℂ} :
    x ∈ ofInt.range ↔ ∀ g, ∃ n : ℤ, (n : ℂ) = x.coeff g := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ g
    exact ⟨x.coeff g, rfl⟩
  · choose f hf using h
    refine ⟨⟨f, x.isPWO_support.mono fun g hg => ?_⟩, HahnSeries.ext (funext hf)⟩
    rw [HahnSeries.mem_support, ← hf, Int.cast_ne_zero]
    exact hg

/-- The power series with integral coefficients. -/
abbrev intPowerSeries : Subring (PowerSeries ℂ) := (PowerSeries.map (Int.castRingHom ℂ)).range

/-- A power series with integral coefficients, as a Laurent series. -/
theorem ofPowerSeries_mem_range {f : PowerSeries ℂ} (hf : f ∈ intPowerSeries) :
    HahnSeries.ofPowerSeries ℤ ℂ f ∈ ofInt.range := by
  obtain ⟨f, rfl⟩ := hf
  refine mem_range_ofInt.2 fun g => ?_
  rw [PowerSeries.coeff_coe]
  split_ifs
  · exact ⟨0, Int.cast_zero⟩
  · exact ⟨_, rfl⟩

/-- The inverse of a power series with integral coefficients and the constant term `1`. -/
theorem inv_mem_intPowerSeries {f : PowerSeries ℂ} (hf : f ∈ intPowerSeries)
    (h1 : f.constantCoeff = 1) : f⁻¹ ∈ intPowerSeries := by
  obtain ⟨f, rfl⟩ := hf
  have h : f.constantCoeff = (1 : ℤˣ) := by
    have h2 : ((f.constantCoeff : ℤ) : ℂ) = 1 := h1
    exact_mod_cast h2
  refine ⟨PowerSeries.invOfUnit f 1, (PowerSeries.eq_inv_iff_mul_eq_one (by simp [h1])).2 ?_⟩
  rw [← map_mul, PowerSeries.invOfUnit_mul f 1 h, map_one]

/-- The variable. -/
theorem X_mem_intPowerSeries : PowerSeries.X ∈ intPowerSeries := ⟨PowerSeries.X, by simp⟩

/-- The geometric series. -/
theorem one_sub_X_pow_inv_mem (n : ℕ) :
    (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℂ)⁻¹ ∈ intPowerSeries :=
  inv_mem_intPowerSeries (sub_mem (one_mem _) (pow_mem X_mem_intPowerSeries _)) (by simp)

/-- The inverses of the products of the `1 - q ^ j`. -/
theorem pochhammer_inv_mem (n : ℕ) : (pochhammer n)⁻¹ ∈ intPowerSeries :=
  inv_mem_intPowerSeries (prod_mem fun _ _ =>
    sub_mem (one_mem _) (pow_mem X_mem_intPowerSeries _)) (constantCoeff_pochhammer n)

/-- The factors of the terms of `G¹`. -/
theorem derivativeFactor_mem (n : ℕ) : derivativeFactor n ∈ intPowerSeries := by
  refine add_mem (sub_mem (one_mem _) (mul_mem (ofNat_mem _ 4) ?_)) (mul_mem (ofNat_mem _ 2)
    (sum_mem fun j _ => mul_mem (add_mem (one_mem _) (pow_mem X_mem_intPowerSeries _))
      (one_sub_X_pow_inv_mem j)))
  exact ⟨PowerSeries.mk fun k => (k.divisors.card : ℤ), PowerSeries.ext fun n => by simp⟩

/-- The powers of `q`. -/
theorem single_mem_range_ofInt (n : ℤ) : (HahnSeries.single n 1 : LaurentSeries ℂ) ∈ ofInt.range :=
  ⟨HahnSeries.single n 1, (HahnSeries.map_single (Int.castRingHom ℂ : ZeroHom ℤ ℂ)).trans (by simp)⟩

/-- A sum of power series with integral coefficients times powers of `q`. -/
theorem hsum_shiftedFamily_mem_range {e : ℕ → ℤ} (he : Filter.Tendsto e .atTop .atTop)
    {c : ℕ → PowerSeries ℂ} (hc : ∀ n, c n ∈ intPowerSeries) :
    (shiftedFamily e he c).hsum ∈ ofInt.range := by
  refine mem_range_ofInt.2 fun g => ?_
  rw [HahnSeries.SummableFamily.coeff_hsum]
  refine finsum_induction (fun x : ℂ => ∃ n : ℤ, (n : ℂ) = x) ⟨0, Int.cast_zero⟩ ?_ fun n =>
    mem_range_ofInt.1 (mul_mem (single_mem_range_ofInt _) (ofPowerSeries_mem_range (hc n))) g
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, Int.cast_add _ _⟩

/-- **The series `G⁰` has integral coefficients.** -/
theorem seriesZero_mem_range (m : ℤ) : seriesZero m ∈ ofInt.range :=
  hsum_shiftedFamily_mem_range _ fun n =>
    mul_mem (pow_mem (neg_mem (one_mem _)) n) (pow_mem (pochhammer_inv_mem n) 2)

/-- **The series `G¹` has integral coefficients.** -/
theorem seriesOne_mem_range (m : ℤ) : seriesOne m ∈ ofInt.range :=
  hsum_shiftedFamily_mem_range _ fun n =>
    mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) n) (pow_mem (pochhammer_inv_mem n) 2))
      (add_mem (mul_mem (ofNat_mem _ 2) (intCast_mem _ m)) (derivativeFactor_mem n))

theorem exists_extend_eq {x : LaurentSeries ℂ} (hx : x ∈ ofInt.range) : ∃ y, extend y = x := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨x.map (Int.castRingHom ℚ), HahnSeries.ext (funext fun n => Rat.cast_intCast (x.coeff n))⟩

/-- The q-series `G⁰` and `G¹` with coefficients in `ℚ`. -/
def descendant : Fin 2 → ℤ → LaurentSeries ℚ :=
  ![fun k => (exists_extend_eq (seriesZero_mem_range k)).choose,
    fun k => (exists_extend_eq (seriesOne_mem_range k)).choose]

/-- The series `G⁰`. -/
theorem extend_descendant_zero (k : ℤ) : extend (descendant 0 k) = seriesZero k :=
  (exists_extend_eq (seriesZero_mem_range k)).choose_spec

/-- The series `G¹`. -/
theorem extend_descendant_one (k : ℤ) : extend (descendant 1 k) = seriesOne k :=
  (exists_extend_eq (seriesOne_mem_range k)).choose_spec

end Supplements.FigureEight

end

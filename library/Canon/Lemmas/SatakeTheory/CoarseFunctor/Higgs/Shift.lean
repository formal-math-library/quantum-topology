/-
Nilpotent changes of the variable of power series and Laurent series.
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Nilpotent changes of the variable

If a point of a curve moves by a nilpotent function `c`, the expansions at this point are power
series in `X + c`.  As `X + c` is invertible among the Laurent series, this is a map of Laurent
series, too.

## Main result

* `SatakeTheory.CoarseFunctor.exists_shift`
-/

noncomputable section

universe u

open scoped PowerSeries LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- **A nilpotent change of the variable** of power series and Laurent series. -/
theorem exists_shift {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') {c : R'} (hc : IsNilpotent c) :
    ∃ (ψ : R⟦X⟧ →ₐ[k] R'⟦X⟧) (ψ' : R⸨X⸩ →ₐ[k] R'⸨X⸩),
      ψ'.comp (LaurentSeries.ofPowerSeriesAlgHom k R) =
        (LaurentSeries.ofPowerSeriesAlgHom k R').comp ψ ∧
      (∀ a, ψ (PowerSeries.C a) = PowerSeries.C (φ a)) ∧
      ψ PowerSeries.X = PowerSeries.X + PowerSeries.C c ∧
      ∀ n, c ^ (n + 1) = 0 → ψ' (HahnSeries.single (-1) 1) =
        ∑ i ∈ Finset.range (n + 1), HahnSeries.single (-(i + 1 : ℤ)) ((-c) ^ i) := by
  have h0 : PowerSeries.HasSubst (PowerSeries.X + PowerSeries.C c : R'⟦X⟧) := by
    change IsNilpotent (PowerSeries.constantCoeff (PowerSeries.X + PowerSeries.C c))
    simpa using hc
  let ψ : R⟦X⟧ →ₐ[k] R'⟦X⟧ :=
    ((PowerSeries.substAlgHom h0 : R'⟦X⟧ →ₐ[R'] R'⟦X⟧).restrictScalars k).comp
      (PowerSeries.mapAlgHom φ)
  have hX : ψ PowerSeries.X = PowerSeries.X + PowerSeries.C c := by
    simp [ψ, PowerSeries.mapAlgHom_apply, PowerSeries.substAlgHom_X]
  have hC (a : R) : ψ (PowerSeries.C a) = PowerSeries.C (φ a) := by
    simpa [ψ, PowerSeries.mapAlgHom_apply] using
      (PowerSeries.substAlgHom h0 : R'⟦X⟧ →ₐ[R'] R'⟦X⟧).commutes (φ a)
  -- The image of `X` is invertible among the Laurent series.
  let g : R⟦X⟧ →ₐ[k] R'⸨X⸩ := (LaurentSeries.ofPowerSeriesAlgHom k R').comp ψ
  have h1 : g PowerSeries.X = HahnSeries.single 1 1 + HahnSeries.single 0 c := by
    change HahnSeries.ofPowerSeries ℤ R' (ψ PowerSeries.X) = _
    rw [hX, map_add, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  have h2 (i : ℕ) : g PowerSeries.X * HahnSeries.single (-(i + 1 : ℤ)) ((-c) ^ i) =
      HahnSeries.single (-i : ℤ) ((-c) ^ i) -
        HahnSeries.single (-(i + 1 : ℕ) : ℤ) ((-c) ^ (i + 1)) := by
    rw [h1, add_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, zero_add,
      pow_succ', neg_mul, HahnSeries.single_neg, sub_neg_eq_add]
    congr 3
    ring
  have h3 (n : ℕ) (hn : c ^ (n + 1) = 0) : g PowerSeries.X *
      ∑ i ∈ Finset.range (n + 1), HahnSeries.single (-(i + 1 : ℤ)) ((-c) ^ i) = 1 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h2 i,
      Finset.sum_range_sub' fun i : ℕ => HahnSeries.single (-i : ℤ) ((-c) ^ i), neg_pow c (n + 1),
      hn]
    simp
  obtain ⟨m, hm⟩ := hc
  have h4 : IsUnit (g PowerSeries.X) :=
    .of_mul_eq_one _ (h3 m (by rw [pow_succ, hm, zero_mul]))
  have h5 (y : Submonoid.powers (PowerSeries.X : R⟦X⟧)) : IsUnit (g y) := by
    obtain ⟨_, n, rfl⟩ := y
    simpa using h4.pow n
  have h6 (f : R⟦X⟧) : IsLocalization.lift h5 (HahnSeries.ofPowerSeries ℤ R f) = g f :=
    IsLocalization.lift_eq (S := R⸨X⸩) h5 f
  let ψ' : R⸨X⸩ →ₐ[k] R'⸨X⸩ :=
    { IsLocalization.lift h5 with
      commutes' := fun a => (congrArg (IsLocalization.lift h5)
        ((LaurentSeries.ofPowerSeriesAlgHom k R).commutes a).symm).trans
          ((h6 _).trans (g.commutes a)) }
  refine ⟨ψ, ψ', AlgHom.ext h6, hC, hX, fun n hn => h4.mul_left_cancel (Eq.trans ?_ (h3 n hn).symm)⟩
  rw [← h6]
  refine (map_mul ψ' _ _).symm.trans ?_
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp

end SatakeTheory.CoarseFunctor

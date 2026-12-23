/-
The series of a surgered manifold against its torsion.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.CentredSurgery

/-!
# The series of a surgered manifold against any fraction which is its torsion

The rules for the torsions carry the torsion of the exterior of a closed braid to that of a
surgered manifold, and the rules for the values do the same for the series.  So in `T = t^{1/2}`
the series along a class is, up to a signed power of `T`, the image of the torsion, whatever the
first Betti number.

## Main results

* `SeibergWitten.TorsionSide.exists_doubleHom_alexander_eq`: the Alexander polynomial in `T`.
* `SeibergWitten.TorsionSide.exists_mul_doubledSeries_eq_of_torsion`: the comparison.
-/

open GroupRing AddMonoidAlgebra
open scoped LaurentPolynomial
open LaurentPolynomial (T)

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The Alexander polynomial of a closed braid in `T` is the Conway polynomial at `T - T⁻¹` up to
a unit. -/
theorem exists_doubleHom_alexander_eq {n : ℕ} [NeZero n] (β : Braid.BraidGroup n) :
    ∃ (a : ℤ) (σ : ℤˣ), doubleHom (Burau.alexander β) = HahnSeries.single a (σ : ℤ) *
      Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
        (Burau.conwayPolynomial β) := by
  have h := congrArg seriesHom (Burau.aeval_conwayPolynomial β)
  rw [map_mul, seriesHom_mapDomain_two, ← Polynomial.aeval_algHom_apply, seriesHom_sub 1] at h
  change Polynomial.aeval (Centring.factor 1) _ = _ at h
  split_ifs at h
  · refine ⟨0, 1, ?_⟩
    rw [map_one, one_mul] at h
    rw [Units.val_one, ← h, Centring.factor]
    exact (one_mul _).symm
  · refine ⟨-1, -1, ?_⟩
    rw [map_neg, T, seriesHom_single] at h
    rw [← show Centring.factor 1 = HahnSeries.single 1 1 - HahnSeries.single (-1) 1 from rfl, h,
      ← mul_assoc, mul_neg, HahnSeries.single_mul_single, Units.val_neg, Units.val_one,
      ← HahnSeries.single_neg, neg_mul, one_mul, neg_neg]
    exact (one_mul _).symm

/-- **The series of the manifold against its torsion.**  Under the rules for the torsion, if
`τM s = x` and the centred value times the factors is that of a surgery, then in `T` the series
times `s` is, up to a signed power of `T` and the common factor, `x`. -/
theorem exists_mul_doubledSeries_eq_of_torsion {K : Type*} [CommRing K] [IsDomain K]
    (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {n : ℕ} [NeZero n] (β : Braid.BraidGroup n)
    {cores cable : List ℤ} (hl : ∀ a ∈ cores ++ cable, a ≠ 0) {s x : ℤ[T;T⁻¹]} {τA τL τM : K}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (T 1) - 1) =
      ((ε : ℤ) : K) * θ (T k) * θ (Burau.alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : K) * θ (T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator cores) = ((ε : ℤ) : K) * θ (T k) * τL)
    (hτM : τM * θ s = θ x) {c : ℤ} {N W : LaurentSeries ℤ} {ε₀ σ₀ : ℤˣ}
    (hN : N * Centring.factor 1 = HahnSeries.single 0 (ε₀ : ℤ))
    (hX : ((cores ++ cable).map Centring.factor).prod * (HahnSeries.single c 1 * W) =
      HahnSeries.single 0 (σ₀ : ℤ) * (N *
        Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
          (Burau.conwayPolynomial β))) :
    ∃ P : LaurentSeries ℤ, P ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
      P * (doubleHom s * W) = HahnSeries.single k (σ : ℤ) * (P * doubleHom x) := by
  obtain ⟨e₁, k₁, h₁⟩ := hA
  obtain ⟨e₂, k₂, h₂⟩ := hcable
  obtain ⟨e₃, k₃, h₃⟩ := hsurg
  have hC : ∀ (e k : ℤ), θ (single k e) = (e : K) * θ (T k) := fun e k => by
    rw [← map_intCast θ e, ← map_mul]
    exact congrArg θ (by rw [LaurentPolynomial.single_eq_C_mul_T]; simp)
  have key : single k₂ (e₂ : ℤ) * (x * (listDenominator (cores ++ cable) * (T 1 - 1))) =
      single (k₃ + k₁) ((e₃ : ℤ) * e₁) * (s * Burau.alexander β) := by
    apply hθ
    rw [map_mul θ, map_mul θ, map_mul θ, map_mul θ, map_mul θ, hC, hC, LaurentPolynomial.T_add,
      listDenominator_append, map_mul θ, map_mul θ, map_sub θ, map_one θ, Int.cast_mul]
    linear_combination ((e₃ : ℤ) : K) * θ (T k₃) * θ s * h₁ -
      ((e₃ : ℤ) : K) * θ (T k₃) * θ s * (θ (T 1) - 1) * h₂ +
      ((e₂ : ℤ) : K) * θ (T k₂) * θ s * θ (listDenominator cable) * (θ (T 1) - 1) * h₃ -
      ((e₂ : ℤ) : K) * θ (T k₂) * θ (listDenominator cores) * θ (listDenominator cable) *
        (θ (T 1) - 1) * hτM
  obtain ⟨a, u, hu⟩ := exists_doubleHom_alexander_eq β
  have hkey := congrArg doubleHom key
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_sub, map_one, T, doubleHom_single,
    doubleHom_single, doubleHom_single, doubleHom_listDenominator, hu] at hkey
  set C := Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
    (Burau.conwayPolynomial β)
  set F := ((cores ++ cable).map Centring.factor).prod with hF
  have h1 : HahnSeries.single (2 * 1 : ℤ) (1 : ℤ) - 1 =
      HahnSeries.single 1 1 * Centring.factor 1 := by
    simp only [Centring.factor, mul_sub, HahnSeries.single_mul_single, mul_one]
    rfl
  rw [h1] at hkey
  refine ⟨F * Centring.factor 1, mul_ne_zero (List.prod_ne_zero fun h => ?_)
    (Centring.factor_ne_zero one_ne_zero),
    2 * k₂ + (cores ++ cable).sum + 1 - (2 * (k₃ + k₁) + a) - c,
    σ₀ * ε₀ * e₂ * (e₃ * e₁ * u), ?_⟩
  · obtain ⟨l, hl', h0⟩ := List.mem_map.1 h
    exact Centring.factor_ne_zero (hl l hl') h0
  refine mul_left_cancel₀ (HahnSeries.single_ne_zero (a := 2 * (k₃ + k₁) + a + c)
    (r := ((e₃ * e₁ * u : ℤˣ) : ℤ)) (Units.ne_zero _)) ?_
  have hl' : HahnSeries.single (2 * (k₃ + k₁) + a + c) ((e₃ * e₁ * u : ℤˣ) : ℤ) =
      HahnSeries.single (2 * (k₃ + k₁)) ((e₃ : ℤ) * e₁) * HahnSeries.single a (u : ℤ) *
        HahnSeries.single c (1 : ℤ) := by
    simp [HahnSeries.single_mul_single]
  have hr : HahnSeries.single (2 * (k₃ + k₁) + a + c) ((e₃ * e₁ * u : ℤˣ) : ℤ) *
      HahnSeries.single (2 * k₂ + (cores ++ cable).sum + 1 - (2 * (k₃ + k₁) + a) - c)
        ((σ₀ * ε₀ * e₂ * (e₃ * e₁ * u) : ℤˣ) : ℤ) =
      HahnSeries.single 0 (σ₀ : ℤ) * HahnSeries.single 0 (ε₀ : ℤ) *
        (HahnSeries.single (2 * k₂) (e₂ : ℤ) * HahnSeries.single (cores ++ cable).sum (1 : ℤ) *
          HahnSeries.single 1 (1 : ℤ)) := by
    simp only [HahnSeries.single_mul_single, ← Units.val_mul, mul_one, zero_add]
    congr 2
    · ring
    · rw [mul_comm, mul_assoc (σ₀ * ε₀ * e₂), Int.units_mul_self, mul_one]
  rw [← mul_assoc (HahnSeries.single _ ((e₃ * e₁ * u : ℤˣ) : ℤ)) (HahnSeries.single _ _), hr, hl']
  linear_combination (HahnSeries.single (2 * (k₃ + k₁)) ((e₃ : ℤ) * e₁) *
      HahnSeries.single a (u : ℤ) * doubleHom s * Centring.factor 1) * hX +
    (HahnSeries.single (2 * (k₃ + k₁)) ((e₃ : ℤ) * e₁) * HahnSeries.single a (u : ℤ) *
      HahnSeries.single 0 (σ₀ : ℤ) * doubleHom s * C) * hN -
    (HahnSeries.single 0 (σ₀ : ℤ) * HahnSeries.single 0 (ε₀ : ℤ)) * hkey

end SeibergWitten.TorsionSide

end

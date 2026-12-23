import Canon.Lemmas.MainEquivalence.GenusOne.CentralTwist
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.TruncatedDisc

/-!
# The members of a submersive family include its twists

A torsor over a curve, twisted along a central tangent vector with a parameter on a truncated disc,
is a member of every submersive family that contains the torsor.

## Main results

* `SatakeTheory.CoarseFunctor.IsSubmersive.exists_hom_centralTwist`
-/

noncomputable section

open ClassicalLanglands.BunG HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.OneLabel.TruncatedDisc

variable {R : Type u} [CommRing R] {m : ℕ}

theorem truncate_surjective {n : ℕ} (hnm : n ≤ m) :
    Function.Surjective (truncate (R := R) hnm) := fun a ↦ by
  obtain ⟨f, rfl⟩ := ofSeries_surjective a
  exact ⟨_, truncate_ofSeries _ f⟩

/-- The truncation by one power is a thickening of square zero. -/
theorem ker_truncate_sq (hm : m ≠ 0) :
    RingHom.ker (truncate (R := R) m.le_succ).toRingHom ^ 2 = ⊥ := by
  have h (a) (ha : truncate (R := R) m.le_succ a = 0) : ∃ b, a = coord R (m + 1) ^ m * b := by
    obtain ⟨f, rfl⟩ := ofSeries_surjective a
    obtain ⟨g, rfl⟩ : PowerSeries.X ^ m ∣ f := PowerSeries.X_pow_dvd_iff.2 fun i hi ↦ by
      rw [← coeff_ofSeries hi, ← truncate_ofSeries m.le_succ, ha, map_zero]
    exact ⟨ofSeries g, by rw [map_mul, map_pow, ofSeries_X]⟩
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  obtain ⟨a, rfl⟩ := h a ha
  obtain ⟨b, rfl⟩ := h b hb
  rw [mul_mul_mul_comm, ← pow_add, coord_pow_eq_zero (by omega), zero_mul]
  exact zero_mem _

theorem coeff_coord_pow_eq {n : ℕ} (hn : n < m) (i : ℕ) :
    coeff n (coord R m ^ i) = if i = n then 1 else 0 := by
  rw [← ofSeries_X, ← map_pow, coeff_ofSeries hn, PowerSeries.coeff_X_pow]
  exact if_congr eq_comm rfl rfl

/-- A truncated polynomial is the sum of its terms. -/
theorem sum_coeff_smul (a : TruncatedDisc R m) :
    ∑ i ∈ Finset.range m, coeff i a • coord R m ^ i = a := by
  refine ext_coeff fun n hn ↦ ?_
  simp only [map_sum, map_smul, coeff_coord_pow_eq hn, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hn)]

theorem isNilpotent_coord : IsNilpotent (coord R m) :=
  ⟨m, coord_pow_eq_zero le_rfl⟩

end SatakeTheory.OneLabel.TruncatedDisc

namespace SatakeTheory.CoarseFunctor

open OneLabel OneLabel.TruncatedDisc

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {C : TwoChartCurve k} [CommRing R] [Algebra k R] [Algebra.FormallySmooth k R] {μ : H →ₗ[k] k}
  {ζ : PointDerivation k H} {T : TwoChartTorsor H C R} {U₀ : TwoChartTorsor H C k} {z : R →ₐ[k] k}

/-- **A submersive family contains the twists** of its members along central tangent vectors. -/
theorem IsSubmersive.exists_hom_centralTwist (hμ : IsNormalizedIntegral μ) (hT : IsSubmersive T)
    (q : TwoChartTorsor.Hom z T U₀) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) (h : C.A) (m : ℕ)
    {U : TwoChartTorsor H C (TruncatedDisc k (m + 1))}
    (c : TwoChartTorsor.Hom (Algebra.ofId k _) U₀ U) :
    ∃ φ : R →ₐ[k] TruncatedDisc k (m + 1),
      Nonempty (TwoChartTorsor.Hom φ T (centralTwist U hζ h isNilpotent_coord)) := by
  induction m with
  | zero =>
    obtain ⟨e⟩ := nonempty_hom_centralTwist_zero U hζ h isNilpotent_coord
      (by simpa using coord_pow_eq_zero (R := k) (m := 1) le_rfl)
    exact ⟨_, ⟨e.comp (c.comp q)⟩⟩
  | succ m ih =>
    obtain ⟨U', ⟨c'⟩⟩ := U₀.exists_hom (Algebra.ofId k (TruncatedDisc k (m + 1)))
    obtain ⟨φ₀, ⟨f⟩⟩ := ih c'
    obtain ⟨p, -⟩ := c.exists_factor (χ := truncate (m + 1).le_succ) (Subsingleton.elim _ _) c'
    obtain ⟨p'⟩ := nonempty_hom_centralTwist p hζ h isNilpotent_coord isNilpotent_coord
      (truncate_coord _)
    obtain ⟨φ, F, -⟩ := hT.exists_lift hμ p' (truncate_surjective _)
      (ker_truncate_sq m.succ_ne_zero) f
    exact ⟨φ, ⟨F⟩⟩

end SatakeTheory.CoarseFunctor

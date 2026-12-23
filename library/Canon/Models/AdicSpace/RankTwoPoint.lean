import Canon.AlgebraicGeometry.Adic.ValuedSpace.Sanity
import Canon.Lemmas.HuberRing.NonarchimedeanField
import Canon.Models.SheafyHuberPairs
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# A point with a valuation of rank two

Over the complete nonarchimedean field `k = ℚ((X))` the valuation subring of the power series
whose constant coefficient is `2`-integral gives a continuous valuation `w` of `k` of rank two.
The one-point space with ring of sections `k` and valuation `w` is an object of the category
`(V)` over `k`. It lacks the generisation of `w`, the `X`-adic norm, so it is no adic spectrum.

## Main definitions

* `AlgebraicGeometry.ValuedSpaceOver.Test.RankTwoPoint.space`: the object of `(V)` over `k`.
-/

noncomputable section

open Filter Topology
open scoped Valued LaurentSeries PowerSeries WithZero
open WithZero

namespace AlgebraicGeometry.ValuedSpaceOver.Test.RankTwoPoint

/-- The `X`-adic valuation of `ℚ((X))` has rank one. -/
theorem nonempty_rankOne : Nonempty (Valuation.RankOne (Valued.v : Valuation ℚ⸨X⸩ ℤᵐ⁰)) := by
  have : (Valued.v : Valuation ℚ⸨X⸩ ℤᵐ⁰).IsNontrivial := by
    refine ⟨⟨HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X, ?_, ?_⟩⟩
    all_goals
      have := LaurentSeries.valuation_X_pow ℚ 1
      rw [pow_one] at this
      rw [this]
      decide
  have : (Valued.v : Valuation ℚ⸨X⸩ ℤᵐ⁰).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
  exact ⟨Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two⟩

/-- A rank one structure on the `X`-adic valuation of `ℚ((X))`. -/
abbrev rankOne : Valuation.RankOne (Valued.v : Valuation ℚ⸨X⸩ ℤᵐ⁰) :=
  nonempty_rankOne.some

/-- `ℚ((X))` as a normed field with its `X`-adic absolute value. -/
abbrev normedField : NontriviallyNormedField ℚ⸨X⸩ :=
  letI := rankOne
  Valued.toNontriviallyNormedField _ _

attribute [local instance] rankOne normedField

/-- The `X`-adic absolute value is ultrametric. -/
theorem isUltrametricDist : IsUltrametricDist ℚ⸨X⸩ :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (Valued.isNonarchimedean_norm ℚ⸨X⸩ ℤᵐ⁰)

attribute [local instance] isUltrametricDist

/-- The power series whose constant coefficient is `2`-integral, as a subring of `ℚ((X))`. -/
def integerSubring : Subring ℚ⸨X⸩ :=
  ((SheafyHuberPairs.valuationSubring₂.toSubring.comap (Rat.castHom ℚ_[2])).comap
    (PowerSeries.constantCoeff (R := ℚ))).map (HahnSeries.ofPowerSeries ℤ ℚ)

/-- A series of `integerSubring` has norm at most `1`. -/
theorem norm_le_one_of_mem {f : ℚ⸨X⸩} (hf : f ∈ integerSubring) : ‖f‖ ≤ 1 := by
  obtain ⟨F, -, rfl⟩ := hf
  exact (Valued.toNormedField.norm_le_one_iff).2
    ((LaurentSeries.val_le_one_iff_eq_coe ℚ _).2 ⟨F, rfl⟩)

/-- A series of norm less than `1` lies in `integerSubring`. -/
theorem mem_of_norm_lt_one {f : ℚ⸨X⸩} (hf : ‖f‖ < 1) : f ∈ integerSubring := by
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe ℚ f).1
    ((Valued.toNormedField.norm_le_one_iff).1 hf.le)
  refine ⟨F, ?_, hF⟩
  have h0 : PowerSeries.constantCoeff (R := ℚ) F = 0 := by
    by_contra h
    have hu : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)
    obtain ⟨u, rfl⟩ := hu
    have h1 : ‖(HahnSeries.ofPowerSeries ℤ ℚ ↑u⁻¹ : ℚ⸨X⸩)‖ ≤ 1 :=
      (Valued.toNormedField.norm_le_one_iff).2
        ((LaurentSeries.val_le_one_iff_eq_coe ℚ _).2 ⟨_, rfl⟩)
    have h2 : (HahnSeries.ofPowerSeries ℤ ℚ ↑u : ℚ⸨X⸩) * HahnSeries.ofPowerSeries ℤ ℚ ↑u⁻¹ =
        1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 := congrArg norm h2
    rw [norm_mul, norm_one, show (HahnSeries.ofPowerSeries ℤ ℚ ↑u : ℚ⸨X⸩) = f from hF] at h3
    nlinarith [norm_nonneg f, norm_nonneg (HahnSeries.ofPowerSeries ℤ ℚ ↑u⁻¹ : ℚ⸨X⸩)]
  show Rat.castHom ℚ_[2] (PowerSeries.constantCoeff (R := ℚ) F) ∈
    SheafyHuberPairs.valuationSubring₂
  rw [h0, map_zero]
  exact zero_mem _

/-- The valuation subring of the power series with `2`-integral constant coefficient. -/
def valuationSubring : ValuationSubring ℚ⸨X⸩ :=
  { integerSubring with
    mem_or_inv_mem' := fun f => by
      rcases lt_trichotomy ‖f‖ 1 with h | h | h
      · exact Or.inl (mem_of_norm_lt_one h)
      · obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe ℚ f).1
          ((Valued.toNormedField.norm_le_one_iff).1 h.le)
        obtain ⟨G, hG⟩ := (LaurentSeries.val_le_one_iff_eq_coe ℚ f⁻¹).1
          ((Valued.toNormedField.norm_le_one_iff).1 (by rw [norm_inv, h, inv_one]))
        have hf0 : f ≠ 0 := fun h0 => by simp [h0] at h
        have hFG : F * G = 1 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
          rw [map_mul, map_one]
          exact (congrArg₂ (· * ·) hF hG).trans (mul_inv_cancel₀ hf0)
        have hc : PowerSeries.constantCoeff (R := ℚ) F * PowerSeries.constantCoeff (R := ℚ) G =
            1 := by
          rw [← map_mul, hFG, map_one]
        rcases SheafyHuberPairs.valuationSubring₂.mem_or_inv_mem
          ((Rat.castHom ℚ_[2]) (PowerSeries.constantCoeff (R := ℚ) F)) with h' | h'
        · exact Or.inl ⟨F, h', hF⟩
        · refine Or.inr ⟨G, ?_, hG⟩
          rw [inv_eq_of_mul_eq_one_right (by rw [← map_mul, hc, map_one])] at h'
          exact h'
      · exact Or.inr (mem_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)) }

/-- The valuation of rank two. -/
def valuation : Valuation ℚ⸨X⸩ valuationSubring.ValueGroup :=
  valuationSubring.valuation

/-- A value at most `1` gives a norm at most `1`. -/
theorem norm_le_one_of_valuation_le_one {f : ℚ⸨X⸩} (hf : valuation f ≤ 1) : ‖f‖ ≤ 1 :=
  norm_le_one_of_mem ((valuationSubring.valuation_le_one_iff f).1 hf)

/-- The constant `2` has value less than `1`, although its norm is `1`. -/
theorem valuation_two_lt_one : valuation 2 < 1 := by
  by_contra h
  have hinv : valuation (2 : ℚ⸨X⸩)⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 h)
  obtain ⟨F, hF, hF2⟩ := (valuationSubring.valuation_le_one_iff _).1 hinv
  have hF' : F = PowerSeries.C (2⁻¹ : ℚ) := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
    rw [hF2, HahnSeries.ofPowerSeries_C, map_inv₀, map_ofNat]
  have hF0 : ‖((PowerSeries.constantCoeff (R := ℚ) F : ℚ) : ℚ_[2])‖ ≤ 1 := hF
  rw [hF', PowerSeries.constantCoeff_C, Rat.cast_inv, Rat.cast_ofNat, norm_inv,
    SheafyHuberPairs.norm_two, inv_inv] at hF0
  norm_num at hF0

/-- The constant `2` has norm at least `1`. -/
theorem one_le_norm_two : 1 ≤ ‖(2 : ℚ⸨X⸩)‖ := by
  by_contra hlt
  have h20 : (2 : ℚ⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ ℚ⸨X⸩) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have h2 : ‖(2 : ℚ⸨X⸩)⁻¹‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2
    ((LaurentSeries.val_le_one_iff_eq_coe ℚ _).2 ⟨PowerSeries.C (2⁻¹ : ℚ), by
      rw [← map_ofNat (algebraMap ℚ ℚ⸨X⸩), ← map_inv₀]
      simp⟩)
  rw [norm_inv] at h2
  exact absurd h2 (not_le.2 (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h20, not_le.1 hlt⟩))

/-- The sets `{f | |f| < γ}` of the valuation are open: they are additive subgroups containing a
ball. -/
theorem isOpen_valuation_lt (γ : valuationSubring.ValueGroupˣ) :
    IsOpen {f | valuation f < γ} := by
  obtain ⟨g, hg⟩ := valuationSubring.valuation_surjective (γ : valuationSubring.ValueGroup)
  have hg0 : g ≠ 0 := fun h => γ.ne_zero (by rw [← hg, h, map_zero])
  rw [Metric.isOpen_iff]
  intro f hf
  refine ⟨‖g‖, norm_pos_iff.2 hg0, fun f' hf' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hf'
  have hd : valuation (f' - f) < γ := by
    have h1 : ‖(f' - f) / g‖ < 1 := by
      rwa [norm_div, div_lt_one (norm_pos_iff.2 hg0)]
    have h2 : valuation ((f' - f) / g) < 1 := by
      rw [← not_le]
      intro h
      by_cases h0 : (f' - f) / g = 0
      · rw [h0, map_zero] at h
        exact absurd h (by simp)
      · have h3 := norm_le_one_of_valuation_le_one (f := ((f' - f) / g)⁻¹)
          (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
        rw [norm_inv] at h3
        exact absurd h3 (not_le.2 (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, h1⟩))
    have hg' : valuation g = γ := hg
    rwa [map_div₀, hg', div_lt_one₀ (zero_lt_iff.2 γ.ne_zero)] at h2
  have := valuation.map_add_lt (x := f' - f) (y := f) hd hf
  simpa using this

/-- The one-point space with ring of sections `ℚ((X))` and the valuation of rank two on its
stalk. -/
def space : ValuedSpaceOver.{0, 0} ℚ⸨X⸩ :=
  ofFunctions ℚ⸨X⸩ PUnit ℚ⸨X⸩
    (by rw [IsUniformAddGroup.rightUniformSpace_eq (G := ℚ⸨X⸩)]; infer_instance)
    valuation isOpen_valuation_lt

/-- The Huber pair of `ℚ((X))` and the valuation subring of the valuation of rank two. Its adic
spectrum has two points: this valuation and its generisation, the `X`-adic norm. -/
def huberPair : HuberPair ℚ⸨X⸩ where
  isHuberRing := (NonarchimedeanField.huberPair (K := ℚ⸨X⸩)).isHuberRing
  plus := valuationSubring.toSubring
  isRingOfIntegralElements := by
    refine ⟨?_, (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := valuationSubring) ℚ⸨X⸩).mp
      inferInstance, fun f hf => NonarchimedeanField.mem_powerBounded_iff.2
        (norm_le_one_of_mem hf)⟩
    refine Metric.isOpen_iff.2 fun f hf => ⟨1, one_pos, fun g hg => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    simpa using valuationSubring.toSubring.add_mem (mem_of_norm_lt_one hg) hf

end AlgebraicGeometry.ValuedSpaceOver.Test.RankTwoPoint

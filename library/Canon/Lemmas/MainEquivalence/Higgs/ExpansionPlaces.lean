import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExpansionResidue

/-!
# The place of an expansion

An embedding of the function field of a curve in the Laurent series whose image contains the
variable gives a place of the curve: the functions there are regular if their expansions have no
pole, and residues are coefficients of degree `-1`.

## Main results

* `CurveField.exists_place_of_expansion`
* `CurveField.exists_smul_D_eq_of_expansion`
-/

open AlgebraicSet KaehlerDifferential LaurentSeries SatakeTheory.CoarseFunctor
open scoped PowerSeries

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsCurveField k K]
  {e : K →+* k⸨X⸩} (he : ∀ c, e (algebraMap k K c) = HahnSeries.C c) {π : K}
  (heπ : e π = HahnSeries.single 1 1)

include he heπ

/-- **The place of an expansion.** -/
theorem exists_place_of_expansion : ∃ P : Place k K, ord P π = 1 ∧
    ∀ f, f ∈ P.ring ↔ ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f := by
  let W : ValuationSubring K := (Valued.v (R := k⸨X⸩)).valuationSubring.comap e
  have hW (f : K) : f ∈ W ↔ ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f :=
    LaurentSeries.val_le_one_iff_eq_coe k (e f)
  have hX : (PowerSeries.X : k⟦X⟧) = e π := by rw [heπ, PowerSeries.coe_X]
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at heπ
    exact HahnSeries.single_ne_zero one_ne_zero heπ.symm
  have hdvd {f : K} {g : k⟦X⟧} (hf : (g : k⸨X⸩) = e f) (h : f⁻¹ ∉ W) : PowerSeries.X ∣ g := by
    rw [PowerSeries.X_dvd_iff]
    by_contra h0
    refine h ((hW _).2 ⟨g⁻¹, ?_⟩)
    rw [map_inv₀, ← hf]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel g h0, PowerSeries.coe_one]
  have hπ : π⁻¹ ∉ W := fun h ↦ by
    obtain ⟨g, hg⟩ := (hW _).1 h
    have h1 : ((PowerSeries.X * g : k⟦X⟧) : k⸨X⸩) = ((1 : k⟦X⟧) : k⸨X⸩) := by
      rw [PowerSeries.coe_mul, hg, hX, ← map_mul, mul_inv_cancel₀ hπ0, map_one, PowerSeries.coe_one]
    have h2 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h1)
    simp at h2
  obtain ⟨P, hP⟩ := exists_place_ring_eq W (fun c ↦ (hW _).2 ⟨PowerSeries.C c, by
    rw [he, PowerSeries.coe_C]⟩) fun h ↦ hπ (h ▸ ValuationSubring.mem_top _)
  refine ⟨P, le_antisymm ?_ ?_, fun f ↦ hP ▸ hW f⟩
  · obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one P
    obtain ⟨g, hg⟩ := (hW ϖ).1 (hP ▸ mem_ring_of_ord_nonneg P (by omega))
    have h1 : ϖ⁻¹ ∉ W := by
      rw [← hP, mem_ring_iff P (inv_ne_zero hϖ0), ord_inv, hϖ]
      omega
    obtain ⟨h, rfl⟩ := hdvd hg h1
    have h2 : ϖ * π⁻¹ ∈ P.ring := by
      rw [hP, hW]
      refine ⟨h, ?_⟩
      rw [map_mul, ← hg, map_inv₀, ← hX, PowerSeries.coe_mul, mul_comm, inv_mul_cancel_left₀]
      rw [hX]
      exact (map_ne_zero e).2 hπ0
    rw [mem_ring_iff P (mul_ne_zero hϖ0 (inv_ne_zero hπ0)), ord_mul P hϖ0 (inv_ne_zero hπ0),
      ord_inv, hϖ] at h2
    omega
  · by_contra h
    refine hπ ?_
    rw [← hP, mem_ring_iff P (inv_ne_zero hπ0), ord_inv]
    omega

/-- **Residues and regular forms in an expansion.** -/
theorem exists_smul_D_eq_of_expansion [CharZero k] {P : Place k K} (hπ : ord P π = 1)
    (hP : ∀ f, f ∈ P.ring ↔ ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f) (ω : Ω[K⁄k]) :
    ∃ f : K, f • D k K π = ω ∧ placeResidue P ω = (e f).coeff (-1) ∧
      (ω ∈ regularForms P → ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f) := by
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one P hπ) ω
  refine ⟨f, rfl, ?_, fun h ↦ (hP f).1 ((smul_D_mem_regularForms_iff P hπ f).1 h)⟩
  rw [placeResidue_smul_D_eq_coeff P hπ e he (fun f hf n hn ↦ ?_) heπ, heπ, derivative_apply,
    hasseDeriv_single]
  · simp
  · obtain ⟨g, hg⟩ := (hP f).1 hf
    rw [← hg, PowerSeries.coeff_coe, if_pos hn]

end CurveField

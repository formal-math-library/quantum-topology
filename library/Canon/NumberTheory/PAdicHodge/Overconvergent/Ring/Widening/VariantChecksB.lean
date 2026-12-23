import Canon.NumberTheory.PAdicHodge.EtalePhiModule.GaloisRepresentation
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing
import Mathlib.Data.EReal.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Henselian

namespace OverconvergentRingVariantChecks

noncomputable section

/-- The radius `r_K` attached to the different ideal of `O_L/O_E` (`O_L = O_{E_K}`,
`O_E = O_{E_{F'}^0}`), with `v(D)` the valuation of a generator of the different ideal; the
intended value is `r_K = (2 v(D_{E_K/E_{F'}^0}))⁻¹`, and `r_K = 1` when `v(D) = 0`, the case
`K = K_0`. Here the nonnegativity of `v` is not assumed.
The code takes `d = v(D)` (with `⊤` read as `0`) and returns `1` if `d = 0` and `2 * d`
otherwise. -/
def overconvergenceRadiusOld (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsPrincipalIdealRing B]
    (v : AddValuation B (WithTop ℝ)) : ℝ :=
  let d := (v (Submodule.IsPrincipal.generator (differentIdeal A B))).untopD 0
  if d = 0 then 1 else (2 * d)⁻¹

/-- As it stood:
A valuation nonnegative on `B` vanishes on units. -/
theorem val_unit_eq_zero {B : Type*} [CommRing B] (w : AddValuation B (WithTop ℝ))
    (hw : ∀ x, 0 ≤ w x) (u : Bˣ) : w u = 0 := by
  refine le_antisymm ?_ (hw _)
  calc w u ≤ w u + w ↑u⁻¹ := le_add_of_nonneg_right (hw _)
    _ = 0 := by rw [← AddValuation.map_mul, Units.mul_inv, AddValuation.map_one]

section Radius

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [IsIntegrallyClosed A]
  [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsPrincipalIdealRing B]

/-- As it stood:
The source's case (1): when the different is `(1)`, `r_K = 1` (not `(2 · 0)⁻¹`). -/
theorem overconvergenceRadius_of_differentIdeal_eq_top_old (w : AddValuation B (WithTop ℝ))
    (hw : ∀ x, 0 ≤ w x) (hD : differentIdeal A B = ⊤) : overconvergenceRadiusOld A B w = 1 := by
  have hg : IsUnit (Submodule.IsPrincipal.generator (differentIdeal A B)) := by
    rw [← Ideal.span_singleton_eq_top, Ideal.span,
      Submodule.IsPrincipal.span_singleton_generator, hD]
  obtain ⟨u, hu⟩ := hg
  have h0 : w (Submodule.IsPrincipal.generator (differentIdeal A B)) = 0 := by
    rw [← hu]; exact val_unit_eq_zero w hw u
  simp only [overconvergenceRadiusOld]
  rw [h0]
  exact if_pos rfl

/-- As it stood:
When the different is `(δ)` with `v(δ) = d ≠ 0`, `r_K = (2d)⁻¹`. -/
theorem overconvergenceRadius_of_differentIdeal_eq_span_old (w : AddValuation B (WithTop ℝ))
    (hw : ∀ x, 0 ≤ w x) (δ : B) (hD : differentIdeal A B = Ideal.span {δ}) (d : ℝ)
    (hd : w δ = d) (hd0 : d ≠ 0) : overconvergenceRadiusOld A B w = (2 * d)⁻¹ := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (by
    rw [Ideal.span, Submodule.IsPrincipal.span_singleton_generator, hD] :
    Ideal.span {Submodule.IsPrincipal.generator (differentIdeal A B)} = Ideal.span {δ})
  have hg : w (Submodule.IsPrincipal.generator (differentIdeal A B)) = d := by
    rw [← hd, ← hu, AddValuation.map_mul, val_unit_eq_zero w hw u, add_zero]
  simp only [overconvergenceRadiusOld]
  rw [hg, WithTop.untopD_coe, if_neg hd0]

end Radius

end

end OverconvergentRingVariantChecks

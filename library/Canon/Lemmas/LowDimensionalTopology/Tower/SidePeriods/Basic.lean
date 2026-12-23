/-
The periods of maps to the circle that extend over a side of a torus.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.TietzeExtension

/-!
# Periods over a side

Let the plane cover a set `T` with the Gaussian integers as deck translations, and let `X` be
another set, usually one holding `T`.  The periods over `X` are those of the maps of `T` to the
circle that extend continuously over `X`; they form a subgroup.

## Main definitions and results

* `LowDimensionalTopology.Tower.sidePeriods`, `LowDimensionalTopology.Tower.mem_sidePeriods`.
* `LowDimensionalTopology.Tower.IsLatticeCover.exists_sidePeriods_subgroup`.
* `LowDimensionalTopology.Tower.exists_circleLift_of_isCompact_convex`: lifts over convex bodies.
* `LowDimensionalTopology.Tower.IsTorusChart.exists_isLatticeCover`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] {T X : Set E} {c : C(ℂ, T)}

/-- The periods of the maps to the circle on `T` that extend continuously over `X`. -/
def sidePeriods (c : C(ℂ, T)) (X : Set E) : Set (ℤ × ℤ) :=
  {k | ∃ (f : E → Circle) (g : C(T, Circle)),
    ContinuousOn f X ∧ (∀ x : T, g x = f x) ∧ periods c g = k}

/-- Flat coordinates cover the torus by the plane. -/
theorem IsTorusChart.exists_isLatticeCover [NormedSpace ℝ E] {N : ℕ} {c : ℂ → E} {d : E → ℂ}
    (h : IsTorusChart N T c d) :
    ∃ c' : C(ℂ, T), IsLatticeCover c' ∧ ∀ z, (c' z : E) = c z :=
  ⟨⟨fun z => ⟨c z, h.apply_mem z⟩, h.continuous.subtype_mk _⟩,
    ⟨fun x => ⟨d x, Subtype.ext (h.section_spec x x.2).1⟩,
      fun z w => Subtype.ext_iff.trans (h.eq_iff z w)⟩, fun _ => rfl⟩

/-- A map that is continuous over `X` gives periods over `X`. -/
theorem mem_sidePeriods (hTX : T ⊆ X) {f : E → Circle} (hf : ContinuousOn f X) :
    periods c ⟨T.domRestrict f, (hf.mono hTX).domRestrict⟩ ∈ sidePeriods c X :=
  ⟨f, _, hf, fun _ => rfl, rfl⟩

namespace IsLatticeCover

variable (hc : IsLatticeCover c)
include hc

/-- A map of the space that lifts has no periods. -/
theorem periods_eq_zero_of_lift {g : C(T, Circle)} {φ : E → ℝ} (hφ : ContinuousOn φ T)
    (h : ∀ x : T, Circle.exp (2 * Real.pi * φ x) = g x) : periods c g = 0 :=
  hc.periods_eq_zero_iff.2 ⟨⟨T.domRestrict φ, hφ.domRestrict⟩, h⟩

/-- The periods of a quotient are the difference of the periods. -/
theorem periods_div (f g : C(T, Circle)) : periods c (f / g) = periods c f - periods c g := by
  have h := hc.periods_mul (f / g) g
  rw [div_mul_cancel] at h
  rw [h, add_sub_cancel_right]

/-- **The periods over a set form a subgroup.** -/
theorem exists_sidePeriods_subgroup :
    ∃ S : AddSubgroup (ℤ × ℤ), (S : Set (ℤ × ℤ)) = sidePeriods c X := by
  have h1 : (0 : ℤ × ℤ) ∈ sidePeriods c X :=
    ⟨fun _ => 1, 1, continuousOn_const, fun _ => rfl,
      hc.periods_eq_zero_of_lift (φ := fun _ => 0) continuousOn_const fun _ => by simp⟩
  have hsub : ∀ {j k}, j ∈ sidePeriods c X → k ∈ sidePeriods c X → j - k ∈ sidePeriods c X := by
    rintro _ _ ⟨f, g, hf, hgf, rfl⟩ ⟨f', g', hf', hgf', rfl⟩
    exact ⟨fun x => f x / f' x, g / g', hf.div' hf', fun x => by simp [hgf, hgf'],
      hc.periods_div g g'⟩
  exact ⟨AddSubgroup.ofSub (sidePeriods c X) ⟨0, h1⟩
    fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub hx hy, rfl⟩

end IsLatticeCover

/-- **Maps to the circle lift over compact convex sets.** -/
theorem exists_circleLift_of_isCompact_convex [NormedSpace ℝ E] {S : Set E} (hS : IsCompact S)
    (hconv : Convex ℝ S)
    {f : E → Circle} (hf : ContinuousOn f S) :
    ∃ φ : E → ℝ, ContinuousOn φ S ∧ ∀ x ∈ S, Circle.exp (2 * Real.pi * φ x) = f x := by
  obtain ⟨L, hL, hexp⟩ := ContinuousLog.hasLogOn_of_isCompact_convex hS hconv
    (f := fun x => (f x : ℂ)) (continuous_subtype_val.comp_continuousOn hf)
    fun x _ => Circle.coe_ne_zero _
  refine ⟨fun x => (L x).im / (2 * Real.pi),
    (Complex.continuous_im.comp_continuousOn hL).div_const _,
    fun x hx => Circle.ext ?_⟩
  have hx' : Complex.exp (L x) = f x := (hexp x hx).symm
  have h1 : ‖Complex.exp (L x)‖ = 1 := by rw [hx']; exact Circle.norm_coe _
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at h1
  rw [show 2 * Real.pi * ((L x).im / (2 * Real.pi)) = (L x).im by field_simp, Circle.coe_exp,
    ← hx']
  congr 1
  apply Complex.ext <;> simp [h1]

/-- A real function on a closed set extends to the space. -/
theorem exists_extension_real {S : Set E} (hS : IsClosed S) {φ : E → ℝ} (hφ : ContinuousOn φ S) :
    ∃ Φ : C(E, ℝ), EqOn Φ φ S := by
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq hS ⟨S.domRestrict φ, hφ.domRestrict⟩
  exact ⟨Φ, fun x hx => congrArg (fun F : C(S, ℝ) => F ⟨x, hx⟩) hΦ⟩

end LowDimensionalTopology.Tower

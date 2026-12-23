/-
Integrals of homogeneous functions and averages over dilations in three variables.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Angular
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Averages over dilations

A function of degree `-3` has, against every radial profile `ψ(R)`, an integral proportional to
`∫ ψ(s) ds / s`; and the integrals over the degree `-3` extensions of the restrictions of a
function to the spheres give back its integral.  So inequalities between homogeneous functions
pass to all functions without coordinates on the sphere.

## Main results

* `KapustinWitten.KnotEstimate.lintegral_homogeneous`: the proportionality.
* `KapustinWitten.KnotEstimate.lintegral_spheres`: the average.
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The integral after a dilation. -/
theorem lintegral_comp_smul_three {c : ℝ} (hc : 0 < c) {g : (Fin 3 → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g (c • x) = ENNReal.ofReal (c ^ 3)⁻¹ * ∫⁻ x, g x := by
  have h := Measure.map_addHaar_smul (volume : Measure (Fin 3 → ℝ)) hc.ne'
  rw [← lintegral_map hg (measurable_const_smul c), h, lintegral_smul_measure,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul]

/-- The integral over positive numbers after a dilation. -/
theorem lintegral_Ioi_comp_mul {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in Ioi (0 : ℝ), g (c * s) = ENNReal.ofReal c⁻¹ * ∫⁻ s in Ioi (0 : ℝ), g s := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have e : (fun s => (Ioi (0 : ℝ)).indicator (fun s => g (c * s)) s) =
      fun s => (Ioi (0 : ℝ)).indicator g (c * s) := funext fun s => by
    by_cases hs : 0 < s
    · simp [indicator, hs, mul_pos hc hs]
    · simp [indicator, hs, show ¬0 < c * s from fun h => hs (pos_of_mul_pos_right h hc.le)]
  rw [e, ← lintegral_map (hg.indicator measurableSet_Ioi) (measurable_const_mul c),
    Real.map_volume_mul_left hc.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.2 hc)]

/-- The invariant integral `∫ ψ(R / λ) dλ / λ` does not depend on `R > 0`. -/
theorem lintegral_Ioi_div {r : ℝ} (hr : 0 < r) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ s in Ioi (0 : ℝ), ψ (r * s) * ENNReal.ofReal s⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), ψ s * ENNReal.ofReal s⁻¹ := by
  have hg : Measurable fun s : ℝ => ψ s * ENNReal.ofReal s⁻¹ :=
    hψ.mul measurable_inv.ennreal_ofReal
  have h := congrArg (ENNReal.ofReal r * ·) (lintegral_Ioi_comp_mul hr hg)
  simp only [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one,
    one_mul] at h
  rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hr.le, mul_inv, ← mul_assoc r, mul_inv_cancel₀ hr.ne',
    one_mul]

/-- The same integral against the inverse. -/
theorem lintegral_Ioi_inv_div {r : ℝ} (hr : 0 < r) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ s in Ioi (0 : ℝ), ψ (r / s) * ENNReal.ofReal s⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), ψ s⁻¹ * ENNReal.ofReal s⁻¹ := by
  have h := lintegral_Ioi_div (inv_pos.2 hr) (ψ := fun t => ψ t⁻¹) (hψ.comp measurable_inv)
  simp only [mul_inv, inv_inv] at h
  rw [← h]
  exact setLIntegral_congr_fun measurableSet_Ioi fun s _ => by rw [div_eq_mul_inv]

/-- The radial coordinate is measurable. -/
theorem measurable_radius : Measurable radius :=
  (continuous_finsetSum _ fun b _ => (continuous_apply b).pow 2).sqrt.measurable

/-- Joint measurability of the dilations. -/
theorem measurable_dilation :
    Measurable fun q : (Fin 3 → ℝ) × ℝ => q.2 • q.1 :=
  measurable_snd.smul measurable_fst

/-- A function of degree `-3` against two radial profiles. -/
theorem lintegral_homogeneous {h : (Fin 3 → ℝ) → ℝ≥0∞} (hh : Measurable h)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, h (c • x) = ENNReal.ofReal (c ^ 3)⁻¹ * h x)
    (h0 : ∀ x ∉ upperThree, h x = 0) {ψ φ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) (hφ : Measurable φ) :
    (∫⁻ s in Ioi (0 : ℝ), φ s * ENNReal.ofReal s⁻¹) * ∫⁻ x, ψ (radius x) * h x =
      (∫⁻ s in Ioi (0 : ℝ), ψ s⁻¹ * ENNReal.ofReal s⁻¹) * ∫⁻ x, φ (radius x) * h x := by
  set K : (Fin 3 → ℝ) → ℝ → ℝ≥0∞ := fun x s =>
    ψ (radius x) * h x * (φ (radius x * s) * ENNReal.ofReal s⁻¹)
  have hK : Measurable fun q : (Fin 3 → ℝ) × ℝ => K q.1 q.2 :=
    ((hψ.comp (measurable_radius.comp measurable_fst)).mul (hh.comp measurable_fst)).mul
      ((hφ.comp ((measurable_radius.comp measurable_fst).mul measurable_snd)).mul
        (measurable_inv.comp measurable_snd).ennreal_ofReal)
  have e1 : ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ), K x s) =
      (∫⁻ s in Ioi (0 : ℝ), φ s * ENNReal.ofReal s⁻¹) * ∫⁻ x, ψ (radius x) * h x := by
    rw [← lintegral_const_mul _ (by exact (hψ.comp measurable_radius).mul hh)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ upperThree
    · simp only [K]
      have hm : Measurable fun t => φ (radius x * t) * ENNReal.ofReal t⁻¹ :=
        (hφ.comp (measurable_const_mul (radius x))).mul measurable_inv.ennreal_ofReal
      rw [lintegral_const_mul _ hm, lintegral_Ioi_div (radius_pos hx) hφ, mul_comm]
    · simp [K, h0 x hx]
  have e2 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ x, K x s =
      ∫⁻ x, ψ (radius x / s) * ENNReal.ofReal s⁻¹ * (φ (radius x) * h x) := fun s hs => by
    have hs0 : 0 < s := hs
    set g : (Fin 3 → ℝ) → ℝ≥0∞ :=
      fun x => ψ (radius x / s) * ENNReal.ofReal s⁻¹ * (φ (radius x) * h x)
    have hg : Measurable g := ((hψ.comp (measurable_radius.div_const s)).mul_const _).mul
      ((hφ.comp measurable_radius).mul hh)
    have e : ∀ x, g (s • x) = ENNReal.ofReal (s ^ 3)⁻¹ * K x s := fun x => by
      by_cases hx : x ∈ upperThree
      · simp only [g, K, radius_smul hs0.le, hhom s hs0 x hx, mul_comm s (radius x),
          mul_div_cancel_right₀ _ hs0.ne']
        ring
      · simp [g, K, h0 x hx, h0 (s • x) fun h' => hx (pos_of_mul_pos_right h' hs0.le)]
    have h3 := lintegral_comp_smul_three hs0 hg
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h3
    refine (ENNReal.mul_right_inj ?_ ENNReal.ofReal_ne_top).1 h3
    simp [hs0]
  rw [← e1, lintegral_lintegral_swap hK.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi e2, lintegral_lintegral_swap,
    ← lintegral_const_mul _ (by exact (hφ.comp measurable_radius).mul hh)]
  · refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ upperThree
    · have hm : Measurable fun t => ψ (radius x / t) * ENNReal.ofReal t⁻¹ :=
        (hψ.comp (measurable_const.div measurable_id)).mul measurable_inv.ennreal_ofReal
      rw [lintegral_mul_const _ hm, lintegral_Ioi_inv_div (radius_pos hx) hψ]
    · simp [h0 x hx]
  · exact ((((hψ.comp ((measurable_radius.comp measurable_snd).div measurable_fst)).mul
      (measurable_inv.comp measurable_fst).ennreal_ofReal).mul
      ((hφ.comp (measurable_radius.comp measurable_snd)).mul
        (hh.comp measurable_snd)))).aemeasurable

/-- The average over the radii of the degree `-3` extensions of the restrictions to the spheres
gives back the integral. -/
theorem lintegral_spheres {g : (Fin 3 → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (h0 : ∀ x ∉ upperThree, g x = 0) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
        ∫⁻ x, ψ (radius x) * ENNReal.ofReal (radius x ^ 3)⁻¹ * g ((s / radius x) • x) =
      (∫⁻ s in Ioi (0 : ℝ), ψ s⁻¹ * ENNReal.ofReal s⁻¹) * ∫⁻ x, g x := by
  set K : (Fin 3 → ℝ) → ℝ → ℝ≥0∞ := fun x s =>
    ENNReal.ofReal (s ^ 2) *
      (ψ (radius x) * ENNReal.ofReal (radius x ^ 3)⁻¹ * g ((s / radius x) • x))
  have hr : Measurable fun q : (Fin 3 → ℝ) × ℝ => radius q.1 :=
    measurable_radius.comp measurable_fst
  have hK : Measurable fun q : (Fin 3 → ℝ) × ℝ => K q.1 q.2 :=
    ((measurable_snd.pow_const 2).ennreal_ofReal).mul
      (((hψ.comp hr).mul (hr.pow_const 3).inv.ennreal_ofReal).mul
        (hg.comp ((measurable_snd.div hr).smul measurable_fst)))
  set L : (Fin 3 → ℝ) → ℝ → ℝ≥0∞ := fun x s =>
    ψ (radius x) * (ENNReal.ofReal (s ^ 2) * g (s • x))
  have hL : Measurable fun q : (Fin 3 → ℝ) × ℝ => L q.1 q.2 :=
    (hψ.comp hr).mul (((measurable_snd.pow_const 2).ennreal_ofReal).mul
      (hg.comp measurable_dilation))
  have e0 : ∀ x, ∫⁻ s in Ioi (0 : ℝ), K x s = ∫⁻ s in Ioi (0 : ℝ), L x s := fun x => by
    by_cases hx : x ∈ upperThree
    · have hR := radius_pos hx
      have hm : Measurable fun s => K x s := hK.comp measurable_prodMk_left
      have h := congrArg (ENNReal.ofReal (radius x) * ·) (lintegral_Ioi_comp_mul hR hm)
      simp only [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne',
        ENNReal.ofReal_one, one_mul] at h
      rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp only [K, L, mul_div_cancel_left₀ _ hR.ne']
      have e : radius x * ((radius x * s) ^ 2 * (radius x ^ 3)⁻¹) = s ^ 2 := by field_simp
      rw [← e, ENNReal.ofReal_mul hR.le, ENNReal.ofReal_mul (sq_nonneg _)]
      ring
    · have hz : ∀ c : ℝ, g (c • x) = 0 ∨ c < 0 := fun c => by
        rcases lt_or_ge c 0 with hc | hc
        · exact Or.inr hc
        · exact Or.inl (h0 _ fun h' => hx (pos_of_mul_pos_right h' hc))
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
      have h1 := (hz (s / radius x)).resolve_right
        (not_lt.2 (div_nonneg hs.le (Real.sqrt_nonneg _)))
      have h2 := (hz s).resolve_right (not_lt.2 hs.le)
      simp [K, L, h1, h2]
  calc ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
        ∫⁻ x, ψ (radius x) * ENNReal.ofReal (radius x ^ 3)⁻¹ * g ((s / radius x) • x)
      = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, K x s := setLIntegral_congr_fun measurableSet_Ioi fun s _ =>
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ x, ∫⁻ s in Ioi (0 : ℝ), K x s := (lintegral_lintegral_swap hK.aemeasurable).symm
    _ = ∫⁻ x, ∫⁻ s in Ioi (0 : ℝ), L x s := lintegral_congr e0
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, L x s := lintegral_lintegral_swap hL.aemeasurable
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, ψ (radius x / s) * ENNReal.ofReal s⁻¹ * g x := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
        have hm : Measurable fun x => ψ (radius x / s) * ENNReal.ofReal s⁻¹ * g x :=
          ((hψ.comp (measurable_radius.div_const s)).mul_const _).mul hg
        have h := congrArg (ENNReal.ofReal (s ^ 3) * ·) (lintegral_comp_smul_three hs hm)
        simp only [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le 3),
          mul_inv_cancel₀ (pow_ne_zero 3 hs.ne'), ENNReal.ofReal_one, one_mul] at h
        rw [← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        simp only [L, radius_smul hs.le, mul_div_cancel_left₀ _ hs.ne']
        have e : s ^ 3 * s⁻¹ = s ^ 2 := by field_simp
        rw [← e, ENNReal.ofReal_mul (pow_nonneg hs.le 3)]
        ring
    _ = ∫⁻ x, ∫⁻ s in Ioi (0 : ℝ), ψ (radius x / s) * ENNReal.ofReal s⁻¹ * g x :=
        (lintegral_lintegral_swap (((hψ.comp (hr.div measurable_snd)).mul
          (measurable_inv.comp measurable_snd).ennreal_ofReal).mul
            (hg.comp measurable_fst)).aemeasurable).symm
    _ = (∫⁻ s in Ioi (0 : ℝ), ψ s⁻¹ * ENNReal.ofReal s⁻¹) * ∫⁻ x, g x := by
        rw [← lintegral_const_mul _ hg]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ upperThree
        · have hm : Measurable fun t => ψ (radius x / t) * ENNReal.ofReal t⁻¹ :=
            (hψ.comp (measurable_const.div measurable_id)).mul measurable_inv.ennreal_ofReal
          rw [lintegral_mul_const _ hm, lintegral_Ioi_inv_div (radius_pos hx) hψ]
        · simp [h0 x hx]

end KapustinWitten.KnotEstimate

end

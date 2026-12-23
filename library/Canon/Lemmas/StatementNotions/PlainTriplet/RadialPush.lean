/-
Homeomorphisms of the plane that push a curve about the origin along the rays.
-/
import Canon.Lemmas.FoamCategories.Lasagna.PlaneBends

/-!
# Pushing along rays

On each ray from the origin the homeomorphism `StatementNotions.PlainTriplet.rayPush` is the bend of
`FoamCat.PlaneBends.bend`: it fixes the points at a distance outside `(a, b)` and carries the
distance `m` to `m'`, both given as functions of the direction.

## Main results

* `StatementNotions.PlainTriplet.exists_isotopy_rays`: an isotopy between two curves about the
  origin, supported in the annulus between the radii `a` and `b`.
-/

open Set Filter Topology
open FoamCat.PlaneBends (bend tent bend_bend bend_of_eq tent_outside tent_of_le)

noncomputable section

namespace StatementNotions.PlainTriplet

variable {a b : ℝ}

theorem bend_outside {p q s : ℝ} (hp : p ∈ Ioo a b) (h : s ≤ a ∨ b ≤ s) : bend a b p q s = s := by
  rw [bend, tent_outside hp h, mul_zero, add_zero]

theorem bend_apex {p q : ℝ} (hp : p ∈ Ioo a b) : bend a b p q p = q := by
  rw [bend, tent_of_le hp hp.1.le le_rfl, div_self (sub_pos.2 hp.1).ne']
  ring

/-- A bend keeps positive numbers positive. -/
theorem bend_pos {p q s : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (ha : 0 < a) (hs : 0 < s) :
    0 < bend a b p q s := by
  by_contra h
  have h' : bend a b p q s ≤ a := (not_lt.1 h).trans ha.le
  have e := bend_bend hp hq s
  rw [bend_outside hq (.inl h')] at e
  exact h (by rwa [e])

/-- The push along the rays from the radius `ρ` to the radius `ρ'`. -/
def rayPush (a b : ℝ) (ρ ρ' : ℂ → ℝ) (z : ℂ) : ℂ :=
  (bend a b (ρ (z / ‖z‖)) (ρ' (z / ‖z‖)) ‖z‖ : ℝ) * (z / ‖z‖)

theorem norm_direction {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

/-- The push in terms of the distance and the direction. -/
theorem rayPush_mul {ρ ρ' : ℂ → ℝ} {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) :
    rayPush a b ρ ρ' (r * u) = (bend a b (ρ u) (ρ' u) r : ℝ) * u := by
  have hn : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [rayPush, hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- Every point other than the origin has a distance and a direction. -/
theorem exists_polar {z : ℂ} (hz : z ≠ 0) : ∃ (r : ℝ) (u : ℂ), 0 < r ∧ ‖u‖ = 1 ∧ z = r * u :=
  ⟨‖z‖, z / ‖z‖, norm_pos_iff.2 hz, norm_direction hz,
    (mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))).symm⟩

variable {ρ ρ' : ℂ → ℝ}

/-- Nothing moves outside the annulus. -/
theorem rayPush_outside (hρ : ∀ u, ‖u‖ = 1 → ρ u ∈ Ioo a b) {z : ℂ} (h : ‖z‖ ≤ a ∨ b ≤ ‖z‖) :
    rayPush a b ρ ρ' z = z := by
  by_cases hz : z = 0
  · simp [rayPush, hz]
  obtain ⟨r, u, hr, hu, rfl⟩ := exists_polar hz
  rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  rw [rayPush_mul hr hu, bend_outside (hρ u hu) h]

/-- Pushing back undoes the push. -/
theorem rayPush_rayPush (ha : 0 < a) (hρ : ∀ u, ‖u‖ = 1 → ρ u ∈ Ioo a b)
    (hρ' : ∀ u, ‖u‖ = 1 → ρ' u ∈ Ioo a b) (z : ℂ) :
    rayPush a b ρ' ρ (rayPush a b ρ ρ' z) = z := by
  by_cases hz : z = 0
  · simp [rayPush, hz]
  obtain ⟨r, u, hr, hu, rfl⟩ := exists_polar hz
  rw [rayPush_mul hr hu, rayPush_mul (bend_pos (hρ u hu) (hρ' u hu) ha hr) hu,
    bend_bend (hρ u hu) (hρ' u hu)]

/-- The push depends continuously on a parameter. -/
theorem continuous_rayPush {P : Type*} [TopologicalSpace P] {ρ ρ' : P → ℂ → ℝ} (ha : 0 < a)
    (hc : Continuous fun p : P × ℂ => ρ p.1 p.2) (hc' : Continuous fun p : P × ℂ => ρ' p.1 p.2)
    (hρ : ∀ p u, ‖u‖ = 1 → ρ p u ∈ Ioo a b) :
    Continuous fun q : P × ℂ => rayPush a b (ρ q.1) (ρ' q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · refine continuousAt_snd.congr ?_
    have h : ∀ᶠ x : P × ℂ in 𝓝 q, ‖x.2‖ < a :=
      (continuous_snd.norm.tendsto q).eventually_lt_const (by rw [hq, norm_zero]; exact ha)
    filter_upwards [h] with x hx
    exact (rayPush_outside (hρ x.1) (.inl hx.le)).symm
  · have hn : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 hq
    have hdir : ContinuousAt (fun x : P × ℂ => x.2 / (‖x.2‖ : ℂ)) q :=
      continuousAt_snd.div (by fun_prop) (Complex.ofReal_ne_zero.2 hn)
    have hm := hρ q.1 _ (norm_direction hq)
    have h1 : ContinuousAt (fun x : P × ℂ => ρ x.1 (x.2 / (‖x.2‖ : ℂ))) q :=
      hc.continuousAt.comp (f := fun x : P × ℂ => (x.1, x.2 / (‖x.2‖ : ℂ)))
        (continuousAt_fst.prodMk hdir)
    have h2 : ContinuousAt (fun x : P × ℂ => ρ' x.1 (x.2 / (‖x.2‖ : ℂ))) q :=
      hc'.continuousAt.comp (f := fun x : P × ℂ => (x.1, x.2 / (‖x.2‖ : ℂ)))
        (continuousAt_fst.prodMk hdir)
    have h3 : ContinuousAt (fun x : P × ℂ => ‖x.2‖) q := continuous_snd.norm.continuousAt
    refine (Complex.continuous_ofReal.continuousAt.comp ?_).mul hdir
    unfold bend tent
    exact h3.add ((h2.sub h1).mul (continuousAt_const.max
      (((h3.sub continuousAt_const).div (h1.sub continuousAt_const) (sub_pos.2 hm.1).ne').min
        ((continuousAt_const.sub h3).div (continuousAt_const.sub h1) (sub_pos.2 hm.2).ne'))))

/-- **Two curves about the origin are isotopic** in the annulus that contains them. -/
theorem exists_isotopy_rays (ha : 0 < a) (hc : Continuous ρ) (hc' : Continuous ρ')
    (hρ : ∀ u, ‖u‖ = 1 → ρ u ∈ Ioo a b) (hρ' : ∀ u, ‖u‖ = 1 → ρ' u ∈ Ioo a b) :
    ∃ K : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => K p.1 p.2) ∧
      K 0 = Homeomorph.refl ℂ ∧ (∀ u, ‖u‖ = 1 → K 1 (ρ u * u) = ρ' u * u) ∧
      ∀ t z, ‖z‖ ≤ a ∨ b ≤ ‖z‖ → K t z = z := by
  let σ : unitInterval → ℂ → ℝ := fun t u => (1 - (t : ℝ)) * ρ u + t * ρ' u
  have hσ : ∀ t u, ‖u‖ = 1 → σ t u ∈ Ioo a b := fun t u hu =>
    convex_Ioo a b (hρ u hu) (hρ' u hu) (by linarith [t.2.2]) t.2.1 (by ring)
  have hσc : Continuous fun p : unitInterval × ℂ => σ p.1 p.2 := by fun_prop
  have hρc : Continuous fun p : unitInterval × ℂ => ρ p.2 := hc.comp continuous_snd
  have h1 : Continuous fun p : unitInterval × ℂ => rayPush a b ρ (σ p.1) p.2 :=
    continuous_rayPush (ρ := fun _ => ρ) ha hρc hσc fun _ => hρ
  have h2 : Continuous fun p : unitInterval × ℂ => rayPush a b (σ p.1) ρ p.2 :=
    continuous_rayPush (ρ' := fun _ => ρ) ha hσc hρc hσ
  refine ⟨fun t =>
    { toFun := rayPush a b ρ (σ t)
      invFun := rayPush a b (σ t) ρ
      left_inv := rayPush_rayPush ha hρ (hσ t)
      right_inv := rayPush_rayPush ha (hσ t) hρ
      continuous_toFun := h1.comp (Continuous.prodMk_right t)
      continuous_invFun := h2.comp (Continuous.prodMk_right t) }, h1, ?_, fun u hu => ?_,
    fun t z => rayPush_outside hρ⟩
  · refine Homeomorph.ext fun z => ?_
    show rayPush a b ρ (σ 0) z = z
    by_cases hz : z = 0
    · simp [rayPush, hz]
    obtain ⟨r, u, hr, hu, rfl⟩ := exists_polar hz
    rw [rayPush_mul hr hu, show σ 0 u = ρ u by simp [σ], bend_of_eq]
  · show rayPush a b ρ (σ 1) _ = _
    rw [rayPush_mul (ha.trans (hρ u hu).1) hu, bend_apex (hρ u hu)]
    simp [σ]

end StatementNotions.PlainTriplet

end

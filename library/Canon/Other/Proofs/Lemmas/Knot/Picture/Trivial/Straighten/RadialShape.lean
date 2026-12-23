import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Polar

/-!
# Radial pictures of arcs

Arcs in a disc are radial when each runs inwards to one turning point and out again, both legs
having between two radii the angle that goes monotonically, by one profile for all, from an outer
to an inner slot; outside this annulus the legs keep the order of their outer slots and inside it
the arcs do not meet. So all double points lie in the annulus and are transversal, and two legs
meet at most once, at a radius that only their four slots determine.

## Main definitions

* `Canon.legAngle`: the angle along a leg;
* `Canon.radialCurve`, `Canon.IsRadialShape`.

## Main results

* `Canon.IsRadialShape.meeting`, `Canon.IsRadialShape.transverse`, `Canon.IsRadialShape.unique`.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

/-- The angle at radius `R` of the leg from the slot `φ` at radius `ρ₀` to `ψ` at radius `ρ₁`. -/
def legAngle (φ ψ ρ₀ ρ₁ R : ℝ) : ℝ :=
  φ + smoothTransition ((R - ρ₀) / (ρ₁ - ρ₀)) * (ψ - φ)

variable {φ ψ φ' ψ' ρ₀ ρ₁ R R' : ℝ}

theorem hasDerivAt_legAngle (φ ψ ρ₀ ρ₁ R : ℝ) :
    HasDerivAt (legAngle φ ψ ρ₀ ρ₁)
      (deriv smoothTransition ((R - ρ₀) / (ρ₁ - ρ₀)) / (ρ₁ - ρ₀) * (ψ - φ)) R :=
  (((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp R
    (((hasDerivAt_id R).sub_const ρ₀).div_const (ρ₁ - ρ₀))).mul_const (ψ - φ)).const_add φ
    |>.congr_deriv (by simp only [id]; ring)

/-- Two legs with distinct inner slots meet at most at one radius of the annulus. -/
theorem legAngle_eq_unique (h01 : ρ₀ < ρ₁) (hφ : φ ≠ φ') (hR : R ∈ Icc ρ₀ ρ₁)
    (hR' : R' ∈ Icc ρ₀ ρ₁) (h : legAngle φ ψ ρ₀ ρ₁ R = legAngle φ' ψ' ρ₀ ρ₁ R)
    (h' : legAngle φ ψ ρ₀ ρ₁ R' = legAngle φ' ψ' ρ₀ ρ₁ R') : R = R' := by
  have hd := sub_pos.2 h01
  have hx : ∀ {x}, x ∈ Icc ρ₀ ρ₁ → (x - ρ₀) / (ρ₁ - ρ₀) ∈ Icc (0 : ℝ) 1 := fun hx =>
    ⟨div_nonneg (sub_nonneg.2 hx.1) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
  simp only [legAngle] at h h'
  have hΔ : (ψ - φ) - (ψ' - φ') ≠ 0 := fun hΔ => hφ (by
    linear_combination h - smoothTransition ((R - ρ₀) / (ρ₁ - ρ₀)) * hΔ)
  have : smoothTransition ((R - ρ₀) / (ρ₁ - ρ₀)) = smoothTransition ((R' - ρ₀) / (ρ₁ - ρ₀)) :=
    mul_right_cancel₀ hΔ (by linear_combination h - h')
  have := smoothTransition_strictMonoOn.injOn (hx hR) (hx hR') this
  rw [div_left_inj' hd.ne'] at this
  linarith

/-- The curves with polar coordinates `R j`, `Θ j`. -/
def radialCurve {m : ℕ} (c : ℝ × ℝ) (R Θ : Fin m → ℝ → ℝ) (j : Fin m) (s : ℝ) : ℝ × ℝ :=
  circlePlanePoint c (R j s) (Θ j s)

/-- The leg of the arc `j` at the parameter `s`: the one after the turn `t j` or not. -/
def legOf {m : ℕ} (t : Fin m → ℝ) (j : Fin m) (s : ℝ) : Fin m × Bool := (j, decide (t j < s))

/-- Between `lo` and `hi` the arcs with polar coordinates `R`, `Θ` are radial, with turns at `t`,
outer slots `ψ`, inner slots `φ`, angles in `(α, α + 2π)` and annulus from `ρ₀` to `ρ₁`. -/
structure IsRadialShape {m : ℕ} (α : ℝ) (ψ φ : Fin m × Bool → ℝ) (lo hi : Fin m → ℝ)
    (R Θ : Fin m → ℝ → ℝ) (t : Fin m → ℝ) (ρ₀ ρ₁ : ℝ) : Prop where
  inner_pos : 0 < ρ₀
  inner_lt : ρ₀ < ρ₁
  lo_lt : ∀ j, lo j < t j
  lt_hi : ∀ j, t j < hi j
  contDiff_radius : ∀ j, ContDiff ℝ ∞ (R j)
  contDiff_angle : ∀ j, ContDiff ℝ ∞ (Θ j)
  radius_pos : ∀ j, ∀ s ∈ Icc (lo j) (hi j), 0 < R j s
  angle_mem : ∀ j, ∀ s ∈ Icc (lo j) (hi j), Θ j s ∈ Ioo α (α + 2 * π)
  radius_deriv_neg : ∀ j, ∀ s ∈ Ico (lo j) (t j), deriv (R j) s < 0
  radius_deriv_pos : ∀ j, ∀ s ∈ Ioc (t j) (hi j), 0 < deriv (R j) s
  turn_lt : ∀ j, R j (t j) < ρ₀
  turn_immersed : ∀ j, deriv (Θ j) (t j) ≠ 0
  lt_radius_lo : ∀ j, ρ₁ < R j (lo j)
  lt_radius_hi : ∀ j, ρ₁ < R j (hi j)
  /-- Between the two radii the angle is that of the leg. -/
  leg : ∀ j, ∀ s ∈ Icc (lo j) (hi j), R j s ∈ Icc ρ₀ ρ₁ →
    Θ j s = legAngle (φ (legOf t j s)) (ψ (legOf t j s)) ρ₀ ρ₁ (R j s)
  /-- Outside the annulus the order is that of the outer slots. -/
  outer : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'), R j s = R j' u →
    ρ₁ ≤ R j s → ψ (legOf t j s) < ψ (legOf t j' u) → Θ j s < Θ j' u
  /-- Inside the annulus nothing meets. -/
  inner : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'), R j s = R j' u →
    R j s ≤ ρ₀ → Θ j s = Θ j' u → j = j' ∧ s = u

namespace IsRadialShape

variable {m : ℕ} {α ρ₀ ρ₁ : ℝ} {ψ φ : Fin m × Bool → ℝ} {lo hi t : Fin m → ℝ}
  {R Θ : Fin m → ℝ → ℝ} {c : ℝ × ℝ} {j j' : Fin m} {s u : ℝ}

theorem strictAntiOn (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁) (j : Fin m) :
    StrictAntiOn (R j) (Icc (lo j) (t j)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.contDiff_radius j).continuous.continuousOn
    fun x hx => by rw [interior_Icc] at hx; exact h.radius_deriv_neg j x ⟨hx.1.le, hx.2⟩

theorem strictMonoOn (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁) (j : Fin m) :
    StrictMonoOn (R j) (Icc (t j) (hi j)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.contDiff_radius j).continuous.continuousOn
    fun x hx => by rw [interior_Icc] at hx; exact h.radius_deriv_pos j x ⟨hx.1, hx.2.le⟩

/-- The radius is injective on each leg. -/
theorem eq_of_radius_eq (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁)
    (hs : s ∈ Icc (lo j) (hi j)) (hu : u ∈ Icc (lo j') (hi j'))
    (he : legOf t j s = legOf t j' u) (hR : R j s = R j' u) : j = j' ∧ s = u := by
  simp only [legOf, Prod.mk.injEq, decide_eq_decide] at he
  obtain ⟨rfl, he⟩ := he
  refine ⟨rfl, ?_⟩
  rcases le_or_gt s (t j) with h1 | h1
  · exact (h.strictAntiOn j).injOn ⟨hs.1, h1⟩
      ⟨hu.1, le_of_not_gt fun h2 => h1.not_gt (he.2 h2)⟩ hR
  · exact (h.strictMonoOn j).injOn ⟨h1.le, hs.2⟩ ⟨(he.1 h1).le, hu.2⟩ hR

theorem ne_turn (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁) (hR : ρ₀ ≤ R j s) : s ≠ t j :=
  fun e => (h.turn_lt j).not_ge (e ▸ hR)

/-- Two parameters over one point lie on two legs, in the annulus. -/
theorem meeting (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁) (hψ : Function.Injective ψ)
    (hs : s ∈ Icc (lo j) (hi j)) (hu : u ∈ Icc (lo j') (hi j'))
    (heq : radialCurve c R Θ j s = radialCurve c R Θ j' u) (hne : ¬(j = j' ∧ s = u)) :
    R j s = R j' u ∧ R j s ∈ Ioo ρ₀ ρ₁ ∧ legOf t j s ≠ legOf t j' u ∧
      legAngle (φ (legOf t j s)) (ψ (legOf t j s)) ρ₀ ρ₁ (R j s) =
        legAngle (φ (legOf t j' u)) (ψ (legOf t j' u)) ρ₀ ρ₁ (R j s) := by
  have h1 := h.angle_mem j s hs
  have h2 := h.angle_mem j' u hu
  obtain ⟨hR, hΘ⟩ := circlePlanePoint_inj (h.radius_pos j s hs) (h.radius_pos j' u hu) heq
    (abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
  have hleg : legOf t j s ≠ legOf t j' u := fun he => hne (h.eq_of_radius_eq hs hu he hR)
  have hlt : R j s < ρ₁ := by
    by_contra! hle
    rcases lt_or_gt_of_ne (hψ.ne hleg) with hlt | hlt
    · exact (h.outer j j' s hs u hu hR hle hlt).ne hΘ
    · exact (h.outer j' j u hu s hs hR.symm (hR ▸ hle) hlt).ne hΘ.symm
  have hgt : ρ₀ < R j s := lt_of_not_ge fun hle => hne (h.inner j j' s hs u hu hR hle hΘ)
  refine ⟨hR, ⟨hgt, hlt⟩, hleg, ?_⟩
  rw [← h.leg j s hs ⟨hgt.le, hlt.le⟩, hΘ, h.leg j' u hu ⟨hR ▸ hgt.le, hR ▸ hlt.le⟩, hR]

/-- In the annulus the velocity is that of the leg. -/
theorem hasDerivAt_leg (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁) (hs : s ∈ Icc (lo j) (hi j))
    (hR : R j s ∈ Ioo ρ₀ ρ₁) :
    deriv (R j) s ≠ 0 ∧ HasDerivAt (Θ j) (deriv smoothTransition ((R j s - ρ₀) / (ρ₁ - ρ₀)) /
      (ρ₁ - ρ₀) * (ψ (legOf t j s) - φ (legOf t j s)) * deriv (R j) s) s := by
  have hlo : lo j < s := lt_of_le_of_ne hs.1 fun e => (h.lt_radius_lo j).not_gt (e ▸ hR.2)
  have hhi : s < hi j := lt_of_le_of_ne hs.2 fun e => (h.lt_radius_hi j).not_gt (e ▸ hR.2)
  have ht := h.ne_turn hR.1.le
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne ht with h' | h'
    · exact (h.radius_deriv_neg j s ⟨hs.1, h'⟩).ne
    · exact (h.radius_deriv_pos j s ⟨h', hs.2⟩).ne'
  · have hev : Θ j =ᶠ[𝓝 s] fun x =>
        legAngle (φ (legOf t j s)) (ψ (legOf t j s)) ρ₀ ρ₁ (R j x) := by
      have hside : ∀ᶠ x in 𝓝 s, legOf t j x = legOf t j s := by
        rcases lt_or_gt_of_ne ht with h' | h'
        · filter_upwards [gt_mem_nhds h'] with x hx
          simp [legOf, h'.not_gt, hx.not_gt]
        · filter_upwards [lt_mem_nhds h'] with x hx
          simp [legOf, h', hx]
      filter_upwards [hside, lt_mem_nhds hlo, gt_mem_nhds hhi,
        (h.contDiff_radius j).continuous.continuousAt.eventually
          (Ioo_mem_nhds hR.1 hR.2)] with x hx h1 h2 h3
      rw [h.leg j x ⟨h1.le, h2.le⟩ ⟨h3.1.le, h3.2.le⟩, hx]
    exact ((hasDerivAt_legAngle _ _ _ _ _).comp s
      ((h.contDiff_radius j).differentiable (by simp) s).hasDerivAt).congr_of_eventuallyEq hev

/-- Double points are transversal. -/
theorem transverse (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁) (hψ : Function.Injective ψ)
    (hφ : Function.Injective φ) (hs : s ∈ Icc (lo j) (hi j)) (hu : u ∈ Icc (lo j') (hi j'))
    (heq : radialCurve c R Θ j s = radialCurve c R Θ j' u) (hne : ¬(j = j' ∧ s = u)) :
    Link.planeCross (deriv (radialCurve c R Θ j) s) (deriv (radialCurve c R Θ j') u) ≠ 0 := by
  obtain ⟨hR, hmem, hleg, hang⟩ := h.meeting hψ hs hu heq hne
  have hΘ : Θ j s = Θ j' u := by
    rw [h.leg j s hs (Ioo_subset_Icc_self hmem),
      h.leg j' u hu (hR ▸ Ioo_subset_Icc_self hmem), hang, hR]
  obtain ⟨h1, d1⟩ := h.hasDerivAt_leg hs hmem
  obtain ⟨h2, d2⟩ := h.hasDerivAt_leg hu (hR ▸ hmem)
  have e1 : HasDerivAt (radialCurve c R Θ j) _ s := hasDerivAt_circlePlanePoint (c := c)
    ((h.contDiff_radius j).differentiable (by simp) s).hasDerivAt d1
  have e2 : HasDerivAt (radialCurve c R Θ j') _ u := hasDerivAt_circlePlanePoint (c := c)
    ((h.contDiff_radius j').differentiable (by simp) u).hasDerivAt d2
  rw [e1.deriv, e2.deriv, ← hΘ, ← hR, planeCross_radial]
  refine mul_ne_zero (h.radius_pos j s hs).ne' fun h0 => ?_
  have hd : 0 < ρ₁ - ρ₀ := sub_pos.2 h.inner_lt
  have hS : 0 < deriv smoothTransition ((R j s - ρ₀) / (ρ₁ - ρ₀)) / (ρ₁ - ρ₀) :=
    div_pos (deriv_smoothTransition_pos (div_pos (sub_pos.2 hmem.1) hd)
      ((div_lt_one hd).2 (by linarith [hmem.2]))) hd
  have h3 : ψ (legOf t j' u) - φ (legOf t j' u) - (ψ (legOf t j s) - φ (legOf t j s)) = 0 := by
    have := mul_ne_zero (mul_ne_zero hS.ne' h1) h2
    refine (mul_eq_zero.1 (?_ : _ * _ = (0 : ℝ))).resolve_left this
    linear_combination h0
  refine hφ.ne hleg ?_
  simp only [legAngle] at hang
  linear_combination hang + smoothTransition ((R j s - ρ₀) / (ρ₁ - ρ₀)) * h3

/-- Two legs meet at most once. -/
theorem unique (h : IsRadialShape α ψ φ lo hi R Θ t ρ₀ ρ₁) (hψ : Function.Injective ψ)
    (hφ : Function.Injective φ) {s' u' : ℝ} (hs : s ∈ Icc (lo j) (hi j))
    (hu : u ∈ Icc (lo j') (hi j')) (hs' : s' ∈ Icc (lo j) (hi j)) (hu' : u' ∈ Icc (lo j') (hi j'))
    (hl : legOf t j s' = legOf t j s) (hl' : legOf t j' u' = legOf t j' u)
    (heq : radialCurve c R Θ j s = radialCurve c R Θ j' u)
    (heq' : radialCurve c R Θ j s' = radialCurve c R Θ j' u') (hne : ¬(j = j' ∧ s = u))
    (hne' : ¬(j = j' ∧ s' = u')) : s = s' ∧ u = u' := by
  obtain ⟨hR, hmem, hleg, hang⟩ := h.meeting hψ hs hu heq hne
  obtain ⟨hR', hmem', -, hang'⟩ := h.meeting hψ hs' hu' heq' hne'
  rw [hl, hl'] at hang'
  have := legAngle_eq_unique h.inner_lt (hφ.ne hleg) (Ioo_subset_Icc_self hmem)
    (Ioo_subset_Icc_self hmem') hang hang'
  exact ⟨(h.eq_of_radius_eq hs hs' hl.symm this).2,
    (h.eq_of_radius_eq hu hu' hl'.symm (hR ▸ hR' ▸ this)).2⟩

end IsRadialShape

end Canon

end

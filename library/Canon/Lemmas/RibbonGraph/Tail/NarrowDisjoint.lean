/-
After narrowing, the bands of a system of tails that is clear for all narrower bands are
disjoint.
-/
import Canon.Lemmas.RibbonGraph.Tail.RaiseSystem

/-!
# Narrow bands are disjoint

Let `τ` be a system of tails of a ribbon diagram that is clear for all narrower bands. The middle
line of the band of a coupon with a leg lies in the fan of the coupon, so its image is a compact
set that does not meet the band of another coupon, and the narrow bands around it do not meet
that band either.

* `RibbonGraphB.Diagram.TailSystem.middle_mem_fan`: the middle line of the band of a coupon with
  a leg lies in its fan.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_disjoint_narrow`: below some half
  width, the narrowed band of a coupon with a leg does not meet the band of another coupon.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.exists_forall_disjoint_band_narrow`: below some
  half width, the narrowed bands of two coupons are disjoint if one of them has a leg.
-/

open CategoryTheory MonoidalCategory Set Metric

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem)

/-- The middle line of the band of the coupon of a leg lies in the fan of the coupon. -/
theorem middle_mem_fan (ℓ : D.graph.Leg) {t : ℝ} (ht : t ∈ Icc (-(τ ℓ.coupon).depth) 0) :
    ((τ ℓ.coupon).column, t) ∈ τ.fan ℓ.coupon := by
  have h0 := D.legTimeAt_nonneg ℓ
  refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, (0, D.legTimeAt ℓ - t),
    ⟨⟨le_rfl, zero_le_one⟩, by linarith [ht.2], ?_⟩, ?_⟩⟩
  · rw [τ.legTime_eq_legTimeAt]
    linarith [ht.1]
  · simp only [fanColumn_zero]
    rw [D.legCurveAt_of_ge ℓ _ (by linarith [ht.2])]
    simp

variable {τ}

/-- Below some half width, the narrowed band of a coupon with a leg does not meet the band of
another given coupon. -/
theorem IsFanClear.exists_disjoint_narrow (h : τ.IsFanClear) {c c' : Fin D.graph.coupons}
    (hne : c ≠ c') (hc' : ∃ ℓ : D.graph.Leg, ℓ.coupon = c') :
    ∃ w₀ > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w₀ →
      Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' ((τ c').narrow w).band) := by
  obtain ⟨ℓ, rfl⟩ := hc'
  -- the image of the middle line is a compact set off the band of `c`
  have hK : IsCompact ((τ c).chart '' (τ c).band) :=
    (τ c).isCompact_band.image (τ c).chart_contDiff.continuous
  have hM : IsCompact ((τ ℓ.coupon).chart ''
      ({(τ ℓ.coupon).column} ×ˢ Icc (-(τ ℓ.coupon).depth) 0)) :=
    (isCompact_singleton.prod isCompact_Icc).image (τ ℓ.coupon).chart_contDiff.continuous
  have hdis : Disjoint ((τ c).chart '' (τ c).band) ((τ ℓ.coupon).chart ''
      ({(τ ℓ.coupon).column} ×ˢ Icc (-(τ ℓ.coupon).depth) 0)) :=
    (h.disjoint c ℓ.coupon hne).mono_right (image_mono fun q hq => by
      obtain ⟨h1, h2⟩ := hq
      have : q = ((τ ℓ.coupon).column, q.2) := Prod.ext h1 rfl
      rw [this]
      exact τ.middle_mem_fan ℓ h2)
  obtain ⟨ε, hε, hth⟩ := hdis.exists_cthickenings hK hM.isClosed
  -- the chart is uniformly continuous on the band
  have huc := (τ ℓ.coupon).isCompact_band.uniformContinuousOn_of_continuous
    (τ ℓ.coupon).chart_contDiff.continuous.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨δ / 2, half_pos hδ, fun w hw hwδ => ?_⟩
  rw [Set.disjoint_left]
  rintro x hx ⟨q, hq, rfl⟩
  have hqb : q ∈ (τ ℓ.coupon).band := (τ ℓ.coupon).band_narrow_subset w hq
  have hmid : ((τ ℓ.coupon).column, q.2) ∈ (τ ℓ.coupon).band :=
    ⟨⟨by simp [(τ ℓ.coupon).halfWidth_pos.le], by simp [(τ ℓ.coupon).halfWidth_pos.le]⟩, hqb.2⟩
  have hnw : ((τ ℓ.coupon).narrow w).halfWidth ≤ w := by
    show (τ ℓ.coupon).narrowWidth w ≤ w
    rw [Tail.narrowWidth, if_pos hw]
    exact min_le_left _ _
  have hq1 : |q.1 - (τ ℓ.coupon).column| ≤ w := by
    have h1 : (τ ℓ.coupon).column - ((τ ℓ.coupon).narrow w).halfWidth ≤ q.1 := hq.1.1
    have h2 : q.1 ≤ (τ ℓ.coupon).column + ((τ ℓ.coupon).narrow w).halfWidth := hq.1.2
    rw [abs_le]
    constructor <;> linarith
  have hdist : dist q ((τ ℓ.coupon).column, q.2) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    linarith
  have hclose := hδ' q hqb _ hmid hdist
  -- the point of the narrowed band is near the image of the middle line
  have h1 : (τ ℓ.coupon).chart q ∈ cthickening ε ((τ c).chart '' (τ c).band) :=
    self_subset_cthickening _ hx
  have h2 : (τ ℓ.coupon).chart q ∈ cthickening ε ((τ ℓ.coupon).chart ''
      ({(τ ℓ.coupon).column} ×ˢ Icc (-(τ ℓ.coupon).depth) 0)) :=
    mem_cthickening_of_dist_le _ _ ε _
      ⟨((τ ℓ.coupon).column, q.2), ⟨mem_singleton _, hqb.2⟩, rfl⟩ hclose.le
  exact Set.disjoint_left.1 hth h1 h2

/-- **Narrow bands keep off the other bands.** Let `τ` be a system of tails that is clear for
all narrower bands. Below some half width, the narrowed band of a coupon with a leg does not meet
the band of another coupon. -/
theorem IsFanClear.exists_forall_disjoint_narrow (h : τ.IsFanClear) :
    ∃ w₀ > (0 : ℝ), ∀ (w : ℝ) (c c' : Fin D.graph.coupons), c ≠ c' →
      (∃ ℓ : D.graph.Leg, ℓ.coupon = c') → 0 < w → w ≤ w₀ →
        Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' ((τ c').narrow w).band) := by
  classical
  have key : ∀ p : Fin D.graph.coupons × Fin D.graph.coupons, ∃ w₀ > (0 : ℝ),
      p.1 ≠ p.2 → (∃ ℓ : D.graph.Leg, ℓ.coupon = p.2) → ∀ w : ℝ, 0 < w → w ≤ w₀ →
        Disjoint ((τ p.1).chart '' (τ p.1).band)
          ((τ p.2).chart '' ((τ p.2).narrow w).band) := by
    intro p
    by_cases hp : p.1 ≠ p.2 ∧ ∃ ℓ : D.graph.Leg, ℓ.coupon = p.2
    · obtain ⟨w₀, hw₀, hw⟩ := h.exists_disjoint_narrow hp.1 hp.2
      exact ⟨w₀, hw₀, fun _ _ => hw⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose w₀ hw₀ hw using key
  obtain ⟨m, hm, hle⟩ : ∃ m > (0 : ℝ), ∀ p, m ≤ w₀ p := by
    rcases isEmpty_or_nonempty (Fin D.graph.coupons × Fin D.graph.coupons) with hE | hE
    · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min w₀
      exact ⟨w₀ p₀, hw₀ p₀, hp₀⟩
  exact ⟨m, hm, fun w c c' hne hc' hw0 hwm =>
    hw (c, c') hne hc' w hw0 (hwm.trans (hle (c, c')))⟩

/-- **Narrow bands are disjoint.** Let `τ` be a system of tails that is clear for all narrower
bands. When all bands are narrowed below some half width, the bands of two coupons are disjoint
if one of them has a leg. -/
theorem IsFanClear.exists_forall_disjoint_band_narrow (h : τ.IsFanClear) :
    ∃ w₀ > (0 : ℝ), ∀ w : Fin D.graph.coupons → ℝ, (∀ c, 0 < w c ∧ w c ≤ w₀) →
      ∀ c c' : Fin D.graph.coupons, c ≠ c' →
        ((∃ ℓ : D.graph.Leg, ℓ.coupon = c) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = c') →
        Disjoint ((τ.narrow w c).chart '' (τ.narrow w c).band)
          ((τ.narrow w c').chart '' (τ.narrow w c').band) := by
  obtain ⟨w₀, hw₀, hw⟩ := h.exists_forall_disjoint_narrow
  refine ⟨w₀, hw₀, fun w hww c c' hne hleg => ?_⟩
  rcases hleg with hc | hc'
  · exact ((hw (w c) c' c hne.symm hc (hww c).1 (hww c).2).mono_left
      (image_mono ((τ c').band_narrow_subset (w c')))).symm
  · exact (hw (w c') c c' hne hc' (hww c').1 (hww c').2).mono_left
      (image_mono ((τ c).band_narrow_subset (w c)))

end TailSystem

end Diagram

end RibbonGraphB

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.Wall.RectTransition

/-!
# Ribbons in a chart of the thickened surface at the boundary

A chart `ψ` of a surface at a boundary point (`Skein.IsOrientedHalfDisc`) and a change of heights
`f` give the map `((x₀, x₁), h) ↦ (ψ (x₀, x₁), f h)` from the thickened closed half-plane to the
thickened surface (`Skein.KRel.halfChart`).  A *ribbon* is the composition of this map with a
map `γ` of a set of the plane into the thickened closed half-plane.  The ribbon is smooth on the
set where `γ` is, and its differential within the set is injective where the derivative of `γ`
is.  The standard strands and the standard cap of the pictures of the boundary relations are
such ribbons.

## Main definitions and results

* `Skein.KRel.halfChart ψ f`: the chart in the coordinates `((x₀, x₁), h)`.
* `Skein.KRel.contMDiffOn_halfChart_comp`: a ribbon is smooth.
* `Skein.KRel.injective_mfderivWithin_halfChart_comp`: a ribbon is an immersion where `γ` is.
* `Skein.KRel.injOn_prodMap_standardHalfBall`: `ψ × f` is injective on the standard half-ball.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The thickened closed half-plane in the coordinates `((x₀, x₁), h)`. -/
def halfZone : Set ((ℝ × ℝ) × ℝ) :=
  {z | 0 ≤ z.1.1}

/-- The point `((max x₀ 0, x₁), h)` of the thickened half-plane. -/
def halfZonePt (z : (ℝ × ℝ) × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (halfPlanePt z.1.1 z.1.2, z.2)

/-- The coordinates `((x₀, x₁), h)` of a point of the thickened half-plane. -/
def halfZoneCoord (y : EuclideanHalfSpace 2 × ℝ) : (ℝ × ℝ) × ℝ :=
  ((y.1.1 0, y.1.1 1), y.2)

/-- The map `((x₀, x₁), h) ↦ (ψ (x₀, x₁), f h)` from the thickened closed half-plane to the
thickened surface; points with `x₀ < 0` are read as points with `x₀ = 0`. -/
def halfChart (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) : S × ℝ :=
  (ψ (halfPlanePt z.1.1 z.1.2), f z.2)

omit [TopologicalSpace S] in
theorem halfChart_eq (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
    halfChart ψ f z = Prod.map ψ f (halfZonePt z) :=
  rfl

theorem halfZoneCoord_halfZonePt {z : (ℝ × ℝ) × ℝ} (hz : z ∈ halfZone) :
    halfZoneCoord (halfZonePt z) = z := by
  obtain ⟨⟨a, b⟩, h⟩ := z
  have ha : (0 : ℝ) ≤ a := hz
  simp only [halfZoneCoord, halfZonePt]
  rw [halfPlanePt_val_zero, halfPlanePt_val_one, max_eq_left ha]

theorem halfZonePt_halfZoneCoord (y : EuclideanHalfSpace 2 × ℝ) :
    halfZonePt (halfZoneCoord y) = y := by
  obtain ⟨x, h⟩ := y
  refine Prod.ext (halfPlane_ext ?_ ?_) rfl
  · change (halfPlanePt (x.1 0) (x.1 1)).val 0 = x.val 0
    rw [halfPlanePt_val_zero, max_eq_left x.2]
  · rfl

/-- The coordinates of the thickened half-plane are smooth. -/
theorem contMDiff_halfZoneCoord :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ halfZoneCoord := by
  have h1 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun y : EuclideanHalfSpace 2 × ℝ => (𝓡∂ 2) y.1 :=
    (𝓡∂ 2).contMDiff.comp contMDiff_fst
  have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => ((v 0, v 1) : ℝ × ℝ) :=
    (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).prodMk
      (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2)))
  have h3 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun y : EuclideanHalfSpace 2 × ℝ => ((y.1.1 0, y.1.1 1) : ℝ × ℝ) :=
    h2.contMDiff.comp h1
  have h4 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun y : EuclideanHalfSpace 2 × ℝ => y.2 := contMDiff_snd
  exact h3.prodMk_space h4

/-- The points of the thickened half-plane depend smoothly on their coordinates. -/
theorem contMDiffOn_halfZonePt :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ halfZonePt halfZone := by
  have hcont : Continuous fun z : (ℝ × ℝ) × ℝ => halfPlanePt z.1.1 z.1.2 :=
    continuous_halfPlanePt.comp continuous_fst
  have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ 2) ∞
      (fun z : (ℝ × ℝ) × ℝ => halfPlanePt z.1.1 z.1.2) halfZone := by
    intro z hz
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont.continuousWithinAt, ?_⟩
    rw [extChartAt_self_eq, contMDiffWithinAt_iff_contDiffWithinAt]
    have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => (!₂[z.1.1, z.1.2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact contDiff_fst.comp contDiff_fst
      · exact contDiff_snd.comp contDiff_fst
    refine h2.contDiffWithinAt.congr (fun w hw => ?_) ?_
    · have hw' : (0 : ℝ) ≤ w.1.1 := hw
      change (!₂[max w.1.1 0, w.1.2] : EuclideanSpace ℝ (Fin 2)) = _
      rw [max_eq_left hw']
    · have hz' : (0 : ℝ) ≤ z.1.1 := hz
      change (!₂[max z.1.1 0, z.1.2] : EuclideanSpace ℝ (Fin 2)) = _
      rw [max_eq_left hz']
  exact h1.prodMk contDiff_snd.contMDiff.contMDiffOn


section Chart

variable {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- The chart `ψ × f` of the thickened surface is smooth. -/
theorem contMDiff_prodMap_chart (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) (hf : ContDiff ℝ ∞ f) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ f) :=
  hψ.prodMap hf.contMDiff

/-- The differential of the chart `ψ × f` of the thickened surface is injective at every
point. -/
theorem injective_mfderiv_prodMap_chart (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ)
    (hψd : ∀ x, Injective (mfderiv (𝓡∂ 2) I ψ x)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ h, 0 < deriv f h) (y : EuclideanHalfSpace 2 × ℝ) :
    Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f) y) := by
  have h1 : MDifferentiableAt (𝓡∂ 2) I ψ y.1 := hψ.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f y.2 :=
    (hf.differentiable (by simp)).differentiableAt.mdifferentiableAt
  rw [mfderiv_prodMap h1 h2]
  have h3 : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f y.2) := by
    rw [mfderiv_eq_fderiv]
    have hd : HasDerivAt f (deriv f y.2) y.2 :=
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [hd.hasFDerivAt.fderiv]
    intro (a : ℝ) (b : ℝ) hab
    have hab' : a • deriv f y.2 = b • deriv f y.2 := hab
    exact mul_right_cancel₀ (M₀ := ℝ) (hf' y.2).ne' hab'
  intro a b hab
  exact Prod.ext (hψd y.1 (congrArg Prod.fst hab)) (h3 (congrArg Prod.snd hab))

/-- **A ribbon is smooth.**  The composition of the chart `((x₀, x₁), h) ↦ (ψ (x₀, x₁), f h)`
with a map which is smooth on a set of the plane and sends it into the thickened closed
half-plane is smooth on this set. -/
theorem contMDiffOn_halfChart_comp (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) (hf : ContDiff ℝ ∞ f)
    {γ : ℝ × ℝ → (ℝ × ℝ) × ℝ} {s : Set (ℝ × ℝ)} (hγ : ContDiffOn ℝ ∞ γ s)
    (hmaps : MapsTo γ s halfZone) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p => halfChart ψ f (γ p)) s :=
  (contMDiff_prodMap_chart hψ hf).comp_contMDiffOn
    (contMDiffOn_halfZonePt.comp hγ.contMDiffOn hmaps)

/-- **A ribbon is an immersion.**  The differential within a set of the composition of the chart
`((x₀, x₁), h) ↦ (ψ (x₀, x₁), f h)` with a map `γ` which is smooth on the set and sends it into
the thickened closed half-plane is injective at the points where the derivative of `γ` within
the set is injective. -/
theorem injective_mfderivWithin_halfChart_comp (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ)
    (hψd : ∀ x, Injective (mfderiv (𝓡∂ 2) I ψ x)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ h, 0 < deriv f h) {γ : ℝ × ℝ → (ℝ × ℝ) × ℝ} {s : Set (ℝ × ℝ)}
    (hγ : ContDiffOn ℝ ∞ γ s) (hmaps : MapsTo γ s halfZone) {p : ℝ × ℝ} (hp : p ∈ s)
    (hu : UniqueDiffWithinAt ℝ s p) (hd : Injective (fderivWithin ℝ γ s p)) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun p => halfChart ψ f (γ p)) s p) := by
  have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) s p := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu
  -- the lift of `γ` to the thickened half-plane
  have hlift : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => halfZonePt (γ p)) s :=
    contMDiffOn_halfZonePt.comp hγ.contMDiffOn hmaps
  have hliftd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun p => halfZonePt (γ p)) s p := (hlift p hp).mdifferentiableWithinAt (by simp)
  -- its differential is injective: the coordinates are a left inverse
  have hcoord : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) halfZoneCoord
      (halfZonePt (γ p)) := contMDiff_halfZoneCoord.mdifferentiableAt (by simp)
  have hcomp := mfderivWithin_comp p (hcoord.mdifferentiableWithinAt (s := univ)) hliftd
    (fun q _ => mem_univ _) hu'
  have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (halfZoneCoord ∘ fun p => halfZonePt (γ p)) s p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) γ s p :=
    mfderivWithin_congr_of_mem (fun q hq => halfZoneCoord_halfZonePt (hmaps hq)) hp
  rw [hcongr, mfderivWithin_eq_fderivWithin] at hcomp
  have hliftinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun p => halfZonePt (γ p)) s p) := by
    rw [hcomp] at hd
    exact Function.Injective.of_comp hd
  -- the chain rule for the chart
  have hchart : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f)
      (halfZonePt (γ p)) := (contMDiff_prodMap_chart hψ hf).mdifferentiableAt (by simp)
  have hcomp2 := mfderivWithin_comp p (hchart.mdifferentiableWithinAt (s := univ)) hliftd
    (fun q _ => mem_univ _) hu'
  rw [mfderivWithin_univ] at hcomp2
  change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
    (Prod.map ψ f ∘ fun p => halfZonePt (γ p)) s p)
  rw [hcomp2]
  exact (injective_mfderiv_prodMap_chart hψ hψd hf hf' _).comp hliftinj

end Chart

/-! ### The standard strands and the standard cap as ribbons -/

section Standard

variable {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

omit [TopologicalSpace S] in
/-- The chart `ψ × f` is injective on the standard half-ball. -/
theorem injOn_prodMap_standardHalfBall (hψ : InjOn ψ standardHalfDisc)
    (hf' : ∀ h, 0 < deriv f h) : InjOn (Prod.map ψ f) standardHalfBall := by
  rintro ⟨x, h⟩ ⟨hx, -⟩ ⟨x', h'⟩ ⟨hx', -⟩ e
  exact Prod.ext (hψ hx hx' (congrArg Prod.fst e))
    ((strictMono_of_deriv_pos hf').injective (congrArg Prod.snd e))

/-- The upper strand in the coordinates `((x₀, x₁), h)`: over the line `x₁ = -1`, its middle
line at the height `smoothTransition (1 - x₀)`, the transversal variable `s` at the height
`s / 4` above it. -/
def upperStrandCurve (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1, -1), Real.smoothTransition (1 - p.1) + p.2 / 4)

/-- The lower strand in the coordinates `((x₀, x₁), h)`: over the line `x₁ = 1`, its middle
line at the height `0`. -/
def lowerStrandCurve (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1, 1), p.2 / 4)

/-- The cap in the coordinates `((x₀, x₁), h)`: over the curve `q ↦ (3/2 + q², capCoord q)`,
its middle line at the height `0`. -/
def capCurve (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((3 / 2 + p.1 ^ 2, capCoord p.1), p.2 / 4)

theorem contDiff_capCurve : ContDiff ℝ ∞ capCurve :=
  (((contDiff_const.add (contDiff_fst.pow 2)).prodMk (contDiff_capCoord.comp contDiff_fst)).prodMk
    (contDiff_snd.div_const 4))

theorem capCurve_mem_halfZone (p : ℝ × ℝ) : capCurve p ∈ halfZone := by
  change (0 : ℝ) ≤ 3 / 2 + p.1 ^ 2
  positivity

/-- The derivative of the curve of the cap is injective. -/
theorem injective_fderiv_capCurve (p : ℝ × ℝ) : Injective (fderiv ℝ capCurve p) := by
  have hc : HasDerivAt capCoord (deriv capCoord p.1) p.1 :=
    (contDiff_capCoord.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => 3 / 2 + p.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h0 : HasDerivAt (fun x : ℝ => 3 / 2 + x ^ 2) (2 * p.1) p.1 := by
      simpa using (hasDerivAt_pow 2 p.1).const_add (3 / 2 : ℝ)
    exact h0.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => capCoord p.1)
      (deriv capCoord p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hc.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => p.2 / 4)
      ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have := (hasFDerivAt_snd (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_smul ((4 : ℝ)⁻¹)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp [div_eq_inv_mul]
  have h4 : HasFDerivAt capCurve ((((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv capCoord p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (h1.prodMk h2).prodMk h3
  rw [h4.fderiv]
  intro v w hvw
  have e1 : 2 * p.1 * v.1 = 2 * p.1 * w.1 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hvw
  have e2 : deriv capCoord p.1 * v.1 = deriv capCoord p.1 * w.1 :=
    congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hvw
  have e3 : (4 : ℝ)⁻¹ * v.2 = (4 : ℝ)⁻¹ * w.2 := congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hvw
  refine Prod.ext ?_ (mul_left_cancel₀ (by norm_num) e3)
  by_cases hp : p.1 = 0
  · rw [hp, deriv_capCoord_zero] at e2
    exact mul_left_cancel₀ (by norm_num) e2
  · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hp) e1

/-- The standard upper strand: the ribbon of `upperStrandCurve`. -/
def upperStrand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (p : ℝ × ℝ) : S × ℝ :=
  halfChart ψ f (upperStrandCurve p)

/-- The standard lower strand: the ribbon of `lowerStrandCurve`. -/
def lowerStrand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (p : ℝ × ℝ) : S × ℝ :=
  halfChart ψ f (lowerStrandCurve p)

/-- The standard cap: the ribbon of `capCurve`. -/
def capRibbon (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (p : ℝ × ℝ) : S × ℝ :=
  halfChart ψ f (capCurve p)

omit [TopologicalSpace S] in
theorem upperStrand_apply (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (x s : ℝ) :
    upperStrand ψ f (x, s) =
      (ψ (halfPlanePt x (-1)), f (Real.smoothTransition (1 - x) + s / 4)) :=
  rfl

omit [TopologicalSpace S] in
theorem lowerStrand_apply (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (x s : ℝ) :
    lowerStrand ψ f (x, s) = (ψ (halfPlanePt x 1), f (s / 4)) :=
  rfl

omit [TopologicalSpace S] in
theorem capRibbon_apply (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (q s : ℝ) :
    capRibbon ψ f (q, s) = (ψ (halfPlanePt (3 / 2 + q ^ 2) (capCoord q)), f (s / 4)) :=
  rfl

omit [TopologicalSpace S] in
/-- Where `q ≤ -1/√2` the cap is the upper strand, at `x₀ = 3/2 + q²`. -/
theorem capRibbon_eq_upperStrand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) {q : ℝ}
    (hq : q < 0) (hq2 : 1 / 2 ≤ q ^ 2) (s : ℝ) :
    capRibbon ψ f (q, s) = upperStrand ψ f (3 / 2 + q ^ 2, s) := by
  rw [capRibbon_apply, upperStrand_apply, capCoord_eq_neg_one hq hq2,
    Real.smoothTransition.zero_of_nonpos (by linarith), zero_add]

omit [TopologicalSpace S] in
/-- Where `q ≥ 1/√2` the cap is the lower strand, at `x₀ = 3/2 + q²`. -/
theorem capRibbon_eq_lowerStrand (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) {q : ℝ}
    (hq : 0 < q) (hq2 : 1 / 2 ≤ q ^ 2) (s : ℝ) :
    capRibbon ψ f (q, s) = lowerStrand ψ f (3 / 2 + q ^ 2, s) := by
  rw [capRibbon_apply, lowerStrand_apply, capCoord_eq_one hq hq2]

/-- The standard cap is smooth. -/
theorem contMDiff_capRibbon (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (capRibbon ψ f) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_halfChart_comp hψ hf contDiff_capCurve.contDiffOn
    fun p _ => capCurve_mem_halfZone p

/-- The differential of the standard cap is injective at every point. -/
theorem injective_mfderiv_capRibbon (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ)
    (hψd : ∀ x, Injective (mfderiv (𝓡∂ 2) I ψ x)) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ h, 0 < deriv f h) (p : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (capRibbon ψ f) p) := by
  rw [← mfderivWithin_univ]
  refine injective_mfderivWithin_halfChart_comp hψ hψd hf hf' contDiff_capCurve.contDiffOn
    (fun p _ => capCurve_mem_halfZone p) (mem_univ p) uniqueDiffWithinAt_univ ?_
  rw [fderivWithin_univ]
  exact injective_fderiv_capCurve p

end Standard

end Skein.KRel

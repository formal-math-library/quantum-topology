/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.ChartCoords
import Canon.Lemmas.Skein.BigonWallExchange.ParamSign

/-!
# The estimates of a chart of the strip near its wall

Let `ψ` be an orientation-preserving chart of the strip `[0, 1] × ℝ` at a point of a wall
(`Skein.IsOrientedHalfDisc`).  In the coordinates `q = (x₀, x₁)` of the half-plane the chart has
two real coordinates: the *level* `Skein.Bigon.chartLevel ψ` (the first coordinate in the strip)
and the *second coordinate* `Skein.Bigon.chartSecond ψ`.  On the boundary line `x₀ = 0` the
level is constant, so its derivative along the line vanishes, while its derivative in the
inward direction and the derivative of the second coordinate along the line do not vanish and
have the same sign: negative at the right wall, positive at the left wall.  By continuity of
the derivatives up to the boundary line and compactness of the segment `x₀ = 0`, `|x₁| ≤ 1`,
these signs persist on a part `0 < x₀ ≤ ρ₀`, `|x₁| ≤ 1` of the chart, and there the *mixed
Jacobians* (the derivative of the level taken at one point and that of the second coordinate at
another point) are positive.

## Main statements

* `Skein.Bigon.fderivWithin_fst_boundary_eq_zero`, `Skein.Bigon.fderivWithin_fst_boundary_neg`:
  the derivatives of the level on the boundary line.
* `Skein.Bigon.exists_chart_estimates`: the mixed Jacobians are positive near the wall, and the
  level varies with `x₀` in the direction given by the wall.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

open HalfPlaneBoundary Manifold

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-! ### Reading a function on the half-plane in the coordinates `(x₀, x₁)` -/

/-- The plane of the coordinates `(x₀, x₁)`, as the model plane of the half-plane. -/
def planeToModel : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The point `(x₀, x₁)` of the plane of the coordinates, in the model plane. -/
theorem planeToModel_apply (q : ℝ × ℝ) : planeToModel q = !₂[q.1, q.2] := by
  rw [vec_eq_smul_add_smul]
  rfl

/-- The direction of `x₀` is the first basis vector of the model plane. -/
theorem planeToModel_one_zero : planeToModel (1, 0) = EuclideanSpace.single 0 1 := by
  simp [planeToModel]

/-- The direction of `x₁` is the second basis vector of the model plane. -/
theorem planeToModel_zero_one : planeToModel (0, 1) = EuclideanSpace.single 1 1 := by
  simp [planeToModel]

/-- The points with `x₀ ≥ 0` go to the range of the model. -/
theorem planeToModel_mem_range {q : ℝ × ℝ} (hq : 0 ≤ q.1) : planeToModel q ∈ range (𝓡∂ 2) := by
  rw [planeToModel_apply]
  exact mem_range_model hq

/-- The boundary point `(0, u)`, read through the model. -/
theorem model_bpt_eq_planeToModel (u : ℝ) :
    ((𝓡∂ 2) (bpt u) : EuclideanSpace ℝ (Fin 2)) = planeToModel (0, u) := by
  rw [model_bpt, planeToModel_apply, vec_eq_smul_add_smul, zero_smul, zero_add]

/-- The boundary point `(0, u)` of the half-plane, in its two notations. -/
theorem bpt_eq_halfPlanePt (u : ℝ) : bpt u = halfPlanePt 0 u :=
  eq_halfPlanePt_zero (bpt_val_zero u) (bpt_val_one u)

section Read

variable {g : EuclideanHalfSpace 2 → ℝ}

/-- A function on the half-plane at the point `(x₀, x₁)`, `x₀ ≥ 0`, read through the model. -/
theorem comp_halfPlanePt_eq (g : EuclideanHalfSpace 2 → ℝ) {q : ℝ × ℝ} (hq : 0 ≤ q.1) :
    g (halfPlanePt q.1 q.2) = g ((𝓡∂ 2).symm (planeToModel q)) := by
  rw [planeToModel_apply, ← model_halfPlanePt hq, (𝓡∂ 2).left_inv]

/-- The derivative, at a point with `x₀ > 0`, of a function on the half-plane in the coordinates
`(x₀, x₁)` is its derivative within the closed half-plane of the model. -/
theorem hasFDerivAt_comp_halfPlanePt
    (hg : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => g ((𝓡∂ 2).symm z))
      (range (𝓡∂ 2))) {ξ : ℝ × ℝ} (hξ : 0 < ξ.1) :
    HasFDerivAt (fun q : ℝ × ℝ => g (halfPlanePt q.1 q.2))
      ((fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => g ((𝓡∂ 2).symm z)) (range (𝓡∂ 2))
        (planeToModel ξ)).comp planeToModel) ξ := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hD := (hg.differentiableOn (by simp) _ (planeToModel_mem_range hξ.le)).hasFDerivWithinAt
  have h1 := hD.comp ξ (planeToModel.hasFDerivAt.hasFDerivWithinAt (s := {q : ℝ × ℝ | 0 < q.1}))
    fun q hq => planeToModel_mem_range (le_of_lt hq)
  exact (h1.hasFDerivAt (hopen.mem_nhds hξ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds hξ) fun q hq => comp_halfPlanePt_eq g (le_of_lt hq))

end Read

/-! ### The derivatives where `x₀ > 0` -/

/-- The level of a chart of the bigon, read through the model of the half-plane, is smooth on
the closed half-plane. -/
theorem contDiffOn_fst_model (hψ : IsOrientedHalfDisc orientation ψ) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => ((ψ ((𝓡∂ 2).symm z)).1 : ℝ))
      (range (𝓡∂ 2)) := by
  have h : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ((ψ x).1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp hψ.1)
  exact (contMDiff_modelSpace_iff (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))).1 h

/-- The derivative of the level at a point with `x₀ > 0`. -/
theorem fderiv_chartLevel (hψ : IsOrientedHalfDisc orientation ψ) {ξ : ℝ × ℝ} (hξ : 0 < ξ.1) :
    fderiv ℝ (chartLevel ψ) ξ =
      (fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => ((ψ ((𝓡∂ 2).symm z)).1 : ℝ))
        (range (𝓡∂ 2)) (planeToModel ξ)).comp planeToModel :=
  (hasFDerivAt_comp_halfPlanePt (g := fun x => ((ψ x).1 : ℝ)) (contDiffOn_fst_model hψ) hξ).fderiv

/-- The derivative of the second coordinate at a point with `x₀ > 0`. -/
theorem fderiv_chartSecond (hψ : IsOrientedHalfDisc orientation ψ) {ξ : ℝ × ℝ} (hξ : 0 < ξ.1) :
    fderiv ℝ (chartSecond ψ) ξ =
      (fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => (ψ ((𝓡∂ 2).symm z)).2)
        (range (𝓡∂ 2)) (planeToModel ξ)).comp planeToModel :=
  (hasFDerivAt_comp_halfPlanePt (g := fun x => (ψ x).2) (contDiffOn_snd_model hψ) hξ).fderiv

/-! ### The derivatives on the boundary line -/

/-- The boundary line, read in the model plane, has the velocity `e₁`. -/
theorem hasDerivAt_model_bpt (u : ℝ) :
    HasDerivAt (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) u := by
  have h1 : (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2))) =
      fun t => t • EuclideanSpace.single 1 (1 : ℝ) := funext model_bpt
  rw [h1]
  simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- **The level along the boundary line.**  The level of a chart of the bigon at a boundary
point is constant on the boundary line, so its derivative in the direction of the line
vanishes at every boundary point. -/
theorem fderivWithin_fst_boundary_eq_zero (hψ : IsOrientedHalfDisc orientation ψ) (u : ℝ) :
    fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => ((ψ ((𝓡∂ 2).symm z)).1 : ℝ))
      (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u)) (EuclideanSpace.single 1 1) = 0 := by
  have hD := ((contDiffOn_fst_model hψ).differentiableOn (by simp) _
    (mem_range_self (bpt u))).hasFDerivWithinAt
  have hcomp := hasDerivWithinAt_univ.1
    (hD.comp_hasDerivWithinAt u (hasDerivAt_model_bpt u).hasDerivWithinAt (s := univ)
      fun t _ => mem_range_self _)
  have hconst : ((fun z : EuclideanSpace ℝ (Fin 2) => ((ψ ((𝓡∂ 2).symm z)).1 : ℝ)) ∘
      fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2))) = fun _ => ((ψ 0).1 : ℝ) := by
    funext t
    change ((ψ ((𝓡∂ 2).symm ((𝓡∂ 2) (bpt t)))).1 : ℝ) = _
    rw [(𝓡∂ 2).left_inv, bpt_eq_halfPlanePt, fst_halfPlanePt_eq hψ]
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const u _)

/-- **The level in the inward direction, at the right edge.**  The level of a chart of the
bigon at a point of the right edge decreases in the inward direction, with non-vanishing
derivative, at every boundary point: the level is largest on the wall, and the chart is an
immersion. -/
theorem fderivWithin_fst_boundary_neg (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) (u : ℝ) :
    fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => ((ψ ((𝓡∂ 2).symm z)).1 : ℝ))
      (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u)) (EuclideanSpace.single 0 1) < 0 := by
  have hφ := isOrientedHalfDisc_rightPull hψ h1
  obtain ⟨h10, hpos⟩ := fderivWithin_boundary hφ u
  have hdet : 0 < LinearMap.det
      (fderivWithin ℝ ((𝓡∂ 2) ∘ rightPull ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (Manifold.Orientation.preserves_ofModel_iff_det_fderivWithin _
      (hφ.1.mdifferentiable (by simp))).1 hφ.2.1 (bpt u)
  rw [det_eq, h10, zero_mul, sub_zero] at hdet
  have h00 := pos_of_mul_pos_left hdet hpos.le
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    (𝓡∂ 2) ∘ rightPull ψ ∘ (𝓡∂ 2).symm with hF
  set a : EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) (bpt u) with ha
  set D := fderivWithin ℝ F (range (𝓡∂ 2)) a with hDdef
  have hD : HasFDerivWithinAt F D (range (𝓡∂ 2)) a := hasFDerivWithinAt_model hφ.1 (bpt u)
  have hD0 : HasFDerivWithinAt (fun z => 1 + F z 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp D) (range (𝓡∂ 2)) a :=
    (((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := F a)).comp_hasFDerivWithinAt a
        hD).const_add 1
  have hFz : ∀ z, F z 0 = 1 / ((ψ ((𝓡∂ 2).symm z)).1 : ℝ) - 1 := fun z =>
    rightPull_val_zero hψ h1 _
  have hFa : 1 + F a 0 = 1 := by
    rw [hFz, ha, (𝓡∂ 2).left_inv, bpt_eq_halfPlanePt, fst_halfPlanePt_eq hψ, h1]
    norm_num
  have hinv := (hasDerivAt_inv (x := 1 + F a 0) (by rw [hFa]; exact one_ne_zero)
    ).comp_hasFDerivWithinAt a hD0
  have key : ∀ z, ((ψ ((𝓡∂ 2).symm z)).1 : ℝ) = ((fun x : ℝ => x⁻¹) ∘ fun z => 1 + F z 0) z := by
    intro z
    change _ = (1 + F z 0)⁻¹
    rw [hFz, add_sub_cancel, one_div, inv_inv]
  rw [(hinv.congr (fun z _ => key z) (key a)).fderivWithin
    ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _)), hFa]
  change -(1 ^ 2)⁻¹ * D (EuclideanSpace.single 0 1) 0 < 0
  rw [one_pow, inv_one]
  linarith

/-! ### Near the wall -/

/-- An open set of pairs of points of the plane which contains the pairs of points of the
segment `x₀ = 0`, `|x₁| ≤ 1` contains the pairs of points of a box `0 ≤ x₀ ≤ ρ₀`, `|x₁| ≤ 1`. -/
theorem exists_box_prod_box_subset {U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hU : IsOpen U)
    (hC : (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ×ˢ (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ⊆ U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧
      (Icc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1) ×ˢ (Icc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1) ⊆ U := by
  have hK : IsCompact
      ((({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ×ˢ (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_singleton.prod isCompact_Icc).prod (isCompact_singleton.prod isCompact_Icc)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hC
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num), min_le_right _ _, ?_⟩
  rintro ⟨ξ, η⟩ ⟨⟨hξ0, hξ1⟩, hη0, hη1⟩
  refine hthick (Metric.mem_thickening_iff.2 ⟨((0, ξ.2), (0, η.2)), ⟨⟨rfl, hξ1⟩, rfl, hη1⟩, ?_⟩)
  have hle : ∀ x ∈ Icc (0 : ℝ) (min (δ / 2) (1 / 2)), dist x 0 < δ := fun x hx => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2.trans (min_le_left _ _)]
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self]
  exact max_lt (max_lt (hle _ hξ0) hδ) (max_lt (hle _ hη0) hδ)

/-- **The estimates at the right edge.**  For a chart of the bigon at a point of the right edge
there is `ρ₀ > 0` such that on the part `0 < x₀ ≤ ρ₀`, `|x₁| ≤ 1` of the chart the mixed
Jacobians of the level and of the second coordinate are positive, and the level decreases in the
direction of `x₀`. -/
theorem exists_chart_estimates_of_right (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧
      (∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < fderiv ℝ (chartLevel ψ) ξ (1, 0) * fderiv ℝ (chartSecond ψ) η (0, 1) -
          fderiv ℝ (chartLevel ψ) ξ (0, 1) * fderiv ℝ (chartSecond ψ) η (1, 0)) ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, fderiv ℝ (chartLevel ψ) ξ (1, 0) < 0 := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := range (𝓡∂ 2)
  have hSu : UniqueDiffOn ℝ S := (𝓡∂ 2).uniqueDiffOn
  set Λ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => ((ψ ((𝓡∂ 2).symm z)).1 : ℝ)
  set Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (ψ ((𝓡∂ 2).symm z)).2
  have hcL : ContinuousOn (fun z => fderivWithin ℝ Λ S z) S :=
    (contDiffOn_fst_model hψ).continuousOn_fderivWithin hSu (by simp)
  have hcS : ContinuousOn (fun z => fderivWithin ℝ Y S z) S :=
    (contDiffOn_snd_model hψ).continuousOn_fderivWithin hSu (by simp)
  -- the points with `x₀ < 0` are read as points of the boundary line
  set c : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => planeToModel (max q.1 0, q.2)
  have hcc : Continuous c :=
    planeToModel.continuous.comp ((continuous_fst.max continuous_const).prodMk continuous_snd)
  have hcmem : ∀ q, c q ∈ S := fun q => planeToModel_mem_range (le_max_right _ _)
  have hpart : ∀ G : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContinuousOn (fun z => fderivWithin ℝ G S z) S → ∀ v : EuclideanSpace ℝ (Fin 2),
        Continuous fun q => fderivWithin ℝ G S (c q) v := fun G hG v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hG.comp_continuous hcc hcmem)
  set U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p |
    0 < fderivWithin ℝ Λ S (c p.1) (EuclideanSpace.single 0 1) *
        fderivWithin ℝ Y S (c p.2) (EuclideanSpace.single 1 1) -
      fderivWithin ℝ Λ S (c p.1) (EuclideanSpace.single 1 1) *
        fderivWithin ℝ Y S (c p.2) (EuclideanSpace.single 0 1) ∧
    fderivWithin ℝ Λ S (c p.1) (EuclideanSpace.single 0 1) < 0}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const
      ((((hpart Λ hcL _).comp continuous_fst).mul ((hpart Y hcS _).comp continuous_snd)).sub
        (((hpart Λ hcL _).comp continuous_fst).mul
          ((hpart Y hcS _).comp continuous_snd)))).inter
      (isOpen_lt ((hpart Λ hcL _).comp continuous_fst) continuous_const)
  have hC : (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ×ˢ (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ⊆ U := by
    rintro ⟨⟨x₀, x₁⟩, ⟨y₀, y₁⟩⟩ ⟨⟨hx0, -⟩, hy0, -⟩
    obtain rfl : x₀ = 0 := hx0
    obtain rfl : y₀ = 0 := hy0
    have e : ∀ t : ℝ, c (0, t) = (𝓡∂ 2) (bpt t) := fun t => by
      rw [model_bpt_eq_planeToModel]
      change planeToModel (max (0 : ℝ) 0, t) = planeToModel (0, t)
      rw [max_self]
    change 0 < fderivWithin ℝ Λ S (c (0, x₁)) (EuclideanSpace.single 0 1) *
        fderivWithin ℝ Y S (c (0, y₁)) (EuclideanSpace.single 1 1) -
      fderivWithin ℝ Λ S (c (0, x₁)) (EuclideanSpace.single 1 1) *
        fderivWithin ℝ Y S (c (0, y₁)) (EuclideanSpace.single 0 1) ∧
      fderivWithin ℝ Λ S (c (0, x₁)) (EuclideanSpace.single 0 1) < 0
    rw [e, e, fderivWithin_fst_boundary_eq_zero hψ x₁, zero_mul, sub_zero]
    exact ⟨mul_pos_of_neg_of_neg (fderivWithin_fst_boundary_neg hψ h1 x₁)
      (fderivWithin_snd_boundary_neg hψ h1 y₁), fderivWithin_fst_boundary_neg hψ h1 x₁⟩
  obtain ⟨ρ₀, hρ₀, hρ₀', hbox⟩ := exists_box_prod_box_subset hU hC
  have hcξ : ∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, c ξ = planeToModel ξ := fun ξ hξ => by
    change planeToModel (max ξ.1 0, ξ.2) = planeToModel ξ
    rw [max_eq_left hξ.1.1.le]
  have hmem : ∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      (ξ, η) ∈ U := fun ξ hξ η hη =>
    hbox ⟨⟨Ioc_subset_Icc_self hξ.1, hξ.2⟩, Ioc_subset_Icc_self hη.1, hη.2⟩
  refine ⟨ρ₀, hρ₀, hρ₀', fun ξ hξ η hη => ?_, fun ξ hξ => ?_⟩
  · have h := (hmem ξ hξ η hη).1
    rw [fderiv_chartLevel hψ hξ.1.1, fderiv_chartSecond hψ hη.1.1]
    simp only [ContinuousLinearMap.comp_apply, planeToModel_one_zero, planeToModel_zero_one]
    rw [← hcξ ξ hξ, ← hcξ η hη]
    exact h
  · have h := (hmem ξ hξ ξ hξ).2
    rw [fderiv_chartLevel hψ hξ.1.1]
    simp only [ContinuousLinearMap.comp_apply, planeToModel_one_zero]
    rw [← hcξ ξ hξ]
    exact h

/-- **The estimates of a chart of the strip near its wall**, at both walls.  There is `ρ₀ > 0`
such that on the part `0 < x₀ ≤ ρ₀`, `|x₁| ≤ 1` of the chart: the mixed Jacobians of the level
and of the second coordinate are positive (the derivative of the level at one point `ξ`, of the
second coordinate at another point `η`), and the level varies with `x₀` in the direction given
by the order of the second coordinates of the two points `(0, 1)`, `(0, -1)` of the wall, which
is also the direction given by the wall: the level decreases at the right wall and increases at
the left wall.

On the wall segment `x₀ = 0`, `|x₁| ≤ 1` the derivative of the level along the wall vanishes
(`fderivWithin_fst_boundary_eq_zero`), its inward derivative and the derivative of the second
coordinate along the wall are negative at the right wall (`fderivWithin_fst_boundary_neg`,
`fderivWithin_snd_boundary_neg`), so the mixed Jacobians are positive there; the derivatives
within the closed half-plane are continuous up to the wall and the set of pairs of points of
the segment is compact (`exists_box_prod_box_subset`).  The left wall is reduced to the right
wall by the rotation of the bigon, which changes the sign of both coordinates. -/
theorem exists_chart_estimates (hψ : IsOrientedHalfDisc orientation ψ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2 ∧
      (∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < fderiv ℝ (chartLevel ψ) ξ (1, 0) * fderiv ℝ (chartSecond ψ) η (0, 1) -
          fderiv ℝ (chartLevel ψ) ξ (0, 1) * fderiv ℝ (chartSecond ψ) η (1, 0)) ∧
      (∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < fderiv ℝ (chartLevel ψ) ξ (1, 0) *
          (chartSecond ψ (0, 1) - chartSecond ψ (0, -1))) ∧
      (∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) ξ (1, 0)) := by
  have hb : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  rcases (mem_boundary_strip_iff _).1 hb with h0 | h1
  · have h1 : (((rotate ∘ ψ) 0).1 : ℝ) = 1 := by
      change 1 - ((ψ 0).1 : ℝ) = 1
      rw [h0, sub_zero]
    have hψ' := isOrientedHalfDisc_rotate_comp hψ
    obtain ⟨ρ₀, hρ₀, hρ₀', hJ, hL⟩ := exists_chart_estimates_of_right hψ' h1
    have eL : chartLevel (rotate ∘ ψ) = fun q => 1 - chartLevel ψ q := rfl
    have eS : chartSecond (rotate ∘ ψ) = fun q => -chartSecond ψ q := rfl
    have dL : ∀ ξ, fderiv ℝ (chartLevel (rotate ∘ ψ)) ξ = -fderiv ℝ (chartLevel ψ) ξ :=
      fun ξ => by rw [eL, fderiv_const_sub]
    have dS : ∀ ξ, fderiv ℝ (chartSecond (rotate ∘ ψ)) ξ = -fderiv ℝ (chartSecond ψ) ξ :=
      fun ξ => by rw [eS, fderiv_fun_neg]
    have hmono : chartSecond ψ (0, -1) < chartSecond ψ (0, 1) :=
      snd_halfPlanePt_lt hψ (r := false) h0 (show (-1 : ℝ) < 1 by norm_num)
    have hpos : ∀ ξ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
        0 < fderiv ℝ (chartLevel ψ) ξ (1, 0) := fun ξ hξ => by
      have h := hL ξ hξ
      rw [dL, neg_apply] at h
      linarith
    refine ⟨ρ₀, hρ₀, hρ₀', fun ξ hξ η hη => ?_, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · have h := hJ ξ hξ η hη
      rw [dL, dS] at h
      simp only [neg_apply, neg_mul_neg] at h
      exact h
    · exact mul_pos (hpos ξ hξ) (by linarith)
    · rw [h0]
      linarith [hpos ξ hξ]
  · obtain ⟨ρ₀, hρ₀, hρ₀', hJ, hL⟩ := exists_chart_estimates_of_right hψ h1
    have hmono : chartSecond ψ (0, 1) < chartSecond ψ (0, -1) :=
      strictAnti_snd_halfPlanePt hψ h1 (show (-1 : ℝ) < 1 by norm_num)
    refine ⟨ρ₀, hρ₀, hρ₀', hJ, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · exact mul_pos_of_neg_of_neg (hL ξ hξ) (by linarith)
    · rw [h1]
      linarith [hL ξ hξ]

end Skein.Bigon

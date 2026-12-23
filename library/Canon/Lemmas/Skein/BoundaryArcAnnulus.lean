/-
Arcs of the boundary circle of the closed annulus: direction, interiors, reparametrisations;
the collar map of the annulus.
-/
import Canon.Lemmas.Skein.AnnulusBoundaryCharts
import Canon.Lemmas.Skein.BigonHalves
import Canon.Lemmas.Skein.BoundaryDirection

/-!
# Arcs of the boundary circle of the closed annulus

The boundary circle `circle × {0}` of the closed annulus is parametrised by the angle
(`Surface.CutExamples.annulusPt`), injectively on the interval `[0, 6]`, and
`Surface.CutExamples.annulusEdgeParam u₀ u₁` is the affine parametrisation by the unit interval
of the arc from the angle `u₀` to the angle `u₁`.  This file collects what is needed to use
these arcs as boundary arcs of marked surfaces, and studies the collar map
`(z, t) ↦ (z, t / 2)` of the annulus, which fixes this boundary circle.

## Main definitions

* `Surface.CutExamples.annulusShrink`: the collar map `(z, t) ↦ (z, t / 2)` of the annulus onto
  its half `circle × [0, 1/2]`.

## Main statements

* `Skein.BoundaryDirection.exists_deriv_eq_mul_of_eventually_eq`: if two curves in the boundary
  of an oriented surface, given in two orientation-preserving charts at the boundary, coincide
  near a parameter, their speeds there differ by a positive factor.
* `Surface.CutExamples.exists_deriv_eq_mul_of_eventually_eq_annulusPt`: the case of a curve
  `t ↦ annulusPt (k t)` of the boundary circle of the annulus.
* `Surface.CutExamples.exists_chart_annulusEdgeParam`: the arc `annulusEdgeParam u₀ u₁` in a
  chart of the annulus at its boundary.
* `Surface.CutExamples.isEmbedding_domRestrict_annulusEdgeParam`: its restriction to the open
  interval is an embedding.
* `Surface.CutExamples.disjoint_image_Ioo_annulusEdgeParam`,
  `Surface.CutExamples.not_disjoint_image_Ioo_annulusEdgeParam`: when the interiors of two arcs
  are disjoint.
* `Surface.CutExamples.exists_reparam_annulusEdgeParam_iff`: one arc is an increasing
  reparametrisation of a part of another exactly when its interval of angles lies in that of
  the other.
* `Surface.CutExamples.contMDiff_annulusShrink`, `Surface.CutExamples.isEmbedding_annulusShrink`,
  `Surface.CutExamples.preserves_annulusShrink`: the collar map is a smooth embedding that
  preserves orientation; it fixes the boundary circle `circle × {0}`
  (`Surface.CutExamples.annulusShrink_annulusPt`), is not surjective and sends the boundary
  circle `circle × {1}` into the interior.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace BoundaryDirection

open HalfPlaneBoundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- If the curves `t ↦ ψ (0, -g t)` and `t ↦ ψ' (0, -k t)`, for two orientation-preserving
charts `ψ` and `ψ'` of an oriented surface at its boundary, coincide near a parameter `t₀` of
the unit interval, then the derivative of `k` at `t₀` is a positive multiple of that of `g`:
the two curves run along the boundary in the same direction, and one stops only if the other
does. -/
theorem exists_deriv_eq_mul_of_eventually_eq {ψ ψ' : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (hψ' : IsOrientedHalfDisc o ψ') {g k : ℝ → ℝ}
    {t₀ : unitInterval} (hg : DifferentiableAt ℝ g t₀) (hk : DifferentiableAt ℝ k t₀)
    (h : ∀ᶠ t : unitInterval in 𝓝 t₀, ψ (bpt (-g t)) = ψ' (bpt (-k t))) :
    ∃ c : ℝ, 0 < c ∧ deriv k t₀ = c * deriv g t₀ := by
  have hz : ψ (bpt (-g t₀)) = ψ' (bpt (-k t₀)) := h.self_of_nhds
  obtain ⟨w, w', hw, hw', hpos⟩ := exists_hasDerivAt_chart hψ hψ' hz
  have h1 : HasDerivAt (fun t : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-g t₀))) (ψ (bpt (-g t))))
      ((-deriv g t₀) • w) t₀ := by
    have h0 := HasDerivAt.scomp (h := fun t : ℝ => -g t) (t₀ : ℝ) hw hg.hasDerivAt.fun_neg
    exact h0
  have h2 : HasDerivAt (fun t : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-g t₀))) (ψ' (bpt (-k t))))
      ((-deriv k t₀) • w') t₀ := by
    have h0 := HasDerivAt.scomp (h := fun t : ℝ => -k t) (t₀ : ℝ) hw' hk.hasDerivAt.fun_neg
    exact h0
  have heq : (fun t : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-g t₀))) (ψ (bpt (-g t))))
      =ᶠ[𝓝[Icc 0 1] (t₀ : ℝ)]
        fun t => extChartAt (𝓡∂ 2) (ψ (bpt (-g t₀))) (ψ' (bpt (-k t))) := by
    have h0 := (eventually_nhds_subtype_iff (Icc (0 : ℝ) 1) t₀
      (fun t => ψ (bpt (-g t)) = ψ' (bpt (-k t)))).1 h
    filter_upwards [h0] with t ht
    rw [ht]
  have h3 : (-deriv g t₀) • w = (-deriv k t₀) • w' :=
    ((uniqueDiffOn_Icc zero_lt_one) (t₀ : ℝ) t₀.2).eq_deriv _ h1.hasDerivWithinAt
      (h2.hasDerivWithinAt.congr_of_eventuallyEq heq (by rw [hz]))
  have h4 : deriv g t₀ * w 1 = deriv k t₀ * w' 1 := by
    have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
    simp only [PiLp.smul_apply, smul_eq_mul] at h5
    linarith
  have hw1 : w' 1 ≠ 0 := by
    intro e
    rw [e, mul_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨w 1 / w' 1, ?_, ?_⟩
  · have e : w 1 / w' 1 = w 1 * w' 1 / (w' 1 * w' 1) := by field_simp
    rw [e]
    exact div_pos hpos (mul_self_pos.2 hw1)
  · field_simp
    linarith

end BoundaryDirection

end Skein

namespace Surface.CutExamples

open Skein Skein.HalfPlaneBoundary

/-- The point of the boundary circle of the annulus at the angle `u` is the image of the
boundary point `(0, -u)` of the half-plane under the chart `annulusChart 1 0`. -/
theorem annulusPt_eq_annulusChart (u : ℝ) :
    annulusPt u = annulusChart 1 0 ⟨!₂[0, -u], by simp⟩ := by
  have h := annulusChart_bpt 1 0 (-u)
  rw [show (0 : ℝ) - 1 * -u = u by ring] at h
  exact h.symm

/-- If a curve `t ↦ annulusPt (k t)` of the boundary circle of the annulus coincides near a
parameter `t₀` of the unit interval with the curve `t ↦ ψ (0, -g t)`, for an
orientation-preserving chart `ψ` of the annulus at its boundary, then the derivative of `k` at
`t₀` is a positive multiple of that of `g`. -/
theorem exists_deriv_eq_mul_of_eventually_eq_annulusPt {ψ : EuclideanHalfSpace 2 → Annulus}
    (hψ : IsOrientedHalfDisc annulusOrientation ψ) {g k : ℝ → ℝ} {t₀ : unitInterval}
    (hg : DifferentiableAt ℝ g t₀) (hk : DifferentiableAt ℝ k t₀)
    (h : ∀ᶠ t : unitInterval in 𝓝 t₀, annulusPt (k t) = ψ ⟨!₂[0, -g t], by simp⟩) :
    ∃ c : ℝ, 0 < c ∧ deriv k t₀ = c * deriv g t₀ := by
  refine BoundaryDirection.exists_deriv_eq_mul_of_eventually_eq hψ
    (isOrientedHalfDisc_annulusChart one_pos le_rfl 0) hg hk ?_
  filter_upwards [h] with t ht
  exact ht.symm.trans (annulusPt_eq_annulusChart (k t))

/-- The arc `annulusEdgeParam u₀ u₁` of the boundary circle in a chart of the annulus at its
boundary: it is the curve `t ↦ ψ (0, -g t)` for the affine function `g` with the constant
derivative `u₁ - u₀`. -/
theorem exists_chart_annulusEdgeParam (u₀ u₁ : ℝ) :
    ∃ (ψ : EuclideanHalfSpace 2 → Annulus) (g : ℝ → ℝ),
      IsOrientedHalfDisc annulusOrientation ψ ∧ ContDiff ℝ ∞ g ∧
        (∀ s, deriv g s = u₁ - u₀) ∧
          ∀ t : unitInterval, annulusEdgeParam u₀ u₁ t = ψ ⟨!₂[0, -g t], by simp⟩ := by
  refine ⟨annulusChart 1 0, fun s => u₀ + s * (u₁ - u₀),
    isOrientedHalfDisc_annulusChart one_pos le_rfl 0, ?_, fun s => ?_,
    fun t => annulusPt_eq_annulusChart _⟩
  · exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · have h : HasDerivAt (fun s : ℝ => u₀ + s * (u₁ - u₀)) (1 * (u₁ - u₀)) s :=
      ((hasDerivAt_id s).mul_const (u₁ - u₀)).const_add u₀
    rw [h.deriv, one_mul]

/-- The arc `annulusEdgeParam u₀ u₁` is continuous. -/
theorem continuous_annulusEdgeParam (u₀ u₁ : ℝ) : Continuous (annulusEdgeParam u₀ u₁) :=
  continuous_annulusPt.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))

/-- The angles of the points of the arc `annulusEdgeParam u₀ u₁` lie in `[0, 6]` when `u₀` and
`u₁` do. -/
theorem add_mul_sub_mem_Icc {u₀ u₁ : ℝ} (h₀ : u₀ ∈ Icc (0 : ℝ) 6) (h₁ : u₁ ∈ Icc (0 : ℝ) 6)
    (t : unitInterval) : u₀ + t * (u₁ - u₀) ∈ Icc (0 : ℝ) 6 := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  constructor
  · nlinarith [h₀.1, h₁.1]
  · nlinarith [h₀.2, h₁.2]

/-- For two different angles `u₀`, `u₁` of `[0, 6]` the arc `annulusEdgeParam u₀ u₁` is
injective. -/
theorem injective_annulusEdgeParam {u₀ u₁ : ℝ} (h₀ : u₀ ∈ Icc (0 : ℝ) 6)
    (h₁ : u₁ ∈ Icc (0 : ℝ) 6) (h : u₀ ≠ u₁) : Function.Injective (annulusEdgeParam u₀ u₁) := by
  intro t t' e
  have h1 : u₀ + t * (u₁ - u₀) = u₀ + t' * (u₁ - u₀) :=
    injOn_annulusPt (add_mul_sub_mem_Icc h₀ h₁ t) (add_mul_sub_mem_Icc h₀ h₁ t') e
  have h2 : (t : ℝ) = t' := mul_right_cancel₀ (sub_ne_zero.2 h.symm) (add_left_cancel h1)
  exact Subtype.ext h2

/-- For two different angles `u₀`, `u₁` of `[0, 6]` the restriction of the arc
`annulusEdgeParam u₀ u₁` to the open interval is an embedding. -/
theorem isEmbedding_domRestrict_annulusEdgeParam {u₀ u₁ : ℝ} (h₀ : u₀ ∈ Icc (0 : ℝ) 6)
    (h₁ : u₁ ∈ Icc (0 : ℝ) 6) (h : u₀ ≠ u₁) :
    Topology.IsEmbedding ((Ioo (0 : unitInterval) 1).domRestrict (annulusEdgeParam u₀ u₁)) :=
  ((continuous_annulusEdgeParam u₀ u₁).isClosedEmbedding
    (injective_annulusEdgeParam h₀ h₁ h)).isEmbedding.comp Topology.IsEmbedding.subtypeVal

/-- An arc `annulusEdgeParam u₀ u₁` with angles in `[0, 6]` determines its two angles. -/
theorem annulusEdgeParam_eq_iff {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 6)
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 6) (hv₀ : v₀ ∈ Icc (0 : ℝ) 6) (hv₁ : v₁ ∈ Icc (0 : ℝ) 6) :
    annulusEdgeParam u₀ u₁ = annulusEdgeParam v₀ v₁ ↔ u₀ = v₀ ∧ u₁ = v₁ := by
  constructor
  · intro e
    have h0 : u₀ + ((0 : unitInterval) : ℝ) * (u₁ - u₀) =
        v₀ + ((0 : unitInterval) : ℝ) * (v₁ - v₀) :=
      injOn_annulusPt (add_mul_sub_mem_Icc hu₀ hu₁ 0) (add_mul_sub_mem_Icc hv₀ hv₁ 0)
        (congrFun e 0)
    have h1 : u₀ + ((1 : unitInterval) : ℝ) * (u₁ - u₀) =
        v₀ + ((1 : unitInterval) : ℝ) * (v₁ - v₀) :=
      injOn_annulusPt (add_mul_sub_mem_Icc hu₀ hu₁ 1) (add_mul_sub_mem_Icc hv₀ hv₁ 1)
        (congrFun e 1)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, add_zero, one_mul] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The interior of the arc `annulusEdgeParam u₀ u₁`, for `u₀ < u₁`, consists of the points of
the circle with an angle strictly between `u₀` and `u₁`. -/
theorem image_Ioo_annulusEdgeParam {u₀ u₁ : ℝ} (h : u₀ < u₁) :
    annulusEdgeParam u₀ u₁ '' Ioo (0 : unitInterval) 1 = annulusPt '' Ioo u₀ u₁ := by
  have hd : 0 < u₁ - u₀ := sub_pos.2 h
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h0 : (0 : ℝ) < t := ht.1
    have h1 : (t : ℝ) < 1 := ht.2
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have h0 : 0 < (u - u₀) / (u₁ - u₀) := div_pos (by linarith [hu.1]) hd
    have h1 : (u - u₀) / (u₁ - u₀) < 1 := (div_lt_one hd).2 (by linarith [hu.2])
    refine ⟨⟨(u - u₀) / (u₁ - u₀), h0.le, h1.le⟩, ⟨h0, h1⟩, ?_⟩
    change annulusPt (u₀ + (u - u₀) / (u₁ - u₀) * (u₁ - u₀)) = annulusPt u
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- The interiors of two arcs of the boundary circle with angles in `[0, 6]` are disjoint when
the interval of angles of the first ends before that of the second begins; the two arcs may
have an end point in common. -/
theorem disjoint_image_Ioo_annulusEdgeParam {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (h : u₁ ≤ v₀) (h0 : 0 ≤ u₀) (h6 : v₁ ≤ 6) :
    Disjoint (annulusEdgeParam u₀ u₁ '' Ioo (0 : unitInterval) 1)
      (annulusEdgeParam v₀ v₁ '' Ioo (0 : unitInterval) 1) := by
  rw [image_Ioo_annulusEdgeParam hu, image_Ioo_annulusEdgeParam hv, Set.disjoint_left]
  rintro _ ⟨u, hu', rfl⟩ ⟨v, hv', e⟩
  have h1 := injOn_annulusPt (show v ∈ Icc (0 : ℝ) 6 from
      ⟨by linarith [hu'.1, hv'.1], by linarith [hv'.2]⟩)
    (show u ∈ Icc (0 : ℝ) 6 from ⟨by linarith [hu'.1], by linarith [hu'.2, hv'.1]⟩) e
  linarith [hu'.2, hv'.1]

/-- The interiors of two arcs of the boundary circle meet when their intervals of angles
overlap. -/
theorem not_disjoint_image_Ioo_annulusEdgeParam {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (h : v₀ < u₁) (h' : u₀ < v₁) :
    ¬ Disjoint (annulusEdgeParam u₀ u₁ '' Ioo (0 : unitInterval) 1)
      (annulusEdgeParam v₀ v₁ '' Ioo (0 : unitInterval) 1) := by
  rw [image_Ioo_annulusEdgeParam hu, image_Ioo_annulusEdgeParam hv, Set.not_disjoint_iff]
  have hlt : max u₀ v₀ < min u₁ v₁ := max_lt (lt_min hu h') (lt_min h hv)
  have h1 : max u₀ v₀ < (max u₀ v₀ + min u₁ v₁) / 2 := by linarith
  have h2 : (max u₀ v₀ + min u₁ v₁) / 2 < min u₁ v₁ := by linarith
  exact ⟨annulusPt ((max u₀ v₀ + min u₁ v₁) / 2),
    ⟨_, ⟨lt_of_le_of_lt (le_max_left _ _) h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩, rfl⟩,
    ⟨_, ⟨lt_of_le_of_lt (le_max_right _ _) h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩, rfl⟩⟩

/-- For angles in `[0, 6]`, the arc `annulusEdgeParam u₀ u₁` is the arc
`annulusEdgeParam v₀ v₁` run through a closed subinterval by an increasing smooth change of
parameter exactly when the interval of angles `[u₀, u₁]` lies in `[v₀, v₁]`. -/
theorem exists_reparam_annulusEdgeParam_iff {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 6) (hu₁ : u₁ ∈ Icc (0 : ℝ) 6) (hv₀ : v₀ ∈ Icc (0 : ℝ) 6)
    (hv₁ : v₁ ∈ Icc (0 : ℝ) 6) :
    (∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      ∀ t : unitInterval, ∃ t' : unitInterval, (t' : ℝ) = φ t ∧
        id (annulusEdgeParam u₀ u₁ t) = annulusEdgeParam v₀ v₁ t') ↔ v₀ ≤ u₀ ∧ u₁ ≤ v₁ := by
  have hd : 0 < v₁ - v₀ := sub_pos.2 hv
  constructor
  · rintro ⟨φ, -, -, hφ⟩
    obtain ⟨t, -, e⟩ := hφ 0
    obtain ⟨t', -, e'⟩ := hφ 1
    have h0 : u₀ + ((0 : unitInterval) : ℝ) * (u₁ - u₀) = v₀ + t * (v₁ - v₀) :=
      injOn_annulusPt (add_mul_sub_mem_Icc hu₀ hu₁ 0) (add_mul_sub_mem_Icc hv₀ hv₁ t) e
    have h1 : u₀ + ((1 : unitInterval) : ℝ) * (u₁ - u₀) = v₀ + t' * (v₁ - v₀) :=
      injOn_annulusPt (add_mul_sub_mem_Icc hu₀ hu₁ 1) (add_mul_sub_mem_Icc hv₀ hv₁ t') e'
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, add_zero, one_mul] at h0 h1
    have ht := t.2.1
    have ht' := t'.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun s => (u₀ - v₀ + s * (u₁ - u₀)) / (v₁ - v₀), ?_, fun s => ?_, fun t => ?_⟩
    · exact (contDiff_const.add (contDiff_id.mul contDiff_const)).div_const _
    · have h : HasDerivAt (fun s : ℝ => (u₀ - v₀ + s * (u₁ - u₀)) / (v₁ - v₀))
          (1 * (u₁ - u₀) / (v₁ - v₀)) s :=
        (((hasDerivAt_id s).mul_const (u₁ - u₀)).const_add (u₀ - v₀)).div_const (v₁ - v₀)
      rw [h.deriv, one_mul]
      exact div_pos (sub_pos.2 hu) hd
    · have ht0 := t.2.1
      have ht1 := t.2.2
      have hnum0 : 0 ≤ u₀ - v₀ + t * (u₁ - u₀) := by nlinarith
      have hnum1 : u₀ - v₀ + t * (u₁ - u₀) ≤ v₁ - v₀ := by nlinarith
      refine ⟨⟨(u₀ - v₀ + t * (u₁ - u₀)) / (v₁ - v₀), div_nonneg hnum0 hd.le,
        (div_le_one hd).2 hnum1⟩, rfl, ?_⟩
      change annulusPt (u₀ + t * (u₁ - u₀)) =
        annulusPt (v₀ + (u₀ - v₀ + t * (u₁ - u₀)) / (v₁ - v₀) * (v₁ - v₀))
      rw [div_mul_cancel₀ _ hd.ne']
      congr 1
      ring

/-! ### The collar map -/

/-- The map of the segment `[0, 1]` onto its `i`-th half sends `x` to `(x + i) / 2`. -/
theorem coe_halfSegment (i : Fin 2) (z : Icc (0 : ℝ) 1) :
    ((Skein.Bigon.halfSegment i z : Icc (0 : ℝ) 1) : ℝ) = ((z : ℝ) + ((i : ℕ) : ℝ)) / 2 :=
  rfl

/-- The collar map `(z, t) ↦ (z, t / 2)` of the closed annulus `circle × [0, 1]` onto its
half `circle × [0, 1/2]`. -/
noncomputable def annulusShrink (p : Annulus) : Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _
    (Prod.map id (Skein.Bigon.halfSegment 0)
      ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm p))

/-- The collar map fixes the points of the boundary circle `circle × {0}`. -/
theorem annulusShrink_annulusPt (u : ℝ) : annulusShrink (annulusPt u) = annulusPt u := by
  unfold annulusShrink annulusPt
  rw [Equiv.symm_apply_apply]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  change (((⊥ : Icc (0 : ℝ) 1) : ℝ) + ((0 : ℕ) : ℝ)) / 2 = ((⊥ : Icc (0 : ℝ) 1) : ℝ)
  simp

/-- The collar map is smooth. -/
theorem contMDiff_annulusShrink : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ annulusShrink :=
  (Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
    (Circle × Icc (0 : ℝ) 1) ∞).contMDiff.comp
    ((contMDiff_id.prodMap (Skein.Bigon.contMDiff_halfSegment 0)).comp
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
        (Circle × Icc (0 : ℝ) 1) ∞).symm.contMDiff)

/-- The collar map is injective. -/
theorem injective_annulusShrink : Function.Injective annulusShrink := by
  intro p q h
  have h1 := (Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective h
  have h2 : Function.Injective (Skein.Bigon.halfSegment 0) := by
    intro z z' e
    have e' := congrArg Subtype.val e
    rw [coe_halfSegment, coe_halfSegment] at e'
    exact Subtype.ext (by linarith)
  exact (Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm.injective
    (Function.Injective.prodMap Function.injective_id h2 h1)

/-- The collar map is a topological embedding. -/
theorem isEmbedding_annulusShrink : Topology.IsEmbedding annulusShrink :=
  (contMDiff_annulusShrink.continuous.isClosedEmbedding injective_annulusShrink).isEmbedding

/-- The collar map preserves the orientation of the annulus. -/
theorem preserves_annulusShrink :
    annulusOrientation.Preserves annulusOrientation annulusShrink := by
  have hf : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (Prod.map (id : Circle → Circle) (Skein.Bigon.halfSegment 0)) :=
    contMDiff_id.prodMap (Skein.Bigon.contMDiff_halfSegment 0)
  have hc : ContMDiff (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1)) ∞ fun p : Annulus =>
      Prod.map (id : Circle → Circle) (Skein.Bigon.halfSegment 0)
        ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm p) :=
    hf.comp (Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
      (Circle × Icc (0 : ℝ) 1) ∞).symm.contMDiff
  refine (Manifold.ModelChange.preserves_equiv_comp_iff _ _ (hc.mdifferentiable (by simp))).2 ?_
  refine (Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _
    (hf.mdifferentiable (by simp))).2 fun p => ?_
  exact Manifold.Orientation.PreservesAt.prodMap
    (Manifold.Orientation.preservesAt_id Surface.circleOrientation p.1)
    (Skein.Bigon.preservesAt_halfSegment 0 p.2) mdifferentiableAt_id
    ((Skein.Bigon.contMDiff_halfSegment 0 p.2).mdifferentiableAt (by simp))

/-- The collar map is not surjective: it misses the boundary circle `circle × {1}`. -/
theorem not_surjective_annulusShrink : ¬ Function.Surjective annulusShrink := by
  intro h
  obtain ⟨p, hp⟩ := h (Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ ((1 : Circle), ⊤))
  have h1 := congrArg (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ))
    ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective hp)
  have h2 := ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).symm p).2.2.2
  simp only [Prod.map_snd, coe_halfSegment] at h1
  change _ = (1 : ℝ) at h1
  norm_num at h1
  linarith

/-- The collar map sends a point of the boundary of the annulus, on the circle `circle × {1}`,
to an interior point. -/
theorem exists_mem_boundary_annulusShrink_notMem :
    ∃ p ∈ (𝓡∂ 2).boundary Annulus, annulusShrink p ∉ (𝓡∂ 2).boundary Annulus := by
  have hb : (𝓡∂ 2).boundary Annulus = Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ ''
      (univ ×ˢ {⊥, ⊤}) := by
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    rfl
  refine ⟨Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _ ((1 : Circle), ⊤), ?_, ?_⟩
  · rw [hb]
    exact ⟨((1 : Circle), ⊤), ⟨mem_univ _, Or.inr rfl⟩, rfl⟩
  · rw [hb]
    rintro ⟨q, ⟨-, hq⟩, e⟩
    unfold annulusShrink at e
    rw [Equiv.symm_apply_apply] at e
    have h1 := congrArg (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ))
      ((Manifold.ModelChange.equiv _ (Circle × Icc (0 : ℝ) 1) _).injective e)
    simp only [Prod.map_snd, coe_halfSegment] at h1
    rcases hq with hq | hq
    · rw [hq] at h1
      change ((⊥ : Icc (0 : ℝ) 1) : ℝ) = (((⊤ : Icc (0 : ℝ) 1) : ℝ) + ((0 : ℕ) : ℝ)) / 2 at h1
      norm_num at h1
    · rw [hq] at h1
      change ((⊤ : Icc (0 : ℝ) 1) : ℝ) = (((⊤ : Icc (0 : ℝ) 1) : ℝ) + ((0 : ℕ) : ℝ)) / 2 at h1
      norm_num at h1

end Surface.CutExamples

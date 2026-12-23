/-
Values by derivatives, uniformly in a family of complex structures.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CoordinateFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.DerivativeBound

/-!
# Values by derivatives in a family

On a compact part of a fixed connected open set the differences of the values of functions which
are holomorphic for one of the complex structures near a parameter are bounded by the integrals
of their derivatives, with one factor for all these structures.

## Main results

* `FarTopology.ConformalBlocks.exists_eventually_norm_sub_le`: the uniform bound.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric BordismB
open scoped Topology ContDiff Manifold

namespace FarTopology.ConformalBlocks

variable {P : Type*} [TopologicalSpace P] {S : ClosedOrientedManifold 2}

/-- The functions `g` which are holomorphic on `V` and whose derivatives have integrals at most
`B` times the square root of the area over every compact part of a chart inside `V`. -/
def HasDerivIntegralBound {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (V : Set X)
    (g : X → ℂ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ e : atlas ℂ X, DifferentiableOn ℂ (g ∘ e.1.symm) (e.1.target ∩ e.1.symm ⁻¹' V) ∧
    ∀ T : Set ℂ, IsCompact T → T ⊆ e.1.target ∩ e.1.symm ⁻¹' V →
      ∫ z in T, ‖deriv (g ∘ e.1.symm) z‖ ≤ B * Real.sqrt (volume.real T)

/-- Bounds on a set restrict to smaller sets. -/
theorem HasDerivIntegralBound.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {V W : Set X} {g : X → ℂ} {B : ℝ} (h : HasDerivIntegralBound V g B) (hWV : W ⊆ V) :
    HasDerivIntegralBound W g B :=
  ⟨h.1, fun e => ⟨(h.2 e).1.mono fun _ hz => ⟨hz.1, hWV hz.2⟩,
    fun T hT hTW => (h.2 e).2 T hT fun _ hz => ⟨(hTW hz).1, hWV (hTW hz).2⟩⟩⟩

variable {C : P → ComplexStructure S} {s₀ : P}

/-- Near every point of an open set the oscillation is bounded, uniformly in the parameter. -/
theorem exists_nhds_eventually_norm_sub_le
    (hC : ∀ y : S.carrier, ∃ ζ, IsCoordinateFamilyNear C s₀ ζ ∧ y ∈ (ζ s₀).source)
    {V : Set S.carrier} (hV : IsOpen V) {z : S.carrier} (hz : z ∈ V) :
    ∃ W ∈ 𝓝 z, ∃ D, 0 ≤ D ∧ ∀ᶠ s in 𝓝 s₀, ∀ g B, HasDerivIntegralBound (X := MaximalSurface (C s).Curve) V g B →
      ∀ y ∈ W, ‖g y - g z‖ ≤ D * B := by
  obtain ⟨ζ, hζ, hzs⟩ := hC z
  set c := ζ s₀ z
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((ζ s₀).symm.isOpen_inter_preimage hV).mem_nhds
      (⟨(ζ s₀).map_source hzs, by rwa [mem_preimage, (ζ s₀).left_inv hzs]⟩ :
        c ∈ (ζ s₀).target ∩ (ζ s₀).symm ⁻¹' V))
  have hsubR : closedBall c R ⊆ (ζ s₀).target := fun w hw => (hball hw).1
  have h4 : closedBall c (R / 4) ⊆ (ζ s₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hsubR
  set L := (ζ s₀).symm '' closedBall c (R / 4) with hL
  have hLW : (ζ s₀).source ∩ ζ s₀ ⁻¹' ball c (R / 4) ⊆ L := fun y hy =>
    ⟨_, ball_subset_closedBall hy.2, (ζ s₀).left_inv hy.1⟩
  have hzW : z ∈ (ζ s₀).source ∩ ζ s₀ ⁻¹' ball c (R / 4) := ⟨hzs, mem_ball_self (by linarith)⟩
  have hLs : L ⊆ (ζ s₀).source := by
    rintro _ ⟨w, hw, rfl⟩
    exact (ζ s₀).map_target (h4 hw)
  have h1 := hζ.eventually_symm _ (isCompact_closedBall c R) hsubR V hV
    (image_subset_iff.2 fun w hw => (hball hw).2)
  have h2 := hζ.eventually_apply L ((isCompact_closedBall _ _).image_of_continuousOn
    ((ζ s₀).continuousOn_symm.mono h4)) hLs (ball c (R / 2)) isOpen_ball (by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [(ζ s₀).right_inv (h4 hw)]
      exact closedBall_subset_ball (by linarith) hw)
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_setIntegral (c := c) (half_pos hR) (half_lt_self hR)
  refine ⟨_, ((ζ s₀).isOpen_inter_preimage isOpen_ball).mem_nhds hzW,
    K * Real.sqrt (volume.real (closedBall c R)) * R, by positivity, ?_⟩
  filter_upwards [hζ.mem_maximalAtlas, h1, h2] with s hs hs1 hs2 g B hg y hy
  let e : atlas ℂ (MaximalSurface (C s).Curve) := ⟨ζ s, hs⟩
  set O := e.1.target ∩ e.1.symm ⁻¹' V
  have hO : IsOpen O := e.1.symm.isOpen_inter_preimage hV
  have hin : closedBall c R ⊆ O := fun w hw => ⟨hs1.1 hw, hs1.2 (mem_image_of_mem _ hw)⟩
  obtain ⟨hgd, hgi⟩ := hg.2 e
  set f : ℂ → ℂ := g ∘ e.1.symm
  have hd : ∀ v ∈ closedBall c (R / 2),
      ‖deriv f v‖ ≤ K * (B * Real.sqrt (volume.real (closedBall c R))) := fun v hv =>
    (hK O hO hin (deriv f) (hgd.deriv hO) v hv).trans
      (mul_le_mul_of_nonneg_left (hgi _ (isCompact_closedBall _ _) hin) hK0)
  have hmem : ∀ u ∈ L, ζ s u ∈ closedBall c (R / 2) ∧ u ∈ (ζ s).source := fun u hu =>
    ⟨ball_subset_closedBall (hs2.2 (mem_image_of_mem _ hu)), hs2.1 hu⟩
  obtain ⟨hy2, hys⟩ := hmem y (hLW hy)
  obtain ⟨hz2, hzs'⟩ := hmem z (hLW hzW)
  have hmv := (convex_closedBall c (R / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => hgd.differentiableAt (hO.mem_nhds
      (hin (closedBall_subset_closedBall (half_le_self hR.le) hv))))
    hd hz2 hy2
  replace hmv : ‖g y - g z‖ ≤
      K * (B * Real.sqrt (volume.real (closedBall c R))) * ‖ζ s y - ζ s z‖ := by
    have hy3 : f (ζ s y) = g y := congrArg g ((ζ s).left_inv hys)
    have hz3 : f (ζ s z) = g z := congrArg g ((ζ s).left_inv hzs')
    rwa [← hy3, ← hz3]
  refine hmv.trans ?_
  have hdist : ‖ζ s y - ζ s z‖ ≤ R := by
    rw [mem_closedBall, dist_eq_norm] at hy2 hz2
    calc ‖ζ s y - ζ s z‖ = ‖(ζ s y - c) - (ζ s z - c)‖ := by ring_nf
      _ ≤ R := (norm_sub_le _ _).trans (by linarith)
  have hB := hg.1
  calc K * (B * Real.sqrt (volume.real (closedBall c R))) * ‖ζ s y - ζ s z‖
      ≤ K * (B * Real.sqrt (volume.real (closedBall c R))) * R := by gcongr
    _ = _ := by ring

/-- **Values by derivatives, uniformly**: on a compact part of a fixed preconnected open set the
functions differ from their values at a point of the set by at most a multiple of the bound. -/
theorem exists_eventually_norm_sub_le
    (hC : ∀ y : S.carrier, ∃ ζ, IsCoordinateFamilyNear C s₀ ζ ∧ y ∈ (ζ s₀).source)
    {V : Set S.carrier} (hV : IsOpen V) (hVc : IsPreconnected V) {x₀ : S.carrier} (hx₀ : x₀ ∈ V)
    {K : Set S.carrier} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ D, 0 ≤ D ∧ ∀ᶠ s in 𝓝 s₀, ∀ g B, HasDerivIntegralBound (X := MaximalSurface (C s).Curve) V g B →
      ∀ y ∈ K, ‖g y - g x₀‖ ≤ D * B := by
  let R : S.carrier → S.carrier → Prop := fun y z => ∃ D, 0 ≤ D ∧
    ∀ᶠ s in 𝓝 s₀, ∀ g B, HasDerivIntegralBound (X := MaximalSurface (C s).Curve) V g B → ‖g y - g z‖ ≤ D * B
  have hR : ∀ y ∈ V, R y x₀ := fun y hy => by
    refine hVc.induction₂ R (fun z hz => ?_) (fun a b c _ _ _ ⟨D, hD0, hD⟩ ⟨D', hD0', hD'⟩ =>
      ⟨D + D', add_nonneg hD0 hD0', ?_⟩) (fun a b _ _ ⟨D, hD0, hD⟩ => ⟨D, hD0, ?_⟩) hy hx₀
    · obtain ⟨W, hW, D, hD0, hD⟩ := exists_nhds_eventually_norm_sub_le hC hV hz
      filter_upwards [nhdsWithin_le_nhds hW] with w hw
      refine ⟨D, hD0, hD.mono fun s hs g B hg => ?_⟩
      rw [norm_sub_rev]
      exact hs g B hg w hw
    · filter_upwards [hD, hD'] with s h h' g B hg
      calc ‖g a - g c‖ ≤ ‖g a - g b‖ + ‖g b - g c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (D + D') * B := by linarith [h g B hg, h' g B hg]
    · filter_upwards [hD] with s h g B hg
      rw [norm_sub_rev]
      exact h g B hg
  refine hK.induction_on (p := fun W => ∃ D, 0 ≤ D ∧ ∀ᶠ s in 𝓝 s₀, ∀ g B,
      HasDerivIntegralBound (X := MaximalSurface (C s).Curve) V g B → ∀ y ∈ W, ‖g y - g x₀‖ ≤ D * B)
    ⟨0, le_rfl, Eventually.of_forall fun _ _ _ _ y hy => hy.elim⟩
    (fun A A' hAA ⟨D, hD0, hD⟩ => ⟨D, hD0, hD.mono fun s h g B hg y hy => h g B hg y (hAA hy)⟩)
    (fun A A' ⟨D, hD0, hD⟩ ⟨D', hD0', hD'⟩ => ⟨D + D', add_nonneg hD0 hD0', ?_⟩) fun z hz => ?_
  · filter_upwards [hD, hD'] with s h h' g B hg y hy
    have h1 := mul_nonneg hD0 hg.1
    have h2 := mul_nonneg hD0' hg.1
    rcases hy with hy | hy
    · linarith [h g B hg y hy]
    · linarith [h' g B hg y hy]
  · obtain ⟨W, hW, D, hD0, hD⟩ := exists_nhds_eventually_norm_sub_le hC hV (hKV hz)
    obtain ⟨D', hD0', hD'⟩ := hR z (hKV hz)
    refine ⟨W, mem_nhdsWithin_of_mem_nhds hW, D + D', add_nonneg hD0 hD0', ?_⟩
    filter_upwards [hD, hD'] with s h h' g B hg y hy
    calc ‖g y - g x₀‖ ≤ ‖g y - g z‖ + ‖g z - g x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (D + D') * B := by linarith [h g B hg y hy, h' g B hg]

end FarTopology.ConformalBlocks

end

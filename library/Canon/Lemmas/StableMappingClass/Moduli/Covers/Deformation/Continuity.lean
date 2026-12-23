/-
Model curves depend continuously on the parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.ModelNearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation

/-!
# Continuity of the model curves

For parameters near `w₀` the model curve deforms onto that of `w₀` within any compact set of
smooth points and any positive dilatation, so its class depends continuously on the parameters.

## Main results

* `CoverDiscs.IsModelCurve.eventually_isDeformationWithin`.
* `CoverDiscs.IsModelCurve.continuousAt_mk`.
* `CoverDiscs.isModelCurve_curve`, `CoverDiscs.continuousAt_mk_curve`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

namespace IsModelCurve

variable {w₀ : Param F.crit C.nodes n} {hw₀ : ‖w₀‖ < 1 / 8} {D₀ : StableNodalCurve g n}
  {e₀ : F.Carrier w₀ hw₀ ≃ₜ D₀.carrier} {ι₀ : Fin D₀.nodes ≃ F.keptNode w₀}
  (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀)

include hD₀

/-- A compact set of smooth points misses small discs at the branches. -/
theorem exists_disjoint_discs {K : Set D₀.carrier} (hK : IsCompact K)
    (hd : Disjoint K D₀.branchSet) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ∀ p, Disjoint K ((hD₀.branchCoord p).symm '' closedBall 0 r) := by
  have h : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ p, (hD₀.branchCoord p).symm u ∉ K := by
    refine eventually_all.2 fun p => ?_
    obtain ⟨ht, hs, h0⟩ := hD₀.branchCoord_spec p
    refine ((hD₀.branchCoord p).continuousAt_symm (ht (mem_closedBall_self (by norm_num)))
      ).preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds ?_)
    rw [← h0, (hD₀.branchCoord p).left_inv hs]
    exact fun h' => disjoint_left.1 hd h' (toNodalCurve_branchSet D₀ ▸ mem_range_self _)
  obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1 h
  refine ⟨min (δ / 2) (1 / 2), by positivity, min_le_right _ _, fun p => ?_⟩
  rw [disjoint_right]
  rintro _ ⟨u, hu, rfl⟩
  refine hball u (mem_ball_zero_iff.2 ?_) p
  linarith [mem_closedBall_zero_iff.1 hu, min_le_left (δ / 2) (1 / 2 : ℝ)]

/-- **Deformation of a model curve.**  For parameters near `w₀` every model curve deforms onto
that of `w₀` within a given compact set of smooth points and positive dilatation. -/
theorem eventually_isDeformationWithin {K : Set D₀.carrier} (hK : IsCompact K)
    (hd : Disjoint K D₀.branchSet) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∀ (hw : ‖w‖ < 1 / 8) (D : StableNodalCurve g n)
      (e : F.Carrier w hw ≃ₜ D.carrier) (ι : Fin D.nodes ≃ F.keptNode w),
      F.IsModelCurve w hw D e ι → D₀.IsDeformationWithin K ε D := by
  have := D₀.compactSpace
  obtain ⟨r, hr, hr', hKr⟩ := hD₀.exists_disjoint_discs hK hd
  filter_upwards [eventually_isModelMove hw₀ hr hr' hε] with w ⟨G, Φ, hM⟩ hw D e ι hD
  have := F.riemannSurface_carrier w₀ hw₀
  have := F.riemannSurface_carrier w hw
  set z : Fin D₀.nodes × Bool → OpenPartialHomeomorph D₀.carrier ℂ := hD₀.branchCoord
  set h : D₀.carrier → D.carrier := fun x => e (F.modelMap w₀ hw₀ w hw G Φ (e₀.symm x))
  obtain ⟨hsmooth, hinj, hbranch, hmark, hneck, hneckd, hcover⟩ := hM.necks hD₀ hD
  have hball : ∀ p, closedBall 0 r ⊆ (z p).target := fun p =>
    (closedBall_subset_closedBall (hr'.trans (by norm_num))).trans (hD₀.branchCoord_spec p).1
  refine isDeformationWithin_of_necks (z := z) (h := h) hr
    (fun p => (hD₀.branchCoord_spec p).2) hball
    (hD₀.pairwise_disjoint_branchCoord (hr'.trans (by norm_num)))
    (fun x hx => (hsmooth x hx).1.continuousAt.continuousWithinAt) hinj hbranch hmark hneck hneckd
    hcover (U := (⋃ p, (z p).symm '' closedBall 0 r)ᶜ)
    (isClosed_iUnion_of_finite fun p => ((isCompact_closedBall _ _).image_of_continuousOn
      ((z p).continuousOn_symm.mono (hball p))).isClosed).isOpen_compl
    (fun x hx hx' => ?_)
    (fun x hx p hp => hx (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall hp⟩))
    (fun x hx => (hsmooth x fun p hp => hx (mem_iUnion.2 ⟨p, image_mono ball_subset_closedBall
      hp⟩)).1.contMDiffWithinAt)
    (fun x hx => (hsmooth x fun p hp => disjoint_left.1 (hKr p) hx
      (image_mono ball_subset_closedBall hp)).2 x rfl)
  obtain ⟨p, hp⟩ := mem_iUnion.1 hx'
  exact disjoint_left.1 (hKr p) hx hp

/-- **Continuity.**  The class of a model curve is continuous in the parameters. -/
theorem continuousAt_mk {D : Param F.crit C.nodes n → StableNodalCurve g n}
    (hD : ∀ᶠ w in 𝓝 w₀, ∃ (hw : ‖w‖ < 1 / 8) (e : F.Carrier w hw ≃ₜ (D w).carrier)
      (ι : Fin (D w).nodes ≃ F.keptNode w), F.IsModelCurve w hw (D w) e ι)
    (h₀ : D w₀ = D₀) : ContinuousAt (fun w => StableNodalCurve.Moduli.mk (D w)) w₀ := by
  rw [ContinuousAt, h₀, tendsto_mk_iff]
  intro K ε hK hd hε
  filter_upwards [hD₀.eventually_isDeformationWithin hK hd hε, hD] with w hw ⟨hw', e, ι, h⟩
  exact hw hw' _ e ι h

end IsModelCurve

open scoped Classical in
/-- The model curve is a model curve. -/
theorem isModelCurve_curve (hN : ∃ f P r, F.Normalises f P r)
    {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) :
    F.IsModelCurve w hw (F.curve w hN hw) (Homeomorph.refl _) (F.keptEquiv w) :=
  { holomorphic :=
      haveI := F.riemannSurface_carrier w hw
      mdifferentiable_id
    node_eq := fun _ => rfl
    mark_eq := fun _ => rfl }

/-- **Continuity of the model curves.** -/
theorem continuousAt_mk_curve (hN : ∃ f P r, F.Normalises f P r)
    (w₀ : {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8}) :
    ContinuousAt (fun w : {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8} =>
      StableNodalCurve.Moduli.mk (F.curve w.1 hN w.2)) w₀ := by
  rw [ContinuousAt, tendsto_mk_iff]
  intro K ε hK hd hε
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    ((isModelCurve_curve hN w₀.2).eventually_isDeformationWithin hK hd hε)] with w hw
  exact hw w.2 _ _ _ (isModelCurve_curve hN w.2)

end StableMappingClass.Moduli.CoverDiscs

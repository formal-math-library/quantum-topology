/-
Another model for the charts of a manifold.
-/
import Canon.Lemmas.HandleCalculus.Gompf.LeftInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenCoverAtlas

/-!
# Manifolds charted over another model

If every point of a manifold is the value of a local diffeomorphism from another model space, the
same space is a manifold over the other model, with the same smooth maps.  At the interior points
there is such a local diffeomorphism from every model of the same dimension.

## Main results

* `Manifold.exists_isLocalDiffeomorphAt_of_isInteriorPoint`
* `Manifold.exists_chartedSpace_of_isLocalDiffeomorphAt`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]

/-- Near an interior point a manifold has a parametrisation by every model space of the same
dimension. -/
theorem exists_isLocalDiffeomorphAt_of_isInteriorPoint [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hd : finrank ℝ F = finrank ℝ E) {w : W} (hw : I.IsInteriorPoint w) :
    ∃ (φ : G → W) (p : G), IsLocalDiffeomorphAt J I ∞ φ p ∧ φ p = w := by
  obtain ⟨y, hy⟩ := J.nonempty_interior
  obtain ⟨p, rfl⟩ := interior_subset hy
  have hp : IsLocalDiffeomorphAt J 𝓘(ℝ, F) ∞ J p := by
    have := HandleCalculus.Gompf.isLocalDiffeomorphAt_extChartAt (I := J) (x := p) (by
      simpa [ModelWithCorners.IsInteriorPoint, chartAt_self_eq] using hy)
    simpa [chartAt_self_eq] using this
  have hc := HandleCalculus.Gompf.isLocalDiffeomorphAt_extChartAt hw
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hd
  let T : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toEquiv := Equiv.addRight (extChartAt I w w - L (J p))
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have hT : T (L (J p)) = extChartAt I w w := add_sub_cancel _ _
  refine ⟨hc.localInverse ∘ T ∘ L ∘ J, p, ?_, ?_⟩
  · refine ((hp.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph _)).comp _ _
      (T.isLocalDiffeomorph _)).comp _ _ ?_
    exact (congrArg (IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hc.localInverse) hT).mpr
      hc.localInverse_isLocalDiffeomorphAt
  · exact (congrArg hc.localInverse hT).trans (hc.localInverse_left_inv hc.localInverse_mem_target)

omit [IsManifold I ∞ W] in
/-- **Another model for the charts.**  A manifold each of whose points is the value of a local
diffeomorphism from the model space of `J` is a manifold over `J`, with the same smooth maps. -/
theorem exists_chartedSpace_of_isLocalDiffeomorphAt
    (h : ∀ w : W, ∃ (φ : G → W) (p : G), IsLocalDiffeomorphAt J I ∞ φ p ∧ φ p = w) :
    ∃ (_ : ChartedSpace G W) (_ : IsManifold J ∞ W), IsLocalDiffeomorph J I ∞ (id : W → W) := by
  cases isEmpty_or_nonempty W
  · exact ⟨ChartedSpace.empty G W, inferInstance, fun w => isEmptyElim w⟩
  have : Nonempty G := (h (Classical.arbitrary W)).elim fun _ ⟨p, _⟩ => ⟨p⟩
  choose φ p hφ hp using h
  choose Φ hpΦ hΦ using hφ
  have hd : ∀ w {x}, x ∈ (Φ w).source → IsLocalDiffeomorphAt J I ∞ (Φ w) x :=
    fun w _ hx => ⟨Φ w, hx, fun _ _ => rfl⟩
  have hA : IsOpenCoverAtlas J ∞ (fun w => (Φ w).source) fun w => Φ w :=
    { isOpen := fun w => (Φ w).open_source
      injOn := fun w => (Φ w).injOn
      continuousOn := fun w => (Φ w).contMDiffOn_toFun.continuousOn
      isOpenMap := fun w V hV => by
        rw [domRestrict_eq, image_comp]
        exact (Φ w).toOpenPartialHomeomorph.isOpen_image_of_subset_source
          ((Φ w).open_source.isOpenMap_subtype_val V hV) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
      cover := fun w => ⟨w, p w, hpΦ w, (hΦ w (hpΦ w)).symm.trans (hp w)⟩
      compatible := fun i j a ha b hb hab => by
        have hj : Φ i a ∈ (Φ j).target := by
          rw [hab]
          exact (Φ j).map_source hb
        refine ⟨(Φ j).symm ∘ Φ i, ?_, ?_, ?_⟩
        · exact ((Φ j).contMDiffOn_invFun.contMDiffAt ((Φ j).open_target.mem_nhds hj)).comp a
            (hd i ha).contMDiffAt
        · exact (congrArg (Φ j).symm hab).trans ((Φ j).left_inv hb)
        · filter_upwards [(hd i ha).contMDiffAt.continuousAt
            ((Φ j).open_target.mem_nhds hj)] with z hz
          exact ⟨(Φ j).map_target hz, (Φ j).right_inv hz⟩ }
  let _ : ChartedSpace G W := hA.chartedSpace
  have : IsManifold J ∞ W := hA.isManifold
  refine ⟨inferInstance, inferInstance, fun w => ?_⟩
  have h := isLocalDiffeomorphAt_of_comp_right (ψ := id) (hA.isLocalDiffeomorphAt w (hpΦ w))
    (hd w (hpΦ w))
  rwa [← hΦ w (hpΦ w), hp w] at h

end Manifold

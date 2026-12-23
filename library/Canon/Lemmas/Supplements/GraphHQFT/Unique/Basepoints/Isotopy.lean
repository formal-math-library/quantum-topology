/-
Points of a manifold with boundary are moved by supported isotopies.
-/
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileIsotopy

/-!
# Moving a point by a supported isotopy

## Main results

* `Supplements.GraphHQFT.exists_isotopy_apply_eq`: two points of a connected open set of interior
  points are joined by an isotopy that is supported in this set.
-/

open Set Filter Metric Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {W : Set M}

/-- A point of an open set of interior points is carried to all points near it by isotopies that are
supported in this set. -/
theorem eventually_exists_isotopy_apply_eq (hW : IsOpen W) (hWi : W ⊆ I.interior M) {a : M}
    (ha : a ∈ W) :
    ∀ᶠ b in 𝓝 a, ∃ ψ : SupportedIsotopy I M, ψ.support ⊆ W ∧ ψ.toFun 1 a = b := by
  have hI : range I ∈ 𝓝 (extChartAt I a a) := range_mem_nhds_isInteriorPoint (hWi ha)
  have hn : (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' W ∈ 𝓝 (extChartAt I a a) := by
    refine inter_mem ?_ (extChartAt_preimage_mem_nhds (hW.mem_nhds ha))
    have h := extChartAt_target_mem_nhdsWithin (I := I) a
    rwa [nhdsWithin_eq_nhds.2 hI] at h
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hn hI)
  have hbij : ∀ y ∈ ball (extChartAt I a a) r,
      Function.Bijective (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm y) := fun y hy => by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (hb hy).1.1
    have hy' : range I ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => (hb hz).2
    rw [mfderivWithin_of_mem_nhds hy'] at h
    exact h.bijective
  have hm := (continuousAt_extChartAt (I := I) a).eventually
    (Manifold.eventually_exists_isSupportedFamily_apply_eq isOpen_ball (mem_ball_self hr))
  filter_upwards [hm, extChartAt_source_mem_nhds (I := I) a] with b ⟨Θ, hΘ, hab⟩ hbs
  obtain ⟨χ, hχ, rfl⟩ := FurtherTheorems.GraphHQFT.Thickening.exists_isotopy_of_family hΘ
  obtain ⟨ψ, hψ, h, -⟩ := χ.exists_push (I := I) (j := (extChartAt I a).symm) isOpen_ball
    (fun y _ => BoundarylessManifold.isInteriorPoint)
    ((contMDiffOn_extChartAt_symm a).mono fun y hy => (hb hy).1.1)
    ((extChartAt I a).symm.injOn.mono fun y hy => (hb hy).1.1) hbij hχ
  refine ⟨ψ, ?_, ?_⟩
  · rw [hψ]
    exact image_subset_iff.2 fun y hy => (hb (hχ hy)).1.2
  · have h := h 1 _ (mem_ball_self hr)
    rwa [extChartAt_to_inv, hab, (extChartAt I a).left_inv hbs] at h

/-- **Two points of a connected open set of interior points are joined by an isotopy** that is
supported in this set. -/
theorem exists_isotopy_apply_eq (hW : IsOpen W) (hWi : W ⊆ I.interior M) (hc : IsPreconnected W)
    {a b : M} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ ψ : SupportedIsotopy I M, ψ.support ⊆ W ∧ ψ.toFun 1 a = b := by
  refine hc.induction₂' (fun a b => ∃ ψ : SupportedIsotopy I M, ψ.support ⊆ W ∧ ψ.toFun 1 a = b)
    (fun a ha => ?_) (fun a b c _ _ _ ⟨ψ, hψ, hab⟩ ⟨χ, hχ, hbc⟩ =>
      ⟨ψ.trans χ, union_subset hψ hχ, by simp [hab, hbc]⟩) ha hb
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_exists_isotopy_apply_eq hW hWi ha)] with b ⟨ψ, hψ, hb⟩
  exact ⟨⟨ψ, hψ, hb⟩, ψ.symm, hψ, by rw [← hb, SupportedIsotopy.symm_toFun, ψ.left_inv]⟩

end Supplements.GraphHQFT

end

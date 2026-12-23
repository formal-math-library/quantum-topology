import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel

/-!
# Smooth parametrisations of open discs by the plane

## Main results

* `Manifold3.isLocalDiffeomorph_discMap`: the standard parametrisation of a disc is smooth.
* `Manifold.exists_isLocalDiffeomorph_complex`: an interior point of a smooth surface has small
  charts parametrised by the whole plane.
* `Manifold.exists_diffeomorph_range`: such a parametrisation as a diffeomorphism.
-/

open Set Function Filter Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold3

/-- The parametrisation of a disc is smooth with smooth inverse. -/
theorem isLocalDiffeomorph_discMap (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (discMap c r) := by
  rw [discMap_eq_univBall c hr]
  exact fun z => isLocalDiffeomorphAt_of_symm_contMDiffOn _
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
    (by simpa [OpenPartialHomeomorph.univBall_target c hr] using
      OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn) (by simp)

end Manifold3

namespace Manifold

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- An interior point of a smooth surface has arbitrarily small smooth charts parametrised by the
plane. -/
theorem exists_isLocalDiffeomorph_complex (L : ℂ ≃L[ℝ] E) {b : B} (hb : I.IsInteriorPoint b)
    {U : Set B} (hU : U ∈ 𝓝 b) :
    ∃ c : ℂ → B, IsOpenEmbedding c ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ c ∧ c 0 = b ∧
      range c ⊆ U := by
  have hL : L (L.symm (extChartAt I b b)) = extChartAt I b b := L.apply_symm_apply _
  have h1 : L ⁻¹' (interior (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' U) ∈
      𝓝 (L.symm (extChartAt I b b)) := by
    refine L.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hL]
    refine inter_mem (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 hb))
      ((continuousAt_extChartAt_symm b).preimage_mem_nhds ?_)
    rwa [extChartAt_to_inv]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hm := fun z => hball (Manifold3.discMap_mem_ball (L.symm (extChartAt I b b)) hr z)
  have hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ ((extChartAt I b).symm ∘ L ∘
      Manifold3.discMap (L.symm (extChartAt I b b)) r) := fun z =>
    ((Manifold3.isLocalDiffeomorph_discMap _ hr z).comp 𝓘(ℝ, E) E
      (L.toDiffeomorph.isLocalDiffeomorph _)).comp I B
        (isLocalDiffeomorphAt_extChartAt_symm b (hm z).1)
  refine ⟨_, .of_continuous_injective_isOpenMap hd.contMDiff.continuous (fun z w h => ?_)
    hd.isOpenMap, hd, ?_, range_subset_iff.2 fun z => (hm z).2⟩
  · exact (Manifold3.isOpenEmbedding_discMap _ hr).injective (L.injective
      ((extChartAt I b).symm.injOn (interior_subset (hm z).1) (interior_subset (hm w).1) h))
  · rw [comp_apply, comp_apply, Manifold3.discMap_zero, hL, extChartAt_to_inv]

omit [IsManifold I ∞ B] in
/-- A smooth parametrisation of an open subset as a diffeomorphism. -/
theorem exists_diffeomorph_range {c : ℂ → B} (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ c) :
    ∃ e : Diffeomorph 𝓘(ℝ, ℂ) I ℂ (⟨range c, hc.isOpen_range⟩ : Opens B) ∞,
      ∀ z, (e z : B) = c z :=
  ⟨IsLocalDiffeomorph.diffeomorphOfBijective
    (f := fun z => (⟨c z, mem_range_self z⟩ : (⟨range c, hc.isOpen_range⟩ : Opens B)))
    (fun z => .of_comp_left (hc.continuous.subtype_mk _).continuousAt
      (isLocalDiffeomorph_subtype_val _ _) (hd z))
    ⟨fun _ _ h => hc.injective (congrArg Subtype.val h), fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩,
    fun _ => rfl⟩

end Manifold

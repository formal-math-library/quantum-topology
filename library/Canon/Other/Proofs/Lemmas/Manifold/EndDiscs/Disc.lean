import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.BandPlane

/-!
# The punctured disc at an end

The core of a band round an end bounds a punctured closed disc which is closed in the surface, so it
is a peripheral loop.

## Main definitions

* `IsEndBand.loop`: the core as a simple closed curve;
* `IsEndBand.disc`: the parameter of the punctured disc.

## Main results

* `IsEndBand.isPeripheral_loop`: the core is peripheral.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] {q : {z : ℂ // z ≠ 0} → F}

/-- A compact set in the coordinate of an end gives a closed set. -/
theorem IsEndCoordinate.isClosed_image_of_isCompact (hq : IsEndCoordinate q) {K : Set ℂ}
    (hK : IsCompact K) : IsClosed (q '' (Subtype.val ⁻¹' K)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have heq : q '' (Subtype.val ⁻¹' K) =
      q '' {z | ‖(z : ℂ)‖ ≤ R} \ q '' (Subtype.val ⁻¹' Kᶜ) := by
    rw [← image_sdiff hq.isOpenEmbedding.injective]
    refine congrArg _ ?_
    ext z
    exact ⟨fun h => ⟨mem_closedBall_zero_iff.1 (hR h), fun h' => h' h⟩, fun h => not_not.1 h.2⟩
  rw [heq]
  exact (hq.isClosed_image R).sdiff
    (hq.isOpenEmbedding.isOpenMap _ (hK.isClosed.isOpen_compl.preimage continuous_subtype_val))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {e : ℝ × ℝ → F} {G : ℂ → ℂ}

namespace IsEndBand

lemma apply_ne_zero (hb : IsEndBand q e G) {z : ℂ} (hz : z ∈ closedBall 0 1) (h0 : z ≠ 0) :
    G z ≠ 0 := fun h =>
  h0 (hb.injOn hz (mem_closedBall_self zero_le_one) (h.trans hb.apply_zero.symm))

/-- The punctured closed disc at an end. -/
def disc (hb : IsEndBand q e G) (z : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}) : F :=
  q ⟨G z, hb.apply_ne_zero (mem_closedBall_zero_iff.2 z.2.2) z.2.1⟩

lemma disc_mem (hb : IsEndBand q e G) {s : Set ℂ} (hs : s ⊆ closedBall 0 1) :
    hb.disc '' (Subtype.val ⁻¹' s) = endSet q G s := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨z, hz, hzu⟩, rfl⟩
    have hz0 : z ≠ 0 := fun h => u.2 (hzu ▸ h ▸ hb.apply_zero)
    exact ⟨⟨z, hz0, mem_closedBall_zero_iff.1 (hs hz)⟩, hz, congrArg q (Subtype.ext hzu)⟩

lemma range_disc (hb : IsEndBand q e G) : range hb.disc = endSet q G (closedBall 0 1) := by
  rw [← hb.disc_mem Subset.rfl, ← image_univ]
  have h : (Subtype.val : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} → ℂ) ⁻¹' closedBall 0 1 = univ :=
    eq_univ_of_forall fun z => mem_closedBall_zero_iff.2 z.2.2
  rw [h]

lemma isClosedEmbedding_disc (hq : IsEndCoordinate q) (hb : IsEndBand q e G) :
    IsClosedEmbedding hb.disc := by
  refine .of_continuous_injective_isClosedMap ?_ ?_ fun A hA => ?_
  · exact hq.isOpenEmbedding.continuous.comp ((hb.continuousOn.comp_continuous
      continuous_subtype_val fun z => mem_closedBall_zero_iff.2 z.2.2).subtype_mk _)
  · exact fun a b h => Subtype.ext (hb.injOn (mem_closedBall_zero_iff.2 a.2.2)
      (mem_closedBall_zero_iff.2 b.2.2) (congrArg Subtype.val (hq.isOpenEmbedding.injective h)))
  obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hA
  have hsub : C ∩ closedBall 0 1 ⊆ closedBall (0 : ℂ) 1 := inter_subset_right
  have heq : hb.disc '' (Subtype.val ⁻¹' C) = hb.disc '' (Subtype.val ⁻¹' (C ∩ closedBall 0 1)) :=
    congrArg _ (by
      ext z
      exact ⟨fun h => ⟨h, mem_closedBall_zero_iff.2 z.2.2⟩, fun h => h.1⟩)
  rw [heq, hb.disc_mem hsub]
  exact hq.isClosed_image_of_isCompact 
    (((isCompact_closedBall 0 1).inter_left hC).image_of_continuousOn
    (hb.continuousOn.mono hsub))

lemma isClosed_endSet (hq : IsEndCoordinate q) (hb : IsEndBand q e G) :
    IsClosed (endSet q G (closedBall 0 1)) :=
  hb.range_disc ▸ (hb.isClosedEmbedding_disc hq).isClosed_range

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
lemma endSet_closedBall : endSet q G (closedBall 0 1) =
    endSet q G (ball 0 1) ∪ endSet q G (sphere 0 1) := by
  unfold endSet
  rw [← image_union, ← preimage_union, ← image_union, ball_union_sphere]

lemma upper_subset (hb : IsEndBand q e G) :
    e '' {x | 0 ≤ x.2} ⊆ endSet q G (closedBall 0 1) := by
  rintro _ ⟨x, (hx : 0 ≤ x.2), rfl⟩
  rw [endSet_closedBall]
  rcases hx.lt_or_eq with h | h
  exacts [Or.inl (hb.image_upper ⟨x, h, rfl⟩), Or.inr (hb.image_core ▸ ⟨x, h.symm, rfl⟩)]

/-- The core of the band, as a simple closed curve. -/
def loop (hb : IsEndBand q e G) : SimpleClosedCurve (𝓡 2) F where
  toFun t := e (t, 0)
  contMDiff_toFun := hb.isAnnularBand.contMDiff.comp
    (contDiff_id.prodMk contDiff_const).contMDiff
  periodic t := hb.isAnnularBand.periodic t 0
  injective_mod s t h := (hb.isAnnularBand.injective_mod _ _ h).2
  immersion t h0 := by
    have hg : HasFDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) t := (hasFDerivAt_id t).prodMk (hasFDerivAt_const 0 t)
    rw [show (fun u : ℝ => e (u, 0)) = e ∘ fun u : ℝ => ((u, 0) : ℝ × ℝ) from rfl,
      mfderiv_comp t (hb.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
        hg.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv] at h0
    have h1 := (hb.isAnnularBand.bijective_mfderiv (t, 0)).1
      (h0.trans (ContinuousLinearMap.map_zero _).symm)
    rw [hg.fderiv] at h1
    exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.fst h1)

lemma range_loop (hb : IsEndBand q e G) : hb.loop.range = e '' {x | x.2 = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t, 0), rfl, rfl⟩
  · rintro ⟨⟨t, s⟩, (rfl : s = 0), rfl⟩
    exact mem_range_self t

/-- The core bounds a punctured disc closed in the surface, so it is peripheral. -/
theorem isPeripheral_loop (hq : IsEndCoordinate q) (hb : IsEndBand q e G) :
    hb.loop.IsPeripheral := by
  refine ⟨hb.disc, hb.isClosedEmbedding_disc hq, ?_⟩
  rw [hb.range_loop, hb.image_core, ← hb.disc_mem sphere_subset_closedBall]
  exact congrArg _ (Set.ext fun z => mem_sphere_zero_iff_norm.symm)

end IsEndBand

end Canon

import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Complex.Isometry

/-!
# Discs that reach no core meet the edge in their boundary

By invariance of domain the points of the edge on a disc of a frame that reaches no core are those
of its boundary circle: at an inner point the height would be locally smallest on the disc, where
it is transversal to it.

## Main results

* `Canon.Sutured.Frame.exists_param_freeDisc`
* `Canon.Sutured.Frame.isConnected_inter_edge`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} (F : Frame O P) {D : Set N}

/-- A disc that reaches no core is parametrised by the closed unit disc, the edge by the circle. -/
theorem exists_param_freeDisc (hD : D ∈ F.freeDiscs) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      f '' closedBall 0 1 = D ∧ D ∩ P.edge = f '' sphere 0 1 := by
  classical
  have hd : Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) := by
    obtain ⟨x, hx, rfl⟩ := hD.1
    exact F.isDisc x hx
  obtain ⟨h⟩ := hd
  let x₀ : N := h.symm ⟨0, mem_closedBall_self zero_le_one⟩
  let f : ℂ → N := fun w => if hw : w ∈ closedBall 0 1 then h.symm ⟨w, hw⟩ else x₀
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.symm.continuous).congr fun w => by
      simp only [comp_apply, Set.domRestrict_apply, f, dif_pos w.2, Subtype.coe_eta]
  have hfi : InjOn f (closedBall 0 1) := fun a ha b hb hab => by
    simp only [f, dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val (h.symm.injective (Subtype.ext hab))
  have hfD : f '' closedBall 0 1 = D := by
    refine Subset.antisymm ?_ fun y hy => ⟨h ⟨y, hy⟩, (h ⟨y, hy⟩).2, by
      simp only [f, dif_pos (h ⟨y, hy⟩).2, Subtype.coe_eta, h.symm_apply_apply]⟩
    rintro _ ⟨w, hw, rfl⟩
    simp only [f, dif_pos hw]
    exact (h.symm ⟨w, hw⟩).2
  refine ⟨f, hfc, hfi, hfD, ?_⟩
  have hneg : ∀ p ∈ D, ∀ i, F.core i p < 0 := fun p hp i =>
    lt_of_le_of_ne ((F.subset_discSet hD.1 hp).1.2 i) fun h0 => hD.2 ⟨hD.1, i, p, hp, h0⟩
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  -- a chart of the disc about each of its points
  have key : ∀ p ∈ D, ∃ (G : Set N) (e : OpenPartialHomeomorph N (ℝ × EuclideanSpace ℝ (Fin 2))),
      IsOpen G ∧ p ∈ G ∧ G ⊆ e.source ∧ (∀ y ∈ G, y ∈ D ↔ 0 ≤ P.height y ∧ (F.disc y).im = 0) ∧
      ∀ y ∈ G, (e y).1 = (F.disc y).im := by
    intro p hp
    have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) p) := fun t => by
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) p
      obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
        by_contra! h
        exact F.regular p (F.subset_discSet hD.1 hp) (ContinuousLinearMap.ext h)
      let t' : ℝ := t
      exact ⟨(t' / A v) • v, show A _ = t' by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    obtain ⟨e, hpe, he⟩ := exists_submersionChart ht hsurj (k := 2) (by simp)
    obtain ⟨G, hGsub, hG, hpG⟩ := mem_nhds_iff.1
      (inter_mem (e.open_source.mem_nhds hpe)
        (F.eventually_mem_iff_of_core_neg hD.1 hp (hneg p hp)))
    exact ⟨G, e, hG, hpG, fun y hy => (hGsub hy).1, fun y hy => (hGsub hy).2,
      fun y hy => he y (hGsub hy).1⟩
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hp, hp0⟩
    obtain ⟨w, hw, rfl⟩ := hfD.symm ▸ hp
    refine ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw) ?_), rfl⟩
    by_contra! hlt
    obtain ⟨G, e, hG, hpG, hGe, hGD, heG⟩ := key (f w) hp
    -- the inner point would lie in an open part of the level of `Im disc` in the piece
    set U := ball (0 : ℂ) 1 ∩ f ⁻¹' G
    have hU : IsOpen U := (hfc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hG
    have hwU : w ∈ U := ⟨mem_ball_zero_iff.2 hlt, hpG⟩
    have he0 : ∀ v ∈ U, (e (f v)).1 = 0 := fun v hv => by
      rw [heG _ hv.2]
      exact ((hGD _ hv.2).1 (hfD ▸ mem_image_of_mem f (ball_subset_closedBall hv.1))).2
    have hopen : IsOpen ((fun v => L (e (f v)).2) '' U) := by
      refine isOpen_image_of_continuousOn_injOn hU ?_ ?_
      · exact L.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
          (e.continuousOn.comp (hfc.mono (inter_subset_left.trans ball_subset_closedBall))
            fun v hv => hGe hv.2))
      · intro a ha b hb hab
        refine hfi (ball_subset_closedBall ha.1) (ball_subset_closedBall hb.1)
          (e.injOn (hGe ha.2) (hGe hb.2) (Prod.ext ?_ (L.injective hab)))
        rw [he0 a ha, he0 b hb]
    have hnh : G ∩ {y | L (e y).2 ∈ (fun v => L (e (f v)).2) '' U} ∈ 𝓝 (f w) := by
      refine inter_mem (hG.mem_nhds hpG) ?_
      exact ((L.continuous.comp continuous_snd).continuousAt.comp
        (e.continuousAt (hGe hpG))).preimage_mem_nhds
        (hopen.mem_nhds (mem_image_of_mem (fun v => L (e (f v)).2) hwU))
    obtain ⟨W, -, hwW, hWG, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space ht)
      (F.transverse_edge _ (F.subset_discSet hD.1 hp) hp0) hnh
    obtain ⟨y, hy, hy0, hyd⟩ := closure_nonempty_iff.1 ⟨f w,
      (hbox _ ((convex_Iio (0 : ℝ)).prod (convex_singleton (0 : ℝ)))).2 (f w) hwW (by
        rw [closure_prod_eq, closure_Iio, closure_singleton]
        exact ⟨(show P.height (f w) = 0 from hp0).le,
          by simp [show F.disc (f w) = 1 from (F.subset_discSet hD.1 hp).2]⟩)⟩
    obtain ⟨hyG, v, hv, hvy⟩ := hWG hy
    have hfy : f v = y := e.injOn (hGe hv.2) (hGe hyG)
      (Prod.ext (by rw [he0 v hv, heG y hyG]; exact hyd.symm) (L.injective hvy))
    exact ((hGD y hyG).1 (hfy ▸ hfD ▸ mem_image_of_mem f (ball_subset_closedBall hv.1))).1.not_gt
      hy0
  · rintro _ ⟨w, hw, rfl⟩
    have hp : f w ∈ D := hfD ▸ mem_image_of_mem f (sphere_subset_closedBall hw)
    refine ⟨hp, le_antisymm (not_lt.1 fun hpos => ?_) (F.subset_discSet hD.1 hp).1.1⟩
    obtain ⟨G, e, hG, hpG, hGe, hGD, heG⟩ := key (f w) hp
    -- the boundary point would be an inner one
    set T := G ∩ {y | 0 < P.height y}
    have hT : IsOpen T :=
      hG.inter (isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous)
    let s : ℂ → N := fun u => e.symm (0, L.symm u)
    set V := {u : ℂ | ((0 : ℝ), L.symm u) ∈ e.target ∩ e.symm ⁻¹' T}
    have hV : IsOpen V := (e.isOpen_inter_preimage_symm hT).preimage
      (continuous_const.prodMk L.symm.continuous)
    have hsD : ∀ u ∈ V, s u ∈ D := fun u hu => (hGD _ hu.2.1).2 ⟨hu.2.2.le, by
      rw [← heG _ hu.2.1]
      show (e (e.symm _)).1 = 0
      rw [e.right_inv hu.1]⟩
    let r : ℂ → ℂ := fun u => if hu : s u ∈ D then h ⟨s u, hu⟩ else 0
    have hopen : IsOpen (r '' V) := by
      refine isOpen_image_of_continuousOn_injOn hV ?_ fun a ha b hb hab => ?_
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_subtype_val.comp (h.continuous.comp
          (Continuous.subtype_mk (f := fun u : V => s u) ?_ fun u => hsD u u.2))).congr
          fun u => by simp [r, hsD u u.2]
        exact e.continuousOn_symm.comp_continuous (continuous_const.prodMk
          (L.symm.continuous.comp continuous_subtype_val)) fun u => u.2.1
      · simp only [r, dif_pos (hsD a ha), dif_pos (hsD b hb)] at hab
        have := e.symm.injOn ha.1 hb.1 (congrArg Subtype.val (h.injective (Subtype.ext hab)))
        exact L.symm.injective (congrArg Prod.snd this)
    have hwV : L (e (f w)).2 ∈ V := by
      have he : ((0 : ℝ), L.symm (L (e (f w)).2)) = e (f w) := by
        rw [L.symm_apply_apply]
        exact Prod.ext (by rw [heG _ hpG]; exact ((hGD _ hpG).1 hp).2.symm) rfl
      show ((0 : ℝ), L.symm (L (e (f w)).2)) ∈ e.target ∩ e.symm ⁻¹' T
      rw [he]
      exact ⟨e.map_source (hGe hpG), by rw [mem_preimage, e.left_inv (hGe hpG)]; exact ⟨hpG, hpos⟩⟩
    have hrw : w ∈ r '' V := ⟨_, hwV, by
      have hs : s (L (e (f w)).2) = f w := by
        show e.symm ((0 : ℝ), L.symm (L (e (f w)).2)) = f w
        rw [L.symm_apply_apply, show ((0 : ℝ), (e (f w)).2) = e (f w) from
          Prod.ext (by rw [heG _ hpG]; exact ((hGD _ hpG).1 hp).2.symm) rfl,
          e.left_inv (hGe hpG)]
      have hsD' : s (L (e (f w)).2) ∈ D := by rw [hs]; exact hp
      simp only [r, dif_pos hsD']
      have hsub : (⟨s (L (e (f w)).2), hsD'⟩ : D) =
          h.symm ⟨w, sphere_subset_closedBall hw⟩ :=
        Subtype.ext (hs.trans (dif_pos (sphere_subset_closedBall hw)))
      rw [hsub, h.apply_symm_apply]⟩
    have hsub : r '' V ⊆ ball (0 : ℂ) 1 := by
      rw [← interior_closedBall (0 : ℂ) one_ne_zero]
      exact interior_maximal (by
        rintro _ ⟨u, hu, rfl⟩
        simp only [r, dif_pos (hsD u hu)]
        exact (h _).2) hopen
    exact (mem_ball_zero_iff.1 (hsub hrw)).ne (mem_sphere_zero_iff_norm.1 hw)

/-- A disc that reaches no core meets the edge in a connected set. -/
theorem isConnected_inter_edge (hD : D ∈ F.freeDiscs) : IsConnected (D ∩ P.edge) := by
  obtain ⟨f, hf, -, -, he⟩ := F.exists_param_freeDisc hD
  rw [he]
  exact (isConnected_sphere (Complex.rank_real_complex.symm ▸ Nat.one_lt_ofNat) 0
    zero_le_one).image f
    (hf.mono sphere_subset_closedBall)

end Canon.Sutured.Frame

end

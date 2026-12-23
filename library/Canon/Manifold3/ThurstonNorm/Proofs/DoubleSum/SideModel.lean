/-
A compact manifold with boundary as a compact side in a manifold without boundary.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold

/-!
# A 3-manifold with boundary as a compact side

A compact 3-manifold with boundary pushed into its interior along a collar is a compact side in
the interior, a manifold without boundary, by a map that is a diffeomorphism onto the side.

## Main definitions

* `Manifold3.DoubleSum.IsSideModel`

## Main results

* `Manifold3.DoubleSum.exists_isSideModel`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Manifold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The map `s` is a diffeomorphism of `N` onto the compact side `0 ≤ h`, with inverse `r`, and
carries the boundary onto the edge. -/
structure IsSideModel {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (h : X → ℝ) (s : N → X) (r : X → N) : Prop where
  isCompactSide : Chartwise.IsCompactSide h
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ s
  mem_side : ∀ y, 0 ≤ h (s y)
  contMDiffOn_retract : ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x}
  retract_apply : ∀ y, r (s y) = y
  apply_retract : ∀ x, 0 ≤ h x → s (r x) = x
  edge_iff : ∀ y, h (s y) = 0 ↔ (𝓡∂ 3).IsBoundaryPoint y

variable [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [IsManifold (𝓡∂ 3) ∞ N]

/-- **The side model.**  A compact oriented 3-manifold with boundary is a compact side in an
orientable 3-manifold without boundary. -/
theorem exists_isSideModel (o : Manifold.Orientation (𝓡∂ 3) N) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (_ : IsManifold (𝓡 3) ∞ X)
      (h : X → ℝ) (s : N → X) (r : X → N),
      IsSideModel h s r ∧ Canon.IsOrientableManifold 3 X := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary N) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 N
  have : CompactSpace ((𝓡∂ 3).boundary N) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := N) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hce, hc0, hcint⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := N)
  have hinj := hce.injective
  obtain ⟨Φ, hmono, hΦ1, hΦid⟩ := Manifold.exists_diffeomorph_shift_eq_id one_pos
  obtain ⟨σ, hσ, hσid, hσ1, -, -, hσpos, hσ0⟩ := Canon.exists_signProfile
  obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) N
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have hΦ0 : Φ 0 = 1 := by rw [hΦ1 0 zero_le_one]; norm_num
  have hΦnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht =>
    (hΦ0.symm ▸ zero_le_one : (0 : ℝ) ≤ Φ 0).trans (hmono.monotone ht)
  set T := Manifold.collarTwist c Φ
  set T' := Manifold.collarTwist c Φ.symm
  set θ : ℝ → ℝ := fun t => σ (t - 1) - 1
  have hTr : range T = (c '' {q | Manifold.halfLineCoord q.1 < 1})ᶜ := by
    rw [← hΦ0]; exact Manifold.range_collarTwist_of_strictMono hinj Φ hmono (hΦnn 0 le_rfl)
  have hint : ∀ y, T y ∈ range ι := fun y => by
    rw [hιr]
    by_contra hb
    have hb' : T y ∈ (𝓡∂ 3).boundary N := by
      rwa [← (𝓡∂ 3).compl_interior, mem_compl_iff]
    exact hTr.subset (mem_range_self y)
      ⟨(Manifold.halfLineMk 0, ⟨T y, hb'⟩), by simp, hc0 ⟨T y, hb'⟩⟩
  choose s hs using hint
  set H : N → ℝ := fun w => Manifold.collarFun c θ w + 1
  have hH : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H :=
    (Manifold.contMDiff_collarFun hc hinj ((hσ.comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const) (R := 2) fun t ht => by simp [hσ1 (t - 1) (by linarith)]).add
      contMDiff_const
  have hHc : ∀ q, H (c q) = σ (Manifold.halfLineCoord q.1 - 1) := fun q => by
    simp [H, θ, Manifold.collarFun_apply hinj]
  have hHout : ∀ w ∉ range c, H w = 1 := fun w hw => by
    simp [H, Manifold.collarFun_of_notMem_range hw]
  have hside : ∀ w, 0 ≤ H w ↔ w ∈ range T := fun w => by
    rw [hTr, mem_compl_iff]
    by_cases hw : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw
      rw [hHc, hinj.mem_set_image, mem_ofPred_eq, not_lt]
      refine ⟨fun h0 => not_lt.1 fun hlt => ?_, fun h1 => ?_⟩
      · have hne : σ (Manifold.halfLineCoord q.1 - 1) ≠ 0 := fun e => by
          linarith [(hσ0 _).1 e]
        linarith [(hσpos _).1 (lt_of_le_of_ne h0 (Ne.symm hne))]
      · rcases h1.eq_or_lt with e | hlt
        · rw [← e, sub_self, (hσ0 0).2 rfl]
        · exact ((hσpos _).2 (by linarith)).le
    · rw [hHout w hw]
      exact iff_of_true zero_le_one fun ⟨q, _, e⟩ => hw ⟨q, e⟩
  have hT : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ T :=
    Manifold.contMDiff_collarTwist hc hinj Φ.contMDiff.contDiff hΦnn (R := 1 + 2) hΦid
  have hsymm : ∀ t, 1 ≤ t → 0 ≤ Φ.symm t := fun t ht => not_lt.1 fun h => by
    have := hmono h
    rw [Φ.apply_symm_apply, hΦ0] at this
    linarith
  have hT'T : ∀ y, T' (T y) = y := fun y => by
    show Manifold.collarTwist c Φ.symm (Manifold.collarTwist c Φ y) = y
    rw [Manifold.collarTwist_collarTwist hinj hΦnn,
      Manifold.collarTwist_congr hinj (φ := Φ.symm ∘ Φ) (ψ := id)
        fun t _ => Φ.symm_apply_apply t, Manifold.collarTwist_id hinj]
    rfl
  have hT' : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ T' (range T) := by
    intro w hw
    by_cases hwc : w ∈ range c
    · obtain ⟨q, rfl⟩ := hwc
      have hq := hc q
      have hloc : hq.localInverse.source ∈ 𝓝 (c q) :=
        hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source
      have h2 : ContMDiffOn ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
          (Prod.map (Manifold.halfLineMap Φ.symm) (id : (𝓡∂ 3).boundary N → _))
          {p | 1 ≤ Manifold.halfLineCoord p.1} := by
        refine ContMDiffOn.prodMk ?_ contMDiff_snd.contMDiffOn
        rw [Manifold.contMDiffOn_iff_halfLineCoord_comp]
        exact (Φ.symm.contMDiff.comp (Manifold.contMDiff_halfLineCoord.comp
          contMDiff_fst)).contMDiffOn.congr fun p hp =>
            Manifold.halfLineCoord_map (hsymm _ hp)
      have hmaps : ∀ z ∈ range T ∩ hq.localInverse.source,
          1 ≤ Manifold.halfLineCoord (hq.localInverse z).1 := fun z hz => not_lt.1 fun hlt => by
        rw [hTr] at hz
        exact hz.1 ⟨_, hlt, hq.localInverse_right_inv hz.2⟩
      have h3 : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3) ∞
          (c ∘ Prod.map (Manifold.halfLineMap Φ.symm) id ∘ hq.localInverse)
          (range T ∩ hq.localInverse.source) (c q) :=
        hc.contMDiff.contMDiffAt.comp_contMDiffWithinAt (c q)
          ((h2 _ (hmaps _ ⟨hw, mem_of_mem_nhds hloc⟩)).comp (c q)
            hq.localInverse_contMDiffAt.contMDiffWithinAt hmaps)
      refine (h3.congr (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hloc))
      · show T' z = _
        conv_lhs => rw [← (show c (hq.localInverse z) = z from hq.localInverse_right_inv hz.2)]
        exact Manifold.collarTwist_apply hinj _ _
      · show T' (c q) = _
        conv_lhs => rw [← (show c (hq.localInverse (c q)) = c q from
          hq.localInverse_right_inv (mem_of_mem_nhds hloc))]
        exact Manifold.collarTwist_apply hinj _ _
    · refine ContMDiffAt.contMDiffWithinAt ?_
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(Manifold.isClosed_image_halfLineCoord_le hc.contMDiff.continuous
        (1 + 2)).isOpen_compl.mem_nhds fun ⟨q, _, e⟩ => hwc ⟨q, e⟩] with z hz
      exact Manifold.collarTwist_of_notMem_image hinj
        (fun t ht => Φ.toEquiv.symm_apply_eq.2 (hΦid t ht).symm) hz
  have hh : Chartwise.IsCompactSide (fun x => H (ι x)) := by
    refine ⟨hH.comp hι.contMDiff, fun x hx => ?_, ?_⟩
    · obtain ⟨q, hq⟩ : ι x ∈ range c := by
        by_contra hn
        rw [hHout _ hn] at hx
        exact one_ne_zero hx
      rw [← hq, hHc, hσ0] at hx
      set γ : ℝ → N := fun u => c (Manifold.halfLineMk (1 + u), q.2)
      have hγ0 : γ 0 = ι x := by
        show c (Manifold.halfLineMk (1 + 0), q.2) = ι x
        rw [add_zero, show (1 : ℝ) = Manifold.halfLineCoord q.1 by linarith,
          Manifold.halfLineMk_coord, hq]
      have hγr : ∀ u, -1 < u → γ u ∈ range ι := fun u hu => by
        rw [hιr]
        exact hcint _ _ (by rw [Manifold.halfLineCoord_mk]; exact lt_max_of_lt_left (by linarith))
      have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ 0 := by
        refine hc.contMDiff.contMDiffAt.comp 0 (ContMDiffAt.prodMk ?_ contMDiffAt_const)
        rw [Manifold.contMDiffAt_iff_halfLineCoord_comp]
        refine (((contDiff_const (c := (1 : ℝ))).add
          contDiff_id).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
        exact Manifold.halfLineCoord_mk_of_nonneg (by linarith [mem_Ioi.1 hu] : (0 : ℝ) ≤ 1 + u)
      have : Nonempty X := ⟨x⟩
      set β : ℝ → X := invFun ι ∘ γ
      have hβ0 : β 0 = x := by
        show invFun ι (γ 0) = x
        rw [hγ0, leftInverse_invFun hιe.injective x]
      have hιβ : ι ∘ β =ᶠ[𝓝 0] γ := by
        filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
        exact invFun_eq (hγr u hu)
      have hβc : ContinuousAt β 0 := by
        rw [hιe.isEmbedding.isInducing.continuousAt_iff]
        exact hγ.continuousAt.congr hιβ.symm
      have hβ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ β 0 :=
        (hι (β 0)).contMDiffAt_of_comp_o hβc (hγ.congr_of_eventuallyEq hιβ)
      intro h0
      have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have h1 := ((hH.comp hι.contMDiff) (β 0)).mdifferentiableAt hd
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((H ∘ ι) ∘ β) 0 = 0 := by
        rw [mfderiv_comp 0 h1 (hβ.mdifferentiableAt hd), hβ0,
          show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H ∘ ι) x = 0 from h0]
        exact ContinuousLinearMap.zero_comp _
      have h3 : ((H ∘ ι) ∘ β) =ᶠ[𝓝 (0 : ℝ)] id := by
        filter_upwards [hιβ, Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
          (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu hu'
        show H ((ι ∘ β) u) = u
        rw [hu, hHc, Manifold.halfLineCoord_mk_of_nonneg (by linarith [hu'.1]),
          add_sub_cancel_left, hσid u (abs_le.2 ⟨hu'.1.le, hu'.2.le⟩)]
      rw [h3.mfderiv_eq, mfderiv_id] at h2
      exact one_ne_zero (α := ℝ) (DFunLike.congr_fun h2 (1 : ℝ))
    · have : {x | 0 ≤ H (ι x)} = ι ⁻¹' range T := Set.ext fun x => hside (ι x)
      rw [this]
      exact hιe.isInducing.isCompact_preimage' (isCompact_range hT.continuous)
        (range_subset_iff.2 fun y => ⟨s y, hs y⟩)
  have hsec : SecondCountableTopology X := hιe.isEmbedding.secondCountableTopology
  refine ⟨X, inferInstance, inferInstance, hsec, inferInstance, inferInstance, fun x => H (ι x), s,
    fun x => T' (ι x), ⟨hh, ?_, fun y => ?_, ?_, fun y => ?_, fun x hx => ?_, fun y => ?_⟩, ?_⟩
  · exact Canon.contMDiff_of_comp_isOpenEmbedding hι hιe
      (by rw [show ι ∘ s = T from funext hs]; exact hT)
  · rw [hside, hs]; exact mem_range_self y
  · exact hT'.comp hι.contMDiff.contMDiffOn fun x hx => (hside _).1 hx
  · show T' (ι (s y)) = y
    rw [hs, hT'T]
  · obtain ⟨y, hy⟩ := (hside _).1 hx
    refine hιe.injective ?_
    rw [hs]
    show T (T' (ι x)) = ι x
    rw [← hy, hT'T]
  · show H (ι (s y)) = 0 ↔ _
    rw [hs]
    refine ⟨fun h0 => ?_, fun hb => ?_⟩
    · obtain ⟨q, hq⟩ : T y ∈ range c := by
        by_contra hn
        rw [hHout _ hn] at h0
        exact one_ne_zero h0
      rw [← hq, hHc, hσ0] at h0
      have hy : y = T' (c q) := by rw [hq, hT'T]
      have h01 : Φ.symm 1 = 0 := Φ.toEquiv.symm_apply_eq.2 hΦ0.symm
      have : Manifold.halfLineMap Φ.symm q.1 = Manifold.halfLineMk 0 := by
        refine Manifold.halfLine_ext ?_
        rw [Manifold.halfLineCoord_map (hsymm _ (by linarith)),
          Manifold.halfLineCoord_mk_of_nonneg le_rfl,
          show Manifold.halfLineCoord q.1 = 1 by linarith,
          h01]
      rw [hy, show T' (c q) = c (Manifold.halfLineMap Φ.symm q.1, q.2) from
        Manifold.collarTwist_apply hinj _ q, this, hc0]
      exact q.2.2
    · have : T y = c (Manifold.halfLineMk 1, ⟨y, hb⟩) := by
        show Manifold.collarTwist c Φ y = _
        conv_lhs => rw [show y = c (Manifold.halfLineMk 0, ⟨y, hb⟩) from (hc0 ⟨y, hb⟩).symm]
        rw [Manifold.collarTwist_apply hinj, Manifold.halfLineMap_mk Φ le_rfl, hΦ0]
      rw [this, hHc, Manifold.halfLineCoord_mk_of_nonneg zero_le_one, sub_self, (hσ0 0).2 rfl]
  · rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace, ∅, fun x => (hX.false x).elim, by simp⟩
    · have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
      exact Canon.isOrientableManifold_of_partialHomeomorph
        (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
          manifoldInterior_eq_univ_of_chartedSpace)
        (Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩)
        (hιe.toOpenPartialHomeomorph ι) fun x _ => mem_univ x

end Manifold3.DoubleSum

end

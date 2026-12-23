import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Parts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.PushedGraph
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautDisc

/-!
# Incompressible parts of a taut piece

A disc in a taut piece with rim off the sutures in `R₊` moves beyond `R₊` pushed in, keeping its
rim. If the rim were essential in a component with boundary, compressing the pushed component
would give a competitor of greater Euler characteristic, as a new sphere would have to be the whole
compressed component. With the closed components this gives incompressibility of both parts.

## Main results

* `Canon.Sutured.Piece.IsTaut.exists_disc_rPlus`: discs in `R₊`, or `R₊` is the whole edge;
* `Canon.Sutured.Piece.IsTaut.exists_disc_edge`: discs in the edge off the sutures.
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- A loop off the sutures in a component of `R₊` with boundary that bounds a disc in a taut piece
bounds one in `R₊`. -/
theorem IsTaut.exists_disc_extension_rPlus (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1)) (hm : MapsTo f (closedBall 0 1) P.side)
    (hb : MapsTo f (sphere 0 1) (P.rPlus \ P.sutures))
    (hmeet : (connectedComponentIn P.rPlus (f 1) ∩ P.sutures).Nonempty) :
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧ MapsTo f' (closedBall 0 1) P.rPlus ∧
      (sphere 0 1).EqOn f' f := by
  classical
  obtain ⟨g, δ, raise, hg, hδ, hgreg, hge, hrc, hraise, hbij, hfixs⟩ := exists_pushed_graph P
  obtain ⟨hRM, hRb⟩ := isTopologicalManifoldWithBoundary_rPlus P
  have := hRM.locallyPathConnectedSpace
  set Z := P.side ∩ g ⁻¹' {0}
  have : CompactSpace P.rPlus := isCompact_iff_compactSpace.1 P.isCompact_rPlus
  have hr0 : ContinuousOn (fun y => raise (0, y)) P.rPlus :=
    hrc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨self_mem_Ici, show 0 ≤ P.height y from hy.1.ge⟩
  let eR : P.rPlus ≃ₜ Z := Continuous.homeoOfEquivCompactToT2
    (f := hbij.equiv fun y => raise (0, y)) (hr0.domRestrict.subtype_mk fun y => hbij.mapsTo y.2)
  have hx : f 1 ∈ P.rPlus := (hb (by simp)).1
  -- the copy of the component, and the open piece without the other components
  set C := connectedComponent (⟨f 1, hx⟩ : P.rPlus)
  set X := (fun y : P.rPlus => (eR y : N)) '' C
  have hcont : Continuous fun y : P.rPlus => (eR y : N) :=
    continuous_subtype_val.comp eR.continuous
  have hXc : IsCompact X := isClosed_connectedComponent.isCompact.image hcont
  have hXconn : IsConnected X := isConnected_connectedComponent.image _ hcont.continuousOn
  have hXZ : X ⊆ Z := by
    rintro _ ⟨y, -, rfl⟩
    exact (eR y).2
  have hrestc : IsCompact (Z \ X) := by
    rw [show Z \ X = (fun y : P.rPlus => (eR y : N)) '' Cᶜ from Set.ext fun y =>
      ⟨fun ⟨hy, hyX⟩ => ⟨eR.symm ⟨y, hy⟩, fun h => hyX ⟨_, h, by simp⟩, by simp⟩,
        fun ⟨w, hw, hwy⟩ => hwy ▸ ⟨(eR w).2, fun ⟨v, hv, hvw⟩ =>
          hw (eR.injective (Subtype.ext hvw) ▸ hv)⟩⟩]
    exact isOpen_connectedComponent.isClosed_compl.isCompact.image hcont
  set W := {y | 0 < P.height y} \ (Z \ X)
  have hWo : IsOpen W := P.isCompactSide.isOpen_pos.sdiff hrestc.isClosed
  have hWs : W ⊆ P.side := fun y hy => le_of_lt (show 0 < P.height y from hy.1)
  set S := {y | y ∈ W ∧ -g y = 0}
  have hSX : ∀ y ∈ W, y ∈ S ↔ y ∈ X := fun y hy =>
    ⟨fun h => by_contra fun hX => hy.2 ⟨⟨hWs hy, neg_eq_zero.1 h.2⟩, hX⟩,
      fun h => ⟨hy, neg_eq_zero.2 (hXZ h).2⟩⟩
  -- the disc raised beyond the copy
  set L := Complex.orthonormalBasisOneI.repr
  let F : EuclideanSpace ℝ (Fin 2) → N := fun v => raise (δ * (1 - ‖v‖), f (L.symm v))
  have hL : MapsTo L.symm (closedBall 0 1) (closedBall (0 : ℂ) 1) := fun v hv => by
    simpa [L.symm.norm_map] using hv
  have harg : MapsTo (fun v : EuclideanSpace ℝ (Fin 2) => (δ * (1 - ‖v‖), f (L.symm v)))
      (closedBall 0 1) (Ici 0 ×ˢ P.side) := fun v hv =>
    ⟨mul_nonneg hδ.le (sub_nonneg.2 (mem_closedBall_zero_iff.1 hv)), hm (hL hv)⟩
  have hF : ContinuousOn F (closedBall 0 1) := hrc.comp
    ((continuous_const.mul (continuous_const.sub continuous_norm)).continuousOn.prodMk
      (hf.comp L.symm.continuous.continuousOn hL)) harg
  have hLs : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, L.symm v ∈ sphere (0 : ℂ) 1 :=
    fun v => by simp [L.symm.norm_map]
  have hrimC : ∀ z (hz : z ∈ sphere (0 : ℂ) 1), (⟨f z, (hb hz).1⟩ : P.rPlus) ∈ C := fun z hz => by
    have h := ((isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
      zero_le_one).image f (hf.mono sphere_subset_closedBall)).isPreconnected
      |>.subset_connectedComponentIn (mem_image_of_mem f (show (1 : ℂ) ∈ sphere 0 1 by simp))
      (fun y hy => by obtain ⟨w, hw, rfl⟩ := hy; exact (hb hw).1) (mem_image_of_mem f hz)
    rw [connectedComponentIn_eq_image hx] at h
    obtain ⟨w, hw, hwz⟩ := h
    exact (Subtype.ext hwz : w = ⟨f z, (hb hz).1⟩) ▸ hw
  have hFrim : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F v = eR ⟨f (L.symm v), (hb (hLs v)).1⟩ := fun v => by
    show raise (δ * (1 - ‖(v : EuclideanSpace ℝ (Fin 2))‖), _) = raise (0, _)
    rw [mem_sphere_zero_iff_norm.1 v.2, sub_self, mul_zero]
  have hFX : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F v ∈ X := fun v =>
    ⟨_, hrimC _ (hLs v), (hFrim v).symm⟩
  have hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ -g y} := fun v hv => by
    obtain ⟨-, hg0, hgneg, hδh, hrim⟩ := hraise _ (harg hv)
    refine ⟨?_, neg_nonneg.2 hg0⟩
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
    · exact ⟨lt_of_lt_of_le (lt_min (mul_pos hδ (sub_pos.2 h)) hδ) hδh,
        fun hrest => (hgneg (mul_pos hδ (sub_pos.2 h))).ne hrest.1.2⟩
    · have hv' : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_sphere_zero_iff_norm.2 h
      have hz := hb (hLs ⟨v, hv'⟩)
      exact ⟨hrim hz.1.1 (hz.1.2.lt_of_ne fun e => hz.2 ⟨hz.1.1, e.symm⟩),
        fun hrest => hrest.2 (hFX ⟨v, hv'⟩)⟩
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
    ⟨fun v => ⟨F v, (hSX _ (hFW (sphere_subset_closedBall v.2)).1).2 (hFX v)⟩,
      ((hF.mono sphere_subset_closedBall).domRestrict).subtype_mk _⟩
  by_cases hnull : γ.Nullhomotopic
  · let ι : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun z => ⟨L z, mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe z))⟩,
        (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let η : C(S, P.rPlus) := ⟨fun y => eR.symm ⟨y, hXZ ((hSX _ y.2.1).1 y.2)⟩,
      eR.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    obtain ⟨f', hf', hf'R, hf'e⟩ :=
      Chartwise.exists_disc_of_nullhomotopic _ ((hnull.comp_right η).comp_left ι)
    refine ⟨f', hf', hf'R, fun z hz => ?_⟩
    let v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ι ⟨z, hz⟩
    refine (hf'e ⟨z, hz⟩).trans ?_
    have heq : (⟨F v, hXZ (hFX v)⟩ : Z) = eR ⟨f z, (hb hz).1⟩ :=
      Subtype.ext ((hFrim v).trans (congrArg (fun w : P.rPlus => (eR w : N)) (Subtype.ext
        (show f (L.symm (L z)) = f z by rw [L.symm_apply_apply]))))
    exact (congrArg (fun y => ((eR.symm y : P.rPlus) : N)) heq).trans
      (by rw [eR.symm_apply_apply])
  exfalso
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  obtain ⟨c, k, H, K, η, hc, -, hcW, hK, hKc, heq, hH, hreg, hzero, hηc, hη⟩ :=
    exists_compressed_level hWo hg.neg.contMDiffOn
      (fun y hy h0 hd => hgreg y (hWs hy) (neg_eq_zero.1 h0) (by
        rw [show (fun z => -g z) = -g from rfl, mfderiv_neg] at hd
        exact neg_eq_zero.1 hd))
      hF hFW γ (fun v => rfl) hnull
  let G : N → ℝ := fun y => -H y
  have hGK : ∀ y ∉ K, G =ᶠ[𝓝 y] g := fun y hy =>
    (heq.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy)).mono
      fun z hz => (congrArg Neg.neg hz).trans (neg_neg _)
  have hGoff : ∀ y ∉ W, G =ᶠ[𝓝 y] g := fun y hy => hGK y fun h => hy (hcW (hKc h))
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := fun y => by
    by_cases hy : y ∈ W
    · exact (hH.contMDiffAt (hWo.mem_nhds hy)).neg
    · exact (hg y).congr_of_eventuallyEq (hGoff y hy)
  have hmemX : ∀ p ∈ c.source, c p ∈ X ↔ ‖p.1‖ = 1 := fun p hp =>
    (hSX _ (hcW (c.map_source hp))).symm.trans (hc.mem_iff p hp)
  have hcX : IsCompressionChart X c := ⟨hc.source_eq, hc.target_subset, hmemX⟩
  have hcZ : IsCompressionChart Z c := ⟨hc.source_eq, hc.target_subset, fun p hp =>
    ⟨fun h => (hmemX p hp).1 (by_contra fun hX => (hcW (c.map_source hp)).2 ⟨h, hX⟩),
      fun h => hXZ ((hmemX p hp).2 h)⟩⟩
  set Z' := P.side ∩ G ⁻¹' {0}
  have hZ' : Z' = compressed Z c := by
    ext y
    by_cases hy : y ∈ W
    · have hyZ : y ∈ Z ↔ y ∈ S := Iff.trans
        ⟨fun h => by_contra fun hX => hy.2 ⟨h, hX⟩, fun h => hXZ h⟩ (hSX y hy).symm
      rw [show y ∈ compressed Z c ↔ y ∈ compressed S c by
          simp only [compressed, mem_union, Set.mem_sdiff, hyZ], ← hzero]
      exact ⟨fun h => ⟨hy, neg_eq_zero.1 h.2⟩, fun h => ⟨hWs hy, neg_eq_zero.2 h.2⟩⟩
    · have hyt : y ∉ c.target := fun h => hy (hcW h)
      rw [IsCompressionChart.mem_compressed_iff_of_notMem hyt]
      refine and_congr_right fun _ => ?_
      show G y = 0 ↔ g y = 0
      rw [(hGoff y hy).eq_of_nhds]
  have hout : ∀ y, P.height y = 0 → y ∉ W := fun y hy h =>
    (show 0 < P.height y from h.1).ne' hy
  have hGe : ∀ y, P.height y = 0 → G y = P.sign y := fun y hy =>
    (hGoff y (hout y hy)).eq_of_nhds.trans (hge y hy)
  have hGreg : ∀ y ∈ P.side, G y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0 := fun y hy h0 hd => by
    by_cases hyW : y ∈ W
    · rw [show G = -H from rfl, mfderiv_neg] at hd
      exact hreg y hyW (neg_eq_zero.1 h0) (neg_eq_zero.1 hd)
    · rw [(hGoff y hyW).mfderiv_eq] at hd
      rw [(hGoff y hyW).eq_of_nhds] at h0
      exact hgreg y hy h0 hd
  have hGtr : ∀ y, P.height y = 0 → G y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, G z)) y) := fun y hy h0 => by
    refine surjective_mfderiv_prod_of_eqOn P.contMDiff_sign hG P.isCompactSide.contMDiff hy hGe
      (P.transverse y hy ?_)
    rw [← hGe y hy, h0, abs_zero]
    exact zero_le_one
  -- the compressed copy is a closed and open part of the new level
  have hrestt : ∀ y ∈ Z \ X, y ∉ c.target := fun y hy ht => (hcW ht).2 hy
  have hsplit : Z' = (Z \ X) ∪ compressed X c := by
    rw [hZ']
    ext y
    by_cases ht : y ∈ c.target
    · have : ¬ (y ∈ Z ∧ y ∉ X) := fun h => hrestt y h ht
      simp only [compressed, mem_union, Set.mem_sdiff, ht, not_true, and_false, false_or, this]
    · simp only [mem_union, IsCompressionChart.mem_compressed_iff_of_notMem ht, Set.mem_sdiff]
      exact ⟨fun h => (em (y ∈ X)).symm.imp (⟨h, ·⟩) id, fun h => h.elim And.left (hXZ ·)⟩
  have hsplitd : Disjoint (Z \ X) (compressed X c) := disjoint_left.2 fun y hy hy' =>
    hy.2 ((IsCompressionChart.mem_compressed_iff_of_notMem (hrestt y hy)).1 hy')
  have hZ'c : IsCompact Z' :=
    P.isCompact_side.inter_right (isClosed_singleton.preimage hG.continuous)
  have hX'c : IsCompact (compressed X c) := by
    convert hZ'c.inter_right (hXc.union hK).isClosed using 1
    refine Set.ext fun y => ⟨fun h => ⟨hsplit.superset (.inr h), ?_⟩, fun h => ?_⟩
    · by_contra hy
      rw [mem_union, not_or] at hy
      by_cases hyW : y ∈ W
      · have h0 : g y = 0 := (hGK y hy.2).eq_of_nhds ▸ (hsplit.superset (.inr h)).2
        exact hy.1 (by_contra fun hX => hyW.2 ⟨⟨hWs hyW, h0⟩, hX⟩)
      · exact hy.1 ((IsCompressionChart.mem_compressed_iff_of_notMem
          fun ht => hyW (hcW ht)).1 h)
    · refine (hsplit.subset h.1).resolve_left fun hy => ?_
      exact h.2.elim hy.2 fun hk => (hcW (hKc hk)).2 hy
  obtain ⟨hZ'M, hZ'b⟩ := isTopologicalManifoldWithBoundary_levelPart P.isCompactSide hG isOpen_univ
    (show Z' = {y | y ∈ univ ∧ 0 ≤ P.height y ∧ G y = 0} from
      Set.ext fun y => ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => h.2⟩)
    hZ'c (fun y hy => hGreg y hy.1 hy.2)
    (fun y hy h0 => surjective_mfderiv_swap_pair ((hG y).mdifferentiableAt (by simp))
      ((P.isCompactSide.contMDiff y).mdifferentiableAt (by simp)) (hGtr y h0 hy.2))
  have hsub : compressed X c ⊆ Z' := fun y hy => hsplit.superset (.inr hy)
  have hι : IsOpenEmbedding (inclusion hsub) := by
    refine ⟨IsEmbedding.inclusion hsub, ?_⟩
    rw [range_inclusion]
    convert hrestc.isClosed.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ Z'))) using 1
    ext y
    exact ⟨fun h h' => disjoint_left.1 hsplitd h' h, (hsplit.subset y.2).resolve_left⟩
  have hbd : ∀ y : compressed X c, y ∈ manifoldBoundary 2 (compressed X c) ↔
      P.height (y : N) = 0 := fun y =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding hι y).symm.trans
      (Set.ext_iff.1 hZ'b (inclusion hsub y))
  have hcentre : ∀ y : compressed X c, (y : N) ∈ compressionCentres c →
      y ∈ manifoldInterior 2 (compressed X c) := fun y hy => not_not.1 fun hb => by
    refine hout _ ((hbd y).1 hb) (hcW ?_)
    rcases hy with h | h
    · exact h ▸ c.map_source (hc.centre_mem_source (abs_of_pos centreHeight.pos))
    · exact (show (y : N) = _ from h) ▸ c.map_source (hc.centre_mem_source
        (by rw [abs_neg, abs_of_pos centreHeight.pos]))
  have hno : ¬ BoundsDiscIn X (c '' (sphere 0 1 ×ˢ {0})) := by
    rintro ⟨d, hd, hdX, hdrim⟩
    let dR : planeDisc → P.rPlus := fun v => eR.symm ⟨d v, hXZ (hdX ⟨v, rfl⟩)⟩
    obtain ⟨-, hint⟩ := isOpen_image_openDisc hRM (f := dR)
      (eR.symm.continuous.comp (hd.continuous.subtype_mk _))
      fun p q h => hd.injective (congrArg Subtype.val (eR.symm.injective h))
    have hdW : ∀ v, d v ∈ W := fun v => by
      refine ⟨?_, fun h => h.2 (hdX ⟨v, rfl⟩)⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 v.2) with hv | hv
      · refine not_not.1 fun hW => ?_
        have h0 : P.height (d v) = 0 :=
          le_antisymm (not_lt.1 hW) (show 0 ≤ P.height (d v) from (hXZ (hdX ⟨v, rfl⟩)).1)
        have hpre : dR v ∉ manifoldBoundary 2 P.rPlus := fun hb' => hb' (hint ⟨v, hv, rfl⟩)
        rw [hRb] at hpre
        refine hpre ⟨(dR v).2.1, le_antisymm (not_lt.1 fun hpos => ?_) (dR v).2.2⟩
        have h1 := (hraise (0, (dR v : N)) ⟨self_mem_Ici,
          show 0 ≤ P.height (dR v : N) from (dR v).2.1.ge⟩).2.2.2.2 (dR v).2.1 hpos
        rw [show raise (0, (dR v : N)) = d v from
          congrArg Subtype.val (eR.apply_symm_apply _)] at h1
        exact h1.ne' h0
      · obtain ⟨q, hq, hqv⟩ := hdrim.subset ⟨v, hv, rfl⟩
        exact (hqv ▸ hcW (c.map_source (hc.mem_source
          ((mem_sphere_zero_iff_norm.1 hq.1).trans_lt one_lt_two)
          (by simp [mem_singleton_iff.1 hq.2]))) : d v ∈ W).1
    have hzd : ∀ z, (η z : N) ∈ range d := fun z => by
      obtain ⟨q, -, hq⟩ := hdrim.superset (mem_image_of_mem c
        (show ((z : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ sphere 0 1 ×ˢ {0} from ⟨z.2, rfl⟩))
      exact ⟨q, hq.trans (hηc z).symm⟩
    choose q hq using hzd
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    let qc : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨q, hd.isInducing.continuous_iff.2 (by
        rw [show d ∘ q = fun z => (η z : N) from funext hq]
        exact continuous_subtype_val.comp η.continuous)⟩
    let dc : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
      ⟨fun v => ⟨d v, (hSX _ (hdW v)).2 (hdX ⟨v, rfl⟩)⟩, hd.continuous.subtype_mk _⟩
    refine hη ?_
    rw [show η = dc.comp qc from ContinuousMap.ext fun z => Subtype.ext (hq z).symm]
    exact ((id_nullhomotopic _).comp_left qc).comp_right dc
  -- the component reaches the sutures, so its compression has boundary
  obtain ⟨s, hsC, hsS⟩ := hmeet
  have hs : s ∈ compressed X c := by
    rw [connectedComponentIn_eq_image hx] at hsC
    obtain ⟨w, hw, rfl⟩ := hsC
    refine (IsCompressionChart.mem_compressed_iff_of_notMem
      fun h => hout _ hsS.1 (hcW h)).2 ?_
    exact ⟨w, hw, hfixs _ hsS⟩
  have hfree : ∀ y ∈ Z', IsEmpty (connectedComponentIn Z' y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun y hy => ⟨fun φ => by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn (x := y) (F := Z')) _ _ hrestc.isClosed hX'c.isClosed
      ((connectedComponentIn_subset _ _).trans hsplit.subset)
      (by rw [hsplitd.inter_eq, inter_empty]) with h | h <;>
      have h' := h (mem_connectedComponentIn hy)
    · have hZy : connectedComponentIn Z y ⊆ Z \ X := by
        refine (isPreconnected_iff_subset_of_disjoint_closed.1
          (isPreconnected_connectedComponentIn (x := y) (F := Z)) X (Z \ X) hXc.isClosed
          hrestc.isClosed (fun z hz => (em (z ∈ X)).imp id fun hX =>
            ⟨connectedComponentIn_subset _ _ hz, hX⟩)
          (eq_empty_of_forall_notMem fun z hz => hz.2.2.2 hz.2.1)).resolve_left fun hX => ?_
        exact h'.2 (hX (mem_connectedComponentIn h'.1))
      have heq' : connectedComponentIn Z' y = connectedComponentIn Z y :=
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy) (h.trans sdiff_subset)).antisymm
          (isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn h'.1) fun z hz => hsplit.superset (.inl (hZy hz)))
      set w := eR.symm ⟨y, h'.1⟩ with hw
      have himg : eR.symm '' connectedComponent ⟨y, h'.1⟩ = connectedComponent w := by
        rw [← connectedComponentIn_univ, eR.symm.image_connectedComponentIn (mem_univ _),
          image_univ, eR.symm.surjective.range_eq, connectedComponentIn_univ]
      refine (hP.sphereFree_rPlus w w.2).false ?_
      refine (Homeomorph.setCongr (connectedComponentIn_eq_image w.2)).trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
        ((Homeomorph.setCongr himg.symm).trans ((eR.symm.image _).symm.trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        ((Homeomorph.setCongr (connectedComponentIn_eq_image h'.1).symm).trans
        ((Homeomorph.setCongr heq'.symm).trans φ))))))
    · have heq' : connectedComponentIn Z' y = connectedComponentIn (compressed X c) y :=
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy) h).antisymm (connectedComponentIn_mono y hsub)
      let φ' := (Homeomorph.setCongr heq'.symm).trans φ
      have hall := hcX.connectedComponentIn_compressed_of_sphere hXconn
        (hZ'M.of_isOpenEmbedding hι) hcentre hno h' φ'
      let ψ : compressed X c ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        (Homeomorph.setCongr hall.symm).trans φ'
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
      have hb' : (⟨s, hs⟩ : compressed X c) ∈ manifoldBoundary 2 (compressed X c) :=
        (hbd _).2 hsS.1
      exact (image_manifoldBoundary ψ).subset (mem_image_of_mem ψ hb')
        ((manifoldInterior_eq_univ_of_chartedSpace (n := 2)).superset (mem_univ (ψ ⟨s, hs⟩)))⟩
  have hcomp : P.IsCompetitor G := ⟨hG, hGreg, hGtr, fun y hy => by rw [hGe y hy],
    fun y hy => by rw [hGe y hy], hfree⟩
  obtain ⟨gR, hgR, ⟨e⟩⟩ := P.exists_isCompetitor_part (a := -1) (by simp) (R := P.rPlus)
    (by ext; simp [rPlus]) hP.sphereFree_rPlus
  obtain ⟨w, hw⟩ := hgR.exists_hasEulerChar hN
  have hZw : HasEulerChar Z w := (hw.of_homeomorph e).of_homeomorph eR
  have hle := hP.chi_le G hcomp
  rw [show eulerCharacteristic ↥(P.side ∩ G ⁻¹' {0}) = w + 2 from
      ((hcZ.hasEulerChar_compressed hZw).of_homeomorph (Homeomorph.setCongr hZ'.symm)
        ).eulerCharacteristic_eq,
    (hw.of_homeomorph e).eulerCharacteristic_eq] at hle
  omega

/-- A circle in `R₊` off the sutures that bounds a disc in a taut piece bounds one in `R₊` off the
sutures, unless `R₊` is the whole edge, connected and of Euler characteristic zero. -/
theorem IsTaut.exists_disc_rPlus (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (sphere 0 1))
    (hm : MapsTo f (closedBall 0 1) P.side) (hb : MapsTo f (sphere 0 1) (P.rPlus \ P.sutures)) :
    (∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.rPlus \ P.sutures) ∧
        D '' sphere 0 1 = f '' sphere 0 1) ∨
      P.rPlus = P.edge ∧ IsConnected P.edge ∧ eulerCharacteristic P.edge = 0 := by
  by_cases hs : Disjoint (connectedComponentIn P.rPlus (f 1)) P.sutures
  · exact hP.exists_disc_rPlus_of_disjoint hN hf hi hm hb hs
  obtain ⟨f', hf', hf'R, hf'e⟩ :=
    hP.exists_disc_extension_rPlus hN hf hm hb (not_disjoint_iff_nonempty_inter.1 hs)
  obtain ⟨hRM, hRb⟩ := isTopologicalManifoldWithBoundary_rPlus P
  classical
  let F : ℂ → P.rPlus := fun z =>
    if h : f' z ∈ P.rPlus then ⟨f' z, h⟩ else ⟨f 1, (hb (by simp)).1⟩
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : N) = f' z := fun z hz => by
    simp only [F, dif_pos (hf'R hz)]
  obtain ⟨d, hd, -, hdrim⟩ := boundsDiscIn_univ_of_injOn_sphere hRM
    (IsInducing.subtypeVal.continuousOn_iff.2 (hf'.congr hF))
    (F := F) fun z hz w hw h => hi hz hw (by
      rw [← hf'e hz, ← hf'e hw, ← hF z (sphere_subset_closedBall hz),
        ← hF w (sphere_subset_closedBall hw), h])
  obtain ⟨-, hint⟩ := isOpen_image_openDisc hRM hd.continuous hd.injective
  set L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z, L (Chartwise.discRetraction z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => by
      rw [mem_closedBall_zero_iff, L.norm_map]
      exact mem_closedBall_zero_iff.1 (Chartwise.discRetraction_mem z)
  have hLz : ∀ z ∈ closedBall (0 : ℂ) 1, L z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by rwa [mem_closedBall_zero_iff, L.norm_map, ← mem_closedBall_zero_iff]
  obtain ⟨D, hDc, hD⟩ : ∃ D : ℂ → N, Continuous D ∧
      ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), D z = (d ⟨L z, hLz z hz⟩ : N) :=
    ⟨fun z => (d ⟨_, hL z⟩ : N), continuous_subtype_val.comp (hd.continuous.comp
      ((L.continuous.comp Chartwise.continuous_discRetraction).subtype_mk hL)),
      fun z hz => by simp only [Chartwise.discRetraction_of_mem hz]⟩
  have hDrim : D '' sphere 0 1 = f '' sphere 0 1 := by
    rw [show f '' sphere 0 1 = Subtype.val '' (F '' sphere 0 1) by
      rw [image_image]
      exact (image_congr fun z hz =>
        (hF z (sphere_subset_closedBall hz)).trans (hf'e hz)).symm, ← hdrim, image_image]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨L z, hLz z (sphere_subset_closedBall hz)⟩,
        show ‖L z‖ = 1 by rw [L.norm_map]; exact mem_sphere_zero_iff_norm.1 hz,
        (hD z (sphere_subset_closedBall hz)).symm⟩
    · rintro ⟨⟨v, hvb⟩, hv, rfl⟩
      have hv' : L.symm v ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 ((L.symm.norm_map v).trans hv)
      refine ⟨_, hv', (hD _ (sphere_subset_closedBall hv')).trans ?_⟩
      simp only [L.apply_symm_apply]
  refine .inl ⟨D, ⟨hDc.continuousOn, fun z hz w hw h => ?_⟩, fun z hz => ?_, hDrim⟩
  · rw [hD z hz, hD w hw] at h
    exact L.injective (congrArg Subtype.val (hd.injective (Subtype.ext h)))
  · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · rw [hD z hz]
      refine ⟨Subtype.coe_prop _, fun hsu => ?_⟩
      have hb' : d ⟨L z, hLz z hz⟩ ∈ manifoldBoundary 2 P.rPlus := hRb.superset hsu
      exact hb' (hint ⟨⟨L z, hLz z hz⟩, show ‖L z‖ < 1 by rwa [L.norm_map], rfl⟩)
    · obtain ⟨w, hw, hwz⟩ := hDrim.subset (mem_image_of_mem D (mem_sphere_zero_iff_norm.2 h))
      exact hwz ▸ hb hw

/-- In a taut piece with sutures a circle of the edge off the sutures that bounds a disc in the
piece bounds one in the edge off the sutures. -/
theorem IsTaut.exists_disc_edge (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1)) (hm : MapsTo f (closedBall 0 1) P.side)
    (hi : InjOn f (sphere 0 1)) (hb : MapsTo f (sphere 0 1) (P.edge \ P.sutures)) :
    ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.edge \ P.sutures) ∧
      D '' sphere 0 1 = f '' sphere 0 1 := by
  obtain ⟨Q, hQt, hQh, hQs, hfQ⟩ : ∃ Q : Piece N, Q.IsTaut ∧ Q.height = P.height ∧
      (∀ y, Q.sign y = 0 ↔ P.sign y = 0) ∧ MapsTo f (sphere 0 1) (Q.rPlus \ Q.sutures) := by
    obtain ⟨R, hRt, hRh, hRs⟩ := hP.exists_reverse
    have hcs : IsPreconnected (f '' sphere (0 : ℂ) 1) :=
      ((isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).image f
        (hf.mono sphere_subset_closedBall)).isPreconnected
    rcases hcs.subset_or_subset (isOpen_lt continuous_const P.continuous_sign)
      (isOpen_lt P.continuous_sign continuous_const)
      (disjoint_left.2 fun y (h : 0 < P.sign y) (h' : P.sign y < 0) => lt_asymm h h')
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact (lt_trichotomy (P.sign (f z)) 0).elim .inr fun h =>
          h.elim (fun h => absurd ⟨(hb hz).1, h⟩ (hb hz).2) .inl) with h | h
    · exact ⟨P, hP, rfl, fun y => Iff.rfl, fun z hz =>
        ⟨⟨(hb hz).1, le_of_lt (show 0 < P.sign (f z) from h (mem_image_of_mem f hz))⟩, (hb hz).2⟩⟩
    · refine ⟨R, hRt, hRh, fun y => by rw [hRs]; exact neg_eq_zero, fun z hz => ⟨⟨?_, ?_⟩, fun hs =>
        (hb hz).2 ⟨(hb hz).1, by simpa [hRs] using hs.2⟩⟩⟩
      · show R.height (f z) = 0
        rw [hRh]
        exact (hb hz).1
      · rw [hRs]
        exact neg_nonneg.2 (le_of_lt (show P.sign (f z) < 0 from h (mem_image_of_mem f hz)))
  have hE : Q.edge = P.edge := by simp only [edge, hQh]
  have hS : Q.sutures = P.sutures := by simp only [sutures, hQh, hQs]
  obtain ⟨D, hD, hDm, hDrim⟩ | ⟨hR, -, -⟩ :=
    hQt.exists_disc_rPlus hN hf hi (show MapsTo f (closedBall 0 1) Q.side by
      simp only [side, hQh]; exact hm) hfQ
  · exact ⟨D, hD, fun z hz => ⟨hE ▸ (hDm hz).1.1, hS ▸ (hDm hz).2⟩, hDrim⟩
  -- the whole edge is no single part, as it has sutures
  exfalso
  obtain ⟨y, hy⟩ := hne
  obtain ⟨U, hU, S, hSE, -, hSneg, -, hcl⟩ := Q.exists_nhds_isPreconnected_part (a := -1) (by simp)
    (hS.symm ▸ hy)
  obtain ⟨w, hw⟩ : S.Nonempty := by
    have h := hcl y (mem_of_mem_nhds hU) ((hS.symm ▸ hy :).1) (by simp [(hS.symm ▸ hy :).2])
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at h
  linarith [(hR.superset (hSE hw)).2, hSneg w hw]

end Canon.Sutured.Piece

end

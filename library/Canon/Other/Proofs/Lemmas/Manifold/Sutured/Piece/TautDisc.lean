import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.DiscPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.ClosedPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautSpheres
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent

/-!
# Discs in the edge of a taut piece

A disc component of one part of the edge of a taut piece closes up with the other part to a
sphere, which is then the whole edge: both parts are discs and the sutures one circle. A circle in
a closed component of `R₊` that bounds a disc in the piece bounds one in the component, unless that
component is the whole edge and has Euler characteristic zero.

## Main results

* `Canon.Sutured.Piece.IsTaut.homeomorph_rPlus_of_disc`
* `Canon.Sutured.Piece.IsTaut.exists_disc_rPlus_of_disjoint`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- `R₊` of a taut piece is a disc when it is connected, with connected sutures and Euler
characteristic one. -/
private theorem nonempty_homeomorph_rPlus (hP : P.IsTaut) (hN : IsOrientableManifold 3 N)
    (hc : IsPreconnected P.rPlus) (hs : IsConnected P.sutures)
    (hχ : eulerCharacteristic P.rPlus = 1) : Nonempty (P.rPlus ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := P.exists_isCompetitor_part (a := -1) (by simp) (R := P.rPlus)
    (by ext; simp [rPlus]) hP.sphereFree_rPlus
  obtain ⟨y, hy⟩ := hs.nonempty
  have hyR : y ∈ P.rPlus := ⟨hy.1, hy.2.ge⟩
  have hor : IsOrientableManifold 2 ↥(P.side ∩ g ⁻¹' {0}) :=
    isOrientableManifold_levelPart hN P.isCompactSide hg.contMDiff isOpen_univ
      (Set.ext fun x => ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => h.2⟩)
      (P.isCompact_side.inter_right (isClosed_singleton.preimage hg.contMDiff.continuous))
      (fun x hx => hg.regular x hx.1 hx.2)
      (fun x hx h0 => surjective_mfderiv_swap_pair (hg.contMDiff.mdifferentiableAt (by simp))
        (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse x h0 hx.2))
      ⟨_, (e.symm ⟨y, hyR⟩).2⟩
  have hR := hor.of_homeomorph e
  have : CompactSpace P.rPlus := isCompact_iff_compactSpace.1 P.isCompact_rPlus
  have : ConnectedSpace P.rPlus := isConnected_iff_connectedSpace.1 ⟨⟨y, hyR⟩, hc⟩
  obtain ⟨k, b, hT, -, -⟩ := hR.exists_isSurfaceOfType ⟨y, hyR⟩
  have hB := (isTopologicalManifoldWithBoundary_rPlus P).2
  have hb : b = 1 := hT.eq_one_of_isPreconnected (by rw [hB]; exact ⟨⟨y, hyR⟩, hy⟩) (by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert hs.isPreconnected
    rw [hB]
    exact Set.ext fun z => ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
      fun hz => ⟨⟨z, hz.1, hz.2.ge⟩, hz, rfl⟩⟩)
  subst hb
  rw [(hT.hasEulerChar one_pos).eulerCharacteristic_eq] at hχ
  obtain rfl : k = 0 := by
    simp only [surfaceEulerChar] at hχ
    omega
  exact hT.nonempty_homeomorph_disc

/-- A taut piece with a disc component of `R₋` is a ball with one suture: its edge is connected and
both parts are discs. -/
theorem IsTaut.homeomorph_rPlus_of_disc (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) {x : N}
    (hx : x ∈ P.rMinus)
    (hD : Nonempty (connectedComponentIn P.rMinus x ≃ₜ closedBall (0 : ℂ) 1)) :
    IsConnected P.edge ∧ Nonempty (P.rPlus ≃ₜ closedBall (0 : ℂ) 1) ∧
      Nonempty (P.rMinus ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨d⟩ := hD
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_rMinus P
  have := hM.locallyPathConnectedSpace
  set D := connectedComponentIn P.rMinus x with hDdef
  have hsub : D ⊆ P.rMinus := connectedComponentIn_subset _ _
  have hrange : range (inclusion hsub) = connectedComponent (⟨x, hx⟩ : P.rMinus) := by
    rw [range_inclusion, hDdef, connectedComponentIn_eq_image hx]
    exact Subtype.val_injective.preimage_image _
  have hι : IsOpenEmbedding (inclusion hsub) :=
    ⟨IsEmbedding.inclusion hsub, hrange ▸ isOpen_connectedComponent⟩
  obtain ⟨f, hf, hi, himg, hrim⟩ := exists_map_of_homeomorph_disc d
  have hrim' : f '' sphere 0 1 = D ∩ P.sutures := by
    rw [hrim]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hι, hB] at hw
      exact ⟨w.2, hw⟩
    · rintro ⟨hy, hys⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hι, hB]
      exact hys
  have hfE : MapsTo f (closedBall 0 1) P.edge := fun z hz =>
    (hsub (himg.subset (mem_image_of_mem f hz))).1
  have hin : ∀ z ∈ ball (0 : ℂ) 1, 0 < -1 * P.sign (f z) := fun z hz => by
    have hzD := himg.subset (mem_image_of_mem f (ball_subset_closedBall hz))
    refine neg_one_mul (P.sign (f z)) ▸ neg_pos.2 ((hsub hzD).2.lt_of_ne fun h0 => ?_)
    obtain ⟨w, hw, hwz⟩ := hrim'.superset ⟨hzD, (hsub hzD).1, h0⟩
    rw [hi (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    exact absurd (mem_sphere_zero_iff_norm.1 hw) (mem_ball_zero_iff.1 hz).ne
  have hdc : IsCompact D := himg ▸ (isCompact_closedBall 0 1).image_of_continuousOn hf
  have hdp : IsPreconnected D := isPreconnected_connectedComponentIn
  have hnsD : SphereFree D := fun y hy => ⟨fun e => by
    refine isEmpty_sphere_homeomorph_closedBall.false (e.symm.trans
      ((Homeomorph.setCongr (hdp.connectedComponentIn hy)).trans (d.trans ?_)))
    exact Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w => by simp⟩
  have hRp : {y | P.height y = 0 ∧ -1 * P.sign y ≤ 0} = P.rPlus := by ext; simp [rPlus]
  have hU := hP.not_sphereFree_union_disc hN (by simp) hf hi hfE
    (fun z hz => (hrim'.subset (mem_image_of_mem f hz)).2) hin
    (hRp.symm ▸ hP.sphereFree_rPlus) (himg.symm ▸ hnsD)
  rw [hRp, himg] at hU
  simp only [SphereFree, not_forall, not_isEmpty_iff] at hU
  obtain ⟨y, -, ⟨e⟩⟩ := hU
  have hUE : P.rPlus ∪ D ⊆ P.edge := union_subset (fun _ h => h.1) fun _ h => (hsub h).1
  have heq := eq_edge_of_homeomorph_sphere hP.spheresBoundBalls
    ((connectedComponentIn_subset _ _).trans hUE) e
  have hcover : P.rPlus ∪ D = P.edge :=
    hUE.antisymm (heq ▸ connectedComponentIn_subset _ _)
  have hE : IsConnected P.edge := heq ▸
    ⟨⟨(e.symm ⟨EuclideanSpace.single 0 1, by simp⟩ : N), Subtype.coe_prop _⟩,
      isPreconnected_connectedComponentIn⟩
  have hsut : P.sutures ⊆ D := fun s hs => by
    obtain ⟨U, hU', S, hSE, -, hSpos, -, hScl⟩ :=
      P.exists_nhds_isPreconnected_part (a := -1) (by simp) hs
    have hSD : S ⊆ D := fun w hw => (hcover.superset (hSE hw)).resolve_left fun h => by
      linarith [hSpos w hw, h.2]
    exact hdc.isClosed.closure_subset_iff.2 hSD
      (hScl s (mem_of_mem_nhds hU') hs.1 (by rw [hs.2]; simp))
  have hRm : P.rMinus = D := Subset.antisymm (fun w hw =>
    (hcover.superset hw.1).elim (fun h => hsut ⟨hw.1, le_antisymm hw.2 h.2⟩) id) hsub
  have hsc : IsConnected P.sutures := by
    rw [← inter_eq_right.2 hsut, ← hrim']
    exact (isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).image
      f (hf.mono sphere_subset_closedBall)
  have hpre : IsPreconnected P.rPlus := by
    have : PreconnectedSpace P.edge := isPreconnected_iff_preconnectedSpace.1 hE.isPreconnected
    have hE' : Subtype.val '' (univ : Set P.edge) = P.edge := by simp
    have h := isPreconnected_of_isClosed_of_union_eq_univ
      (A := Subtype.val ⁻¹' P.rPlus) (B := (Subtype.val ⁻¹' D : Set P.edge))
      (P.isCompact_rPlus.isClosed.preimage continuous_subtype_val)
      (hdc.isClosed.preimage continuous_subtype_val)
      (eq_univ_of_forall fun w => hcover.superset w.2) (IsInducing.subtypeVal.isPreconnected_image.1
        (by
          rw [← hRm, ← preimage_inter, rPlus_inter_rMinus, Subtype.image_preimage_coe,
            inter_eq_right.2 fun w hw => hw.1]
          exact hsc.isPreconnected))
    have h' := h.image _ continuous_subtype_val.continuousOn
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 fun w hw => hw.1] at h'
  refine ⟨hE, nonempty_homeomorph_rPlus hP hN hpre hsc ?_,
    ⟨(Homeomorph.setCongr hRm).trans d⟩⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  rw [hP.balanced, hRm]
  exact (hasEulerChar_of_contractible.of_homeomorph d.symm).eulerCharacteristic_eq

/-- A circle in a closed component of `R₊` of a taut piece that bounds a disc in the piece bounds
one in that component, unless that component is the whole edge and has Euler characteristic zero. -/
theorem IsTaut.exists_disc_rPlus_of_disjoint (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (sphere 0 1))
    (hm : MapsTo f (closedBall 0 1) P.side) (hb : MapsTo f (sphere 0 1) (P.rPlus \ P.sutures))
    (hs : Disjoint (connectedComponentIn P.rPlus (f 1)) P.sutures) :
    (∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.rPlus \ P.sutures) ∧
        D '' sphere 0 1 = f '' sphere 0 1) ∨
      P.rPlus = P.edge ∧ IsConnected P.edge ∧ eulerCharacteristic P.edge = 0 := by
  have hx : f 1 ∈ P.rPlus := (hb (by simp)).1
  set C := connectedComponentIn P.rPlus (f 1)
  have hCR : C ⊆ P.rPlus := connectedComponentIn_subset _ _
  by_cases hE : C = P.edge
  · have hR : P.rPlus = P.edge := Subset.antisymm (fun y hy => hy.1) (hE ▸ hCR)
    have hc : IsConnected P.edge := hE ▸ isConnected_connectedComponentIn_iff.2 hx
    refine .inr ⟨hR, hc, ?_⟩
    have : IsEmpty ↥P.rMinus := (isEmpty_subtype _).2 fun y hy => disjoint_left.1 hs
      (hE.symm ▸ hy.1) ⟨hy.1, le_antisymm hy.2 (hCR (hE.symm ▸ hy.1)).2⟩
    rw [← hR, hP.balanced]
    exact hasEulerChar_of_isEmpty.eulerCharacteristic_eq
  have hrim : IsPreconnected (f '' sphere 0 1) :=
    ((isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).image f
      (hf.mono sphere_subset_closedBall)).isPreconnected
  obtain ⟨f', hf', hf'C, hf'e⟩ := hP.discsRetreat_of_closed_component hN hx hs hE f hf hm
    fun z hz => hrim.subset_connectedComponentIn (mem_image_of_mem f (by simp))
      (fun y hy => by obtain ⟨w, hw, rfl⟩ := hy; exact (hb hw).1) (mem_image_of_mem f hz)
  classical
  let F : ℂ → P.edge := fun z => if h : f' z ∈ P.edge then ⟨f' z, h⟩ else ⟨f 1, hx.1⟩
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : N) = f' z := fun z hz => by
    simp only [F, dif_pos (show f' z ∈ P.edge from (hCR (hf'C hz)).1)]
  have hFc : ContinuousOn F (closedBall 0 1) :=
    IsInducing.subtypeVal.continuousOn_iff.2 (hf'.congr hF)
  obtain ⟨G, hG, hGe⟩ := exists_isDiscMap_of_injOn_sphere P.hasPlaneCharts_edge hFc
    fun z hz w hw h => hi hz hw (by
      rw [← hf'e hz, ← hf'e hw, ← hF z (sphere_subset_closedBall hz),
        ← hF w (sphere_subset_closedBall hw), h])
  have hGrim : Subtype.val '' (G '' sphere 0 1) = f '' sphere 0 1 := by
    rw [hGe, image_image]
    exact image_congr fun z hz => (hF z (sphere_subset_closedBall hz)).trans (hf'e hz)
  have hGC : MapsTo (fun z => (G z : N)) (closedBall 0 1) C := by
    intro z hz
    have hpre : IsPreconnected ((fun z => (G z : N)) '' closedBall 0 1) :=
      (convex_closedBall _ _).isPreconnected.image _
        (continuous_subtype_val.comp_continuousOn hG.continuousOn)
    obtain ⟨w, hw, hw1⟩ : f 1 ∈ Subtype.val '' (G '' sphere 0 1) :=
      hGrim.superset (mem_image_of_mem f (by simp))
    obtain ⟨u, hu, rfl⟩ := hw
    have hcomp : connectedComponentIn P.edge (f 1) ⊆ C := (connectedComponentIn_edge_eq hx hs).le
    exact hcomp (hpre.subset_connectedComponentIn ⟨u, sphere_subset_closedBall hu, hw1⟩
      (by rintro _ ⟨v, -, rfl⟩; exact (G v).2) ⟨z, hz, rfl⟩)
  refine .inl ⟨fun z => (G z : N), ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
    fun v hv w hw h => hG.injOn hv hw (Subtype.ext h)⟩, fun z hz => ⟨hCR (hGC hz),
    fun h => disjoint_left.1 hs (hGC hz) h⟩, ?_⟩
  rw [← hGrim, image_image]

end Canon.Sutured.Piece

end

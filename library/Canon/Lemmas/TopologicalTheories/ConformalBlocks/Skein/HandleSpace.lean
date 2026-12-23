/-
The space of the handle of a glueing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleCover
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Manifold.Orientation.ModelChange
import Canon.Bordism.Ends

/-!
# The space of the handle of a glueing

With the charts and the orientation of its pieces, the cylinder over a surface with the two unit
discs of a glueing identified at the top is a bordism to the glued surface, and the map of the
cylinder onto it shows it as the space of the handle.

## Main definitions

* `FarTopology.ConformalBlocks.SeamDiscs.bordism`: the bordism.

## Main results

* `FarTopology.ConformalBlocks.exists_isHandleMap`: **every glueing has a handle.**
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open BordismB.BicollarCut (Collar collarDiffeo)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

namespace SeamDiscs

open HandlePieces

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} (K : SeamDiscs G)

/-- The identifications made by the pieces are smooth. -/
theorem hasContMDiffTransitions_cover :
    Manifold.HasContMDiffTransitions (𝓡∂ (2 + 1)) ∞ K.cover := fun _ _ h => by
  obtain ⟨φ, h1, h2, h3, -⟩ := K.exists_transition_cover h
  exact ⟨φ, h1, h2, h3⟩

/-- The charts of the space are those of the pieces. -/
instance : ChartedSpace (EuclideanHalfSpace (2 + 1)) K.Space :=
  K.isLocalHomeomorph_cover.chartedSpace K.surjective_cover

/-- The space is a smooth manifold with boundary. -/
instance : IsManifold (𝓡∂ (2 + 1)) ∞ K.Space :=
  Manifold.isManifold_chartedSpace _ _ K.hasContMDiffTransitions_cover

/-- The map of the pieces is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.cover :=
  Manifold.isLocalDiffeomorph_chartedSpace _ _ K.hasContMDiffTransitions_cover

/-- The orientation of the pieces descends to the space. -/
theorem exists_orientation :
    ∃ o : Manifold.Orientation (𝓡∂ (2 + 1)) K.Space,
      (pieceOrientation S S').Preserves o K.cover :=
  (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    (pieceOrientation S S') K.isLocalDiffeomorph_cover K.surjective_cover fun a b h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := K.exists_transition_cover h
      exact ⟨φ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩).exists

/-- The lower collar is a local diffeomorphism. -/
theorem regular_bottomMap (u : Collar S.surface) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.bottomMap u :=
  (isLocalDiffeomorphAt_comp_inl_iff (f := K.cover ∘ Sum.inl) (x := u)).2
    ((isLocalDiffeomorphAt_comp_inl_iff (f := K.cover) (x := Sum.inl u)).2
      (K.isLocalDiffeomorph_cover _))

/-- The upper collar is a local diffeomorphism. -/
theorem regular_topMap (v : Collar S'.surface) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.topMap v :=
  (isLocalDiffeomorphAt_comp_inr_iff (f := K.cover ∘ Sum.inl) (x := v)).2
    ((isLocalDiffeomorphAt_comp_inl_iff (f := K.cover) (x := Sum.inr v)).2
      (K.isLocalDiffeomorph_cover _))

/-- The collar of the bottom of the space. -/
def inMap (a : EuclideanHalfSpace 1 × S.surface.carrier) : K.Space :=
  K.bottomMap (collarDiffeo S.surface a)

/-- The collar of the top of the space. -/
def outMap (a : EuclideanHalfSpace 1 × S'.surface.carrier) : K.Space :=
  K.topMap (collarDiffeo S'.surface a)

/-- The collar of the bottom is a local diffeomorphism. -/
theorem regular_inMap (a : EuclideanHalfSpace 1 × S.surface.carrier) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K.inMap a :=
  IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo S.surface).isLocalDiffeomorph a)
    (K.regular_bottomMap _)

/-- The collar of the top is a local diffeomorphism. -/
theorem regular_outMap (a : EuclideanHalfSpace 1 × S'.surface.carrier) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K.outMap a :=
  IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo S'.surface).isLocalDiffeomorph a)
    (K.regular_topMap _)

/-- The boundary of the space consists of its two edges. -/
theorem boundary_eq :
    (𝓡∂ (2 + 1)).boundary K.Space =
      K.inMap '' {a | a.1.1 0 = 0} ∪ K.outMap '' {a | a.1.1 0 = 0} := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine Subset.antisymm (fun w hw => ?_) ?_
  · obtain ⟨a, rfl⟩ := K.surjective_cover w
    rcases K.edge_or_reads a with ha | ha
    · rcases a with (u | v) | w
      · refine Or.inl ⟨(collarDiffeo S.surface).symm u, fst_collarPush_eq_zero.1 ha, ?_⟩
        rw [inMap, Diffeomorph.apply_symm_apply]
        rfl
      · refine Or.inr ⟨(collarDiffeo S'.surface).symm v, fst_collarPush_eq_zero.1 ha, ?_⟩
        rw [outMap, Diffeomorph.apply_symm_apply]
        rfl
      · exact ha.elim
    · have hb : (𝓡∂ (2 + 1)).IsBoundaryPoint a :=
        ((K.isLocalDiffeomorph_cover a).isBoundaryPoint_iff hn).2 hw
      exfalso
      rcases ha with ⟨g, -, -, hd, -⟩ | ⟨g, -, -, hd, -⟩
      · exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          BoundarylessManifold.isInteriorPoint) ((hd.isBoundaryPoint_iff hn).1 hb)
      · exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          BoundarylessManifold.isInteriorPoint) ((hd.isBoundaryPoint_iff hn).1 hb)
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ((K.regular_inMap a).isBoundaryPoint_iff hn).1
        (Manifold.isBoundaryPoint_halfLine_prod ha)
    · exact ((K.regular_outMap a).isBoundaryPoint_iff hn).1
        (Manifold.isBoundaryPoint_halfLine_prod ha)

/-- The collar of the bottom preserves the orientation. -/
theorem preserves_inMap :
    (halfLine.prod S.surface.orientation).Preserves K.exists_orientation.choose K.inMap := by
  intro a
  exact Manifold.Orientation.PreservesAt.comp (g := K.bottomMap) (f := collarDiffeo S.surface)
    ((Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ (K.cover ∘ Sum.inl) _).2
      ((Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ K.cover _).2
        (K.exists_orientation.choose_spec _)))
    (Manifold.ModelChange.preserves_equiv _ _ _ a)
    ((K.regular_bottomMap _).mdifferentiableAt (by simp))
    (((collarDiffeo S.surface).contMDiff a).mdifferentiableAt (by simp))

/-- The collar of the top reverses the orientation. -/
theorem reverses_outMap :
    (halfLine.prod S'.surface.orientation).Reverses K.exists_orientation.choose K.outMap := by
  intro a
  exact Manifold.Orientation.PreservesAt.comp (g := K.topMap) (f := collarDiffeo S'.surface)
    (Manifold.Orientation.preservesAt_neg_left_iff.1
      ((Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ (K.cover ∘ Sum.inl) _).2
        ((Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ K.cover _).2
          (K.exists_orientation.choose_spec _))))
    (Manifold.ModelChange.preserves_equiv _ _ _ a)
    ((K.regular_topMap _).mdifferentiableAt (by simp))
    (((collarDiffeo S'.surface).contMDiff a).mdifferentiableAt (by simp))

/-- The space of the handle as a bordism to the glued surface. -/
def bordism : BordismB S.surface S'.surface where
  carrier := K.Space
  orientation := K.exists_orientation.choose
  inCollar := K.inMap
  outCollar := K.outMap
  isLocalDiffeomorph_inCollar := K.regular_inMap
  injective_inCollar := K.injective_bottomMap.comp (collarDiffeo S.surface).injective
  preserves_inCollar := K.preserves_inMap
  isLocalDiffeomorph_outCollar := K.regular_outMap
  injective_outCollar := K.injective_topMap.comp (collarDiffeo S'.surface).injective
  reverses_outCollar := K.reverses_outMap
  disjoint_range := by
    rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    exact K.bottomMap_ne_topMap _ _ h.symm
  boundary_eq := K.boundary_eq

/-- The map of the cylinder is regular below the top. -/
theorem regular_place {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : S.surface.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (uncurry K.place) (t, x) := by
  obtain ⟨u, hu⟩ := exists_slabVal_eq (v := (t, x)) ht
  rw [← hu]
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (regular_slabVal u)
    ((isLocalDiffeomorphAt_comp_inl_iff (f := K.cover ∘ Sum.inr) (x := u)).2
      ((isLocalDiffeomorphAt_comp_inr_iff (f := K.cover) (x := Sum.inl u)).2
        (K.isLocalDiffeomorph_cover _)))

/-- The coordinates about the arc are regular. -/
theorem regular_arc {v : ℝ × ℂ} (hv : v ∈ Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) ∞ K.arc v := by
  obtain ⟨u, hu⟩ := exists_tubeVal_eq hv
  have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ K.arc v := by
    rw [← hu]
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (regular_tubeVal u)
      ((isLocalDiffeomorphAt_comp_inr_iff (f := K.cover ∘ Sum.inr) (x := u)).2
        ((isLocalDiffeomorphAt_comp_inr_iff (f := K.cover) (x := Sum.inr u)).2
          (K.isLocalDiffeomorph_cover _)))
  exact IsLocalDiffeomorphAt.comp (g := K.arc) _ _
    (SeamDiscs.splitSpace.symm.isLocalDiffeomorph v) h

/-- In the first disc the edge of the top opens the puncture. -/
theorem top_zero_openDisc_P {y : S'.surface.carrier} (hy : y ∉ range G.seam) {z : ℂ}
    (hz : ‖z‖ < 2) (h : G.collapse y = K.P z) : K.top 0 y = K.place 1 (K.P (openDisc z)) := by
  rw [← K.coord_eq_of_collapse_P hy h, K.top_coord, slitValue, slitPoint,
    if_pos (norm_nonneg z), HandleSlit.side_zero_left, sub_zero, HandleSlit.width_zero_left,
    HandleSlit.topWidth_of_le (by rw [abs_norm]; exact hz.le), abs_norm, openDisc]
  congr 2
  rcases eq_or_ne z 0 with rfl | h0
  · exact absurd (G.bijOn_collapse.mapsTo hy) (by rw [h, K.P_zero]; simp)
  · conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]

/-- In the second disc the edge of the top opens the puncture. -/
theorem top_zero_openDisc_Q {y : S'.surface.carrier} (hy : y ∉ range G.seam) {z : ℂ}
    (hz : ‖z‖ < 2) (h : G.collapse y = K.Q z) : K.top 0 y = K.place 1 (K.Q (openDisc z)) := by
  rcases eq_or_ne z 0 with rfl | h0
  · exact absurd (G.bijOn_collapse.mapsTo hy) (by rw [h, K.Q_zero]; simp)
  rw [← K.coord_eq_of_collapse_Q hy h, K.top_coord, slitValue, slitPoint,
    if_neg (not_le.2 (show -‖z‖ < 0 from neg_neg_of_pos (norm_pos_iff.2 h0))),
    HandleSlit.side_zero_left, add_zero, HandleSlit.width_zero_left,
    HandleSlit.topWidth_of_le (by rw [abs_neg, abs_norm]; exact hz.le), abs_neg, abs_norm,
    openDisc]
  congr 2
  conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0), map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp

/-- **The map of the cylinder shows the space as that of the handle.** -/
theorem isHandleMap : IsHandleMap G K.bordism K.P K.Q K.place := by
  refine ⟨K.isGlueingDiscs, K.continuous_place.continuousOn, ?_, ?_, fun t ht x =>
    K.regular_place ht x, fun v hv => K.regular_arc hv, ?_, ?_, ?_⟩
  · intro w _
    obtain ⟨t, ht, x, hx⟩ := K.exists_place_eq w
    exact ⟨(t, x), ⟨ht, trivial⟩, hx⟩
  · intro t ht t' ht' x x'
    refine (K.place_eq_iff ht ht' x x').trans (or_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl (or_congr Iff.rfl ?_)))))
    exact and_comm
  · refine ⟨1 / 8, by norm_num, fun t ht x => ?_⟩
    show K.place t x = uncurry K.place (collarPush _ _ _)
    rw [collarPush_collarDiffeo ht.1 (by linarith [ht.2])]
    rfl
  · refine ⟨1 / 32, by norm_num, fun u hu y hy hfar => ?_⟩
    show uncurry K.top (collarPush _ _ _) = _
    rw [collarPush_collarDiffeo hu.1 (by linarith [hu.2])]
    exact K.top_of_far hu.1 (by linarith [hu.2]) hy hfar
  · intro y hy z hz _
    have he : K.bordism.outEnd y = K.top 0 y := by
      show uncurry K.top (collarPush _ _ _) = _
      rw [collarPush_collarDiffeo le_rfl (by norm_num)]
      rfl
    exact ⟨fun h => he.trans (K.top_zero_openDisc_P hy (mem_ball_zero_iff.1 hz) h),
      fun h => he.trans (K.top_zero_openDisc_Q hy (mem_ball_zero_iff.1 hz) h)⟩

end SeamDiscs

/-- **Every glueing has a handle.** -/
theorem exists_isHandleMap {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') :
    ∃ (W : BordismB S.surface S'.surface) (P Q : ℂ → S.surface.carrier)
      (j : ℝ → S.surface.carrier → W.carrier), IsHandleMap G W P Q j :=
  let ⟨K⟩ := nonempty_seamDiscs G
  ⟨K.bordism, K.P, K.Q, K.place, K.isHandleMap⟩

end FarTopology.ConformalBlocks

end

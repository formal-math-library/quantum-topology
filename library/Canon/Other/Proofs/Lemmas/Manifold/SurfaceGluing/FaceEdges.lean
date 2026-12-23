import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BandCoord
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FacePiece
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint

/-!
# The edges of the pieces over the faces

The lift of a closed face to its piece is injective. Two boundary points of a piece on one
boundary edge are on one edge, and a curve of a piece that, in a band, leaves the boundary along
the fibre of the band is transverse to the boundary.

## Main results

* `Canon.SurfaceGluing.injOn_lift_face`
* `Canon.SurfaceGluing.eq_of_sameBoundaryEdge`
* `Canon.SurfaceGluing.velocity_ne_zero_of_band`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

/-- A point of a chart of a surface with first coordinate zero is a boundary point. -/
lemma isBoundaryPoint_extChartAt_symm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] {x : M}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ (extChartAt (𝓡∂ 2) x).target) (h0 : w 0 = 0) :
    (𝓡∂ 2).IsBoundaryPoint ((extChartAt (𝓡∂ 2) x).symm w) := by
  have hmem : (extChartAt (𝓡∂ 2) x).symm w ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    extChartAt_source (𝓡∂ 2) x ▸ (extChartAt (𝓡∂ 2) x).map_target hw
  rw [ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x)
    hmem]
  show extChartAt (𝓡∂ 2) x ((extChartAt (𝓡∂ 2) x).symm w) ∈ frontier (extChartAt (𝓡∂ 2) x).target
  rw [(extChartAt (𝓡∂ 2) x).right_inv hw]
  refine ⟨subset_closure hw, fun hi => ?_⟩
  have hr := interior_mono (extChartAt_target_subset_range x) hi
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hr
  exact (show (0 : ℝ) < w 0 from hr).ne' h0

namespace SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  (hG : G.IsCompatible T Tp π)

/-- The lift of a closed face to a piece that carries different sides to different edges is
injective. -/
theorem injOn_lift_face {k : Fin G.numPieces} {f : Fin T.numFaces}
    {ψ : EuclideanSpace ℝ (Fin 2) → (G.piece k).punctured} {E : Fin 3 → Fin (Tp k).numEdges}
    (hψ : ∀ z ∈ truncatedTriangle, (G.proj k (ψ z) : S.carrier) = T.face f z) (hE : Injective E)
    (hside : ∀ m, ∀ z ∈ stdTriangleSide m,
      (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge (E m)).inner) :
    InjOn ψ truncatedTriangle := by
  intro z hz w hw e
  have e' : T.face f z = T.face f w := by rw [← hψ z hz, e, hψ w hw]
  rcases mem_stdTriangle_cases hz.1 with hzi | ⟨m, hm⟩ | ⟨m, hm⟩
  · exact (T.eq_of_face_eq_interior hw.1 hzi e'.symm).2.symm
  · rcases mem_stdTriangle_cases hw.1 with hwi | ⟨n, hn⟩ | ⟨n, hn⟩
    · exact (T.eq_of_face_eq_interior hz.1 hwi e').2
    · obtain rfl : m = n := hE (by
        by_contra hne
        exact ((Tp k).edge_disjoint hne).notMem_of_mem_left
          (congrArg Subtype.val e ▸ hside m z hm) (hside n w hn))
      exact (T.face_side f m).injOn hm hn e'
    · exact absurd ⟨n, hn.symm⟩ hw.2
  · exact absurd ⟨m, hm.symm⟩ hz.2

omit T π in
/-- A boundary point of a piece is on one of its edges. -/
lemma exists_edge_of_isBoundaryPoint {k : Fin G.numPieces} {z : (G.piece k).punctured}
    (hz : (𝓡∂ 2).IsBoundaryPoint z) : ∃ e, (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
  rcases exists_edge_or_offCut (Tp := Tp) k z with h | ⟨-, f, v, hv, hvz⟩
  · exact h
  · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz)
      ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (hvz ▸ (Tp k).face_mem_interior f hv))

omit T π in
/-- Points of one boundary edge of a piece are on one edge. -/
theorem eq_of_sameBoundaryEdge {k : Fin G.numPieces} {x y : (G.piece k).punctured}
    (h : Skein.SameBoundaryEdge x y) {a b : Fin (Tp k).numEdges}
    (hx : (x : (G.piece k).carrier) ∈ ((Tp k).edge a).inner)
    (hy : (y : (G.piece k).carrier) ∈ ((Tp k).edge b).inner) : a = b := by
  set C := connectedComponentIn ((𝓡∂ 2).boundary (G.piece k).punctured) x
  have hxC : x ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)
  have hcl : ∀ e, IsClosed (Subtype.val ⁻¹' ((Tp k).edge e).image : Set (G.piece k).punctured) :=
    fun e => (isCompact_Icc.image_of_continuousOn ((Tp k).edge e).continuousOn).isClosed.preimage
      continuous_subtype_val
  have hin : ∀ (e) (z : (G.piece k).punctured), (z : (G.piece k).carrier) ∈ ((Tp k).edge e).image →
      (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
    rintro e z ⟨t, ht, htz⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact absurd (htz ▸ ((Tp k).edge e).zero_mem) z.2
    · exact absurd (htz ▸ ((Tp k).edge e).one_mem) z.2
    · exact ⟨t, h, htz⟩
  have himg : ∀ {e} {z : (G.piece k).carrier}, z ∈ ((Tp k).edge e).inner →
      z ∈ ((Tp k).edge e).image := fun ⟨t, ht, htz⟩ => ⟨t, Ioo_subset_Icc_self ht, htz⟩
  by_contra hab
  obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (Subtype.val ⁻¹' ((Tp k).edge a).image)
    (⋃ j ∈ ({a}ᶜ : Set _), Subtype.val ⁻¹' ((Tp k).edge j).image) (hcl a)
    ((toFinite _).isClosed_biUnion fun j _ => hcl j)
    (fun w hw => by
      obtain ⟨e, he⟩ := exists_edge_of_isBoundaryPoint (Tp := Tp) (z := w)
        (connectedComponentIn_subset ((𝓡∂ 2).boundary (G.piece k).punctured) x hw)
      by_cases hea : e = a
      · exact .inl (hea ▸ himg he)
      · exact .inr (mem_biUnion hea (himg he)))
    ⟨x, hxC, himg hx⟩ ⟨y, h, mem_biUnion (Ne.symm hab) (himg hy)⟩
  obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hw2
  exact ((Tp k).edge_disjoint hj).notMem_of_mem_left (hin j w hwj) (hin a w hw1)

include hG in
/-- A curve of a piece that starts or ends on the boundary where, in a band, it runs along the
fibre is transverse to the boundary there. -/
theorem velocity_ne_zero_of_band {k : Fin G.numPieces} {p : Fin T.numFaces × Fin 3}
    (B : T.SideBand p) {g : ℝ → (G.piece k).punctured} {t : ℝ}
    (htI : t ∈ Icc (0 : ℝ) 1) (hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) t)
    (hb : (𝓡∂ 2).IsBoundaryPoint (g t)) {s c : ℝ} (hc : c ≠ 0)
    (ht : (G.proj k (g t) : S.carrier) = B.toFun (s, 0))
    (he : ∀ᶠ u in 𝓝[Icc 0 1] t, (G.proj k (g u) : S.carrier) = B.toFun (s, c * (u - t))) :
    Skein.shadowVelocity g t 0 ≠ 0 := by
  set D : Set ℝ := Icc 0 1
  have hD : UniqueDiffWithinAt ℝ D t := uniqueDiffOn_Icc zero_lt_one t htI
  set x := g t
  set χ := extChartAt (𝓡∂ 2) x
  set v : EuclideanSpace ℝ (Fin 2) := Skein.shadowVelocity g t
  -- the height above the middle line of the band, read in the chart
  set τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => (B.coord (G.proj k (χ.symm w))).2 with hτ
  have hτs : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) τ (range (𝓡∂ 2))
      (χ x) := by
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞
        (fun z : (G.piece k).punctured => (B.coord (G.proj k z)).2) x :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.contMDiffAt).comp x
        ((B.contMDiffAt_coord (ht ▸ mem_range_self (s, (0 : ℝ)))).comp x
          (contMDiff_subtype_val.contMDiffAt.comp x (G.proj_contMDiff k).contMDiffAt))
    have h2 := (contMDiffAt_iff.1 h1).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h2
    exact (h2.differentiableWithinAt (by simp)).mdifferentiableWithinAt
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivWithinAt τ L (range (𝓡∂ 2)) (χ x) :=
    ⟨_, (mdifferentiableWithinAt_iff_differentiableWithinAt.1 hτs).hasFDerivWithinAt⟩
  have hgd : HasDerivWithinAt (χ ∘ g) v D t := by
    have h := hg.hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, preimage_id,
      inter_univ, id_eq] at h
    obtain ⟨M, hM⟩ : ∃ M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
        M = mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g D t := ⟨_, rfl⟩
    have h' : HasFDerivWithinAt (χ ∘ g) M D t := hM ▸ h
    have h'' := h'.hasDerivWithinAt
    rwa [show M 1 = v by rw [hM]; rfl] at h''
  -- along the curve the height is linear
  have hcurve : L v = c := by
    have h1 : HasDerivWithinAt (fun u => τ (χ (g u))) (L v) D t :=
      hL.comp_hasDerivWithinAt_of_eq t hgd (fun u _ => by
        simp only [Function.comp_apply, χ, extChartAt_coe]
        exact mem_range_self _) rfl
    refine hD.eq_deriv _ h1
      ((((hasDerivWithinAt_id t D).sub_const t).const_mul c).congr_of_eventuallyEq
      ?_ ?_ |>.congr_deriv (mul_one c))
    · filter_upwards [he, hg.continuousWithinAt.eventually
        ((isOpen_extChartAt_source (I := 𝓡∂ 2) x).mem_nhds
          (mem_extChartAt_source (I := 𝓡∂ 2) x))] with u hu hu'
      simp [τ, χ.left_inv hu', hu]
    · simp only [τ]
      rw [χ.left_inv (mem_extChartAt_source x), ht]
      simp
  intro hv0
  -- along the boundary it vanishes
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => χ x + θ • v with hℓ
  have hx0 : (χ x) 0 = 0 := by
    have := hb
    rw [ModelWithCorners.IsBoundaryPoint, frontier_range_modelWithCornersEuclideanHalfSpace] at this
    exact this.symm
  have hℓ0 : ∀ θ, ℓ θ 0 = 0 := fun θ => by simp [ℓ, hx0, hv0]
  have hℓm : ∀ θ, ℓ θ ∈ range (𝓡∂ 2) := fun θ => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (hℓ0 θ).ge
  have hline : HasDerivAt (fun θ => τ (ℓ θ)) (L v) 0 := by
    have hd : HasDerivAt ℓ v 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (χ x)
    exact hL.comp_hasDerivAt_of_eq 0 hd (Eventually.of_forall hℓm) (by simp [ℓ])
  have hzero : (fun θ => τ (ℓ θ)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hlc : Tendsto ℓ (𝓝 0) (𝓝[range (𝓡∂ 2)] (χ x)) := tendsto_nhdsWithin_iff.2
      ⟨(by fun_prop : Continuous ℓ).tendsto' 0 _ (by simp [ℓ]), Eventually.of_forall hℓm⟩
    have hsrc : ∀ᶠ θ in 𝓝 0, ℓ θ ∈ χ.target :=
      hlc.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x)
    have hsym : Tendsto χ.symm (𝓝 (χ x)) (𝓝 x) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) x).tendsto
      rwa [extChartAt_to_inv] at h
    have hrange : ∀ᶠ θ in 𝓝 0, (G.proj k (χ.symm (ℓ θ)) : S.carrier) ∈ range B.toFun := by
      have hc' : Tendsto (fun θ => χ.symm (ℓ θ)) (𝓝 0) (𝓝 x) :=
        hsym.comp (hlc.mono_right nhdsWithin_le_nhds)
      have hU : IsOpen ((fun z : (G.piece k).punctured => (G.proj k z : S.carrier)) ⁻¹'
          range B.toFun) :=
        B.isOpenEmbedding.isOpen_range.preimage
          (continuous_subtype_val.comp (G.proj_contMDiff k).continuous)
      exact hc'.eventually_mem (hU.mem_nhds ⟨(s, 0), ht.symm⟩)
    filter_upwards [hsrc, hrange] with θ hθ hθ'
    have hbd : (𝓡∂ 2).IsBoundaryPoint (χ.symm (ℓ θ)) :=
      isBoundaryPoint_extChartAt_symm hθ (hℓ0 θ)
    obtain ⟨e, he⟩ := exists_edge_of_isBoundaryPoint (Tp := Tp) hbd
    have hp := proj_mem_inner hG he
    obtain ⟨w, hw⟩ := hθ'
    rw [← hw] at hp
    rw [B.eq_of_mem_inner hp] at hp
    simp [τ, ← hw, (B.mem_inner_iff w).1 hp]
  exact hc (hcurve.symm.trans
    (hline.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)))

end SurfaceGluing

end Canon

end

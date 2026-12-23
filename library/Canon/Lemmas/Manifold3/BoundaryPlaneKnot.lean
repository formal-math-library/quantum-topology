/-
An embedded circle in a 3-manifold with boundary whose complement is a cusped hyperbolic manifold
with a boundary plane.
-/
import Canon.Lemmas.Knot.CuspFilling
import Canon.Lemmas.Manifold3.HorotorusDouble

/-!
# An embedded circle whose complement is a hyperbolic manifold with a boundary plane

Let `X` be a complete hyperbolic 3-manifold with two disjoint cusps. Attaching a boundary plane
inside the first cusp, as in `Manifold3.exists_boundary_plane`, gives a connected Hausdorff space
`M` with boundary a plane, with interior `X` and with no Seifert fibration. The second cusp is a
closed end `S¹ × S¹ × [1, ∞)` of `M`; closing it by a circle, as in `Knot.EndFilling.Filling`,
gives a Hausdorff 3-manifold with boundary `N`, modelled on the closed half-space, in which the
circle is embedded as a closed subset with complement `M`.

## Main statements

* `Manifold3.halfSpaceChart`: a chart of `ℂ × ℝ` in the closed half-space.
* `Manifold3.chartedSpaceGluedHalfSpace`, `Manifold3.weaklyLocallyCompactSpace_glued_halfSpace`:
  a cusped hyperbolic manifold with a boundary plane is a locally compact manifold with boundary.
* `Manifold3.exists_circle_compl_boundary_plane`: the embedded circle with complement `M`.
* `Hyperbolic.Picard.exists_circle_compl_boundary_plane`: the case of the orbit space of
  the congruence subgroup of level `2 + i` of the Picard group.
-/

open Set Topology Function Matrix
open scoped Manifold

noncomputable section

namespace Manifold3

universe u

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A chart of `ℂ × ℝ` in the closed half-space `{x ∈ ℝ³ | 0 ≤ x₀}`, defined at the points
`(x + iy, s)` with `-2 < x`: such a point goes to `(x + 2, y, s)`. -/
def halfSpaceChart : OpenPartialHomeomorph (ℂ × ℝ) (EuclideanHalfSpace 3) where
  toFun p := ⟨WithLp.toLp 2 ![max (p.1.re + 2) 0, p.1.im, p.2], le_max_right _ _⟩
  invFun x := (⟨x.1 0 - 2, x.1 1⟩, x.1 2)
  source := {p | -2 < p.1.re}
  target := {x | 0 < x.1 0}
  map_source' p hp := by
    have hp' : -2 < p.1.re := hp
    show 0 < max (p.1.re + 2) 0
    exact lt_max_of_lt_left (by linarith)
  map_target' x hx := by
    have hx' : 0 < x.1 0 := hx
    show -2 < x.1 0 - 2
    linarith
  left_inv' p hp := by
    have hp' : -2 < p.1.re := hp
    refine Prod.ext (Complex.ext ?_ rfl) rfl
    show max (p.1.re + 2) 0 - 2 = p.1.re
    rw [max_eq_left (by linarith)]
    ring
  right_inv' x hx := by
    have hx' : 0 < x.1 0 := hx
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · show max (x.1 0 - 2 + 2) 0 = x.1 0
      rw [sub_add_cancel, max_eq_left hx'.le]
    · rfl
    · rfl
  open_source := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((Complex.continuous_re.comp continuous_fst).add continuous_const).max
        continuous_const
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    have h : (fun x : EuclideanHalfSpace 3 => ((⟨x.1 0 - 2, x.1 1⟩ : ℂ), x.1 2)) =
        fun x => (((x.1 0 - 2 : ℝ) : ℂ) + (x.1 1 : ℂ) * Complex.I, x.1 2) := by
      funext x
      refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp
    rw [h]
    fun_prop

/-- The chart of `ℂ × ℝ` in the closed half-space is defined on the product of the open unit
disc and the line, which contains the image of the charts near the core of a filling. -/
theorem coreChartTarget_subset_source_halfSpaceChart :
    Knot.EndFilling.Filling.coreChartTarget ⊆ halfSpaceChart.source := by
  intro p hp
  have h1 : |p.1.re| ≤ ‖p.1‖ := Complex.abs_re_le_norm p.1
  have h2 : ‖p.1‖ < 1 := hp.1
  show -2 < p.1.re
  linarith [neg_abs_le p.1.re]

section Glued

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)
  {G : Circle × Circle × Ici (1 : ℝ) → X}

include S in
/-- Every point of a cusped hyperbolic manifold with a boundary plane lies in the domain of a
chart with values in the closed half-space: a point of the hyperbolic manifold has a
neighbourhood that is evenly covered by hyperbolic 3-space, and the upper half-space is an open
subset of the closed half-space; the points of the plane lie in the closed half-space that was
glued in. -/
theorem exists_chart_glued_halfSpace (hG : IsClosedEmbedding G)
    (m : GluedSpace (cuspChart G) toHalfSpace) :
    ∃ e : OpenPartialHomeomorph (GluedSpace (cuspChart G) toHalfSpace) (EuclideanHalfSpace 3),
      m ∈ e.source := by
  have ha := isOpenEmbedding_cuspChart S hG
  have hb := isOpenEmbedding_toHalfSpace
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have : Nonempty X := ⟨G (1, 1, ⟨1, mem_Ici.2 le_rfl⟩)⟩
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have : Nonempty (EuclideanHalfSpace 3) := ⟨toHalfSpace (UpperHalfSpace.mk 0 1 one_pos)⟩
  rcases GluedSpace.exists_inl_or_inr m with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨e, hpe, he⟩ := S.proj_isCoveringMap.isLocalHomeomorph p
    refine ⟨(hinl.toOpenPartialHomeomorph _).symm.trans
      (e.symm.trans (hb.toOpenPartialHomeomorph toHalfSpace)), ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨mem_range_self _, ?_⟩
    rw [mem_preimage, hinl.toOpenPartialHomeomorph_left_inv,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source]
    refine ⟨?_, mem_univ _⟩
    rw [he]
    exact e.map_source hpe
  · refine ⟨(hinr.toOpenPartialHomeomorph _).symm, ?_⟩
    rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self q

/-- A cusped hyperbolic manifold with a boundary plane as a manifold with boundary, modelled on
the closed half-space: a chart is chosen at every point. -/
abbrev chartedSpaceGluedHalfSpace (hG : IsClosedEmbedding G) :
    ChartedSpace (EuclideanHalfSpace 3) (GluedSpace (cuspChart G) toHalfSpace) where
  atlas := range fun m => Classical.choose (exists_chart_glued_halfSpace S hG m)
  chartAt m := Classical.choose (exists_chart_glued_halfSpace S hG m)
  mem_chart_source m := Classical.choose_spec (exists_chart_glued_halfSpace S hG m)
  chart_mem_atlas m := mem_range_self m

include S in
/-- A cusped hyperbolic manifold with a boundary plane is locally compact. -/
theorem weaklyLocallyCompactSpace_glued_halfSpace (hG : IsClosedEmbedding G) :
    WeaklyLocallyCompactSpace (GluedSpace (cuspChart G) toHalfSpace) := by
  have ha := isOpenEmbedding_cuspChart S hG
  have hb := isOpenEmbedding_toHalfSpace
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have := S.weaklyLocallyCompactSpace
  have : LocallyCompactSpace (EuclideanHalfSpace 3) :=
    (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin 3)).continuous).isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine ⟨fun m => ?_⟩
  rcases GluedSpace.exists_inl_or_inr m with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    exact ⟨_, hK.image hinl.continuous, hinl.isOpenMap.image_mem_nhds hKx⟩
  · obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q
    exact ⟨_, hK.image hinr.continuous, hinr.isOpenMap.image_mem_nhds hKq⟩

/-- An embedded circle whose complement is a cusped hyperbolic manifold with a boundary plane.
Let `X` be a complete hyperbolic 3-manifold with two disjoint cusps. There are a Hausdorff
3-manifold with boundary `N`, modelled on the closed half-space, and a circle `c` embedded in `N`
as a closed subset whose complement is connected, has a plane as its boundary and the manifold
`X` as the complement of its boundary, and admits no Seifert fibration: the complement is `X`
with a boundary plane attached inside the first cusp, `N` is this space with the second cusp
closed by a circle, and `c` is this circle. -/
theorem exists_circle_compl_boundary_plane [T2Space X]
    {g : SpecialLinearGroup (Fin 2) ℂ} (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (c : Circle → N), IsClosedEmbedding c ∧
      ConnectedSpace ↥(range c)ᶜ ∧ Nonempty (↥(TopManifold.boundary 3 ↥(range c)ᶜ) ≃ₜ ℂ) ∧
      Nonempty (X ≃ₜ ↥(TopManifold.boundary 3 ↥(range c)ᶜ)ᶜ) ∧
      IsEmpty (SeifertFibration ↥(range c)ᶜ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_boundary_glued_cuspChart S hG
  obtain ⟨e'⟩ := nonempty_homeomorph_compl_boundary_glued_cuspChart S hG
  have : ConnectedSpace X := S.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have hconn : ConnectedSpace (GluedSpace (cuspChart G) toHalfSpace) :=
    GluedSpace.connectedSpace_of_nonempty
  have hT2 : T2Space (GluedSpace (cuspChart G) toHalfSpace) :=
    t2Space_glued_halfSpace (isOpenEmbedding_cuspChart S hG)
      (exists_nhds_forall_cuspChart_notMem hG)
  have hwlc := weaklyLocallyCompactSpace_glued_halfSpace S hG
  let _ := chartedSpaceGluedHalfSpace S hG
  obtain ⟨E, hE, hopen, -⟩ := exists_closedEnd_glued_halfSpace S hG hg hdisj
  have hE' : IsClosedEmbedding fun q : Circle × Circle × Ici (1 : ℝ) =>
      E ((q.1, q.2.1), q.2.2) :=
    hE.comp (Homeomorph.prodAssoc Circle Circle (Ici (1 : ℝ))).symm.isClosedEmbedding
  have hopen' : IsOpen ((fun q : Circle × Circle × Ici (1 : ℝ) => E ((q.1, q.2.1), q.2.2)) ''
      {q | 1 < (q.2.2 : ℝ)}) := by
    have h : (fun q : Circle × Circle × Ici (1 : ℝ) => E ((q.1, q.2.1), q.2.2)) ''
        {q | 1 < (q.2.2 : ℝ)} = E '' {q | 1 < (q.2 : ℝ)} := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, hq, rfl⟩
      · rintro ⟨⟨⟨u, v⟩, t⟩, hq, rfl⟩
        exact ⟨(u, v, t), hq, rfl⟩
    rw [h]
    exact hopen
  obtain ⟨N, tN, cN, hN, c, hc, ⟨f⟩⟩ :=
    Knot.EndFilling.exists_circle_compl_range_homeomorph_of_model
      halfSpaceChart coreChartTarget_subset_source_halfSpaceChart hE' hopen'
  have e₁ : ↥(TopManifold.boundary 3 ↥(range c)ᶜ) ≃ₜ ℂ :=
    ((f.image _).trans (Homeomorph.setCongr (TopManifold.image_boundary f))).trans e
  have e₂ : X ≃ₜ ↥(TopManifold.boundary 3 ↥(range c)ᶜ)ᶜ :=
    e'.trans ((f.image _).trans (Homeomorph.setCongr
      (by rw [image_compl_eq f.bijective, TopManifold.image_boundary f]))).symm
  exact ⟨N, tN, cN, hN, c, hc, f.symm.surjective.connectedSpace f.symm.continuous, ⟨e₁⟩, ⟨e₂⟩,
    isEmpty_seifertFibration_of_homeomorph_boundary e₁⟩

end Glued

end Manifold3

namespace Hyperbolic.Picard

/-- An embedded circle whose complement has a hyperbolic interior of finite volume. There are a
Hausdorff 3-manifold with boundary `N`, modelled on the closed half-space, and a circle `c`
embedded in `N` as a closed subset whose complement is connected, has a plane as its boundary and
the orbit space of the congruence subgroup of level `2 + i` of the Picard group as the complement
of its boundary, and admits no Seifert fibration. -/
theorem exists_circle_compl_boundary_plane :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (c : Circle → N), IsClosedEmbedding c ∧
      ConnectedSpace ↥(range c)ᶜ ∧ Nonempty (↥(TopManifold.boundary 3 ↥(range c)ᶜ) ≃ₜ ℂ) ∧
      Nonempty (MulAction.orbitRel.Quotient isomGamma UpperHalfSpace ≃ₜ
        ↥(TopManifold.boundary 3 ↥(range c)ᶜ)ᶜ) ∧
      IsEmpty (Manifold3.SeifertFibration ↥(range c)ᶜ) := by
  have := t2Space_quotient
  obtain ⟨G, g, hG, hg, hdisj⟩ := exists_isClosedEmbedding_isCuspHoroball_disjoint
  exact Manifold3.exists_circle_compl_boundary_plane picardModel hG hg hdisj

end Hyperbolic.Picard

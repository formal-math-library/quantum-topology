/-
A ribbon graph in an oriented 3-manifold and a coordinate cube lie in one chart of space.
-/
import Canon.DefectTQFT.Proofs.GraphDrawing.SpaceMap
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.CubeRelation
import Canon.Lemmas.Manifold.ClosedModel
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.InverseOn
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.Skein.RibbonSkein.Space

/-!
# A ribbon graph and a cube in one chart

A ribbon graph in an oriented 3-manifold lies in a chart of space, and so does an oriented
coordinate cube.  Here is one chart that contains both, when each coupon of the graph lies in the
cube or misses it.  In a closed manifold the cube is squeezed off the spines of the components and
the graph is moved off them outside the cube; what is left of the manifold embeds in space.  In
general the graph and the cube lie in an open part of a closed manifold.

## Main results

* `RibbonSkein.exists_isSpaceChart_cube`: the chart.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open LatticeConjectures.Skein LatticeConjectures.Removal
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In a closed oriented 3-manifold a ribbon graph and a cube have together a neighbourhood that
embeds in space, when each coupon of the graph lies in the cube or misses it. -/
theorem exists_isRegionEmbedding_cube {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {o : Manifold.Orientation (𝓡 3) X} (T : InManifold C o) {β : ℝ × ℝ × ℝ → X}
    (hβ : IsOrientedCube o β)
    (hsq : ∀ w ∈ T.coupons, range w.1 ⊆ β '' Icc 0 1 ∨ Disjoint (range w.1) (β '' Icc 0 1)) :
    ∃ D N, IsRegionEmbedding o (Manifold.Orientation.euclidean 3) D N ∧
      T.support ∪ β '' Icc 0 1 ⊆ N := by
  obtain ⟨N, D, hN, hsub, hD, hinj, hpos⟩ := DefectTQFT.GraphDrawing.exists_spaceMap_of_avoids
    o.toOther (T.isCompact_support.union (isCompact_Icc.image hβ.1.continuous))
    fun {κ} _ {k} hk {K} hK hKk => by
      have hK' : IsOpen (univ \ K) := isOpen_univ.sdiff hK
      obtain ⟨Φ, hΦ, hΦβ⟩ := exists_isPush_squeeze isOpen_univ hK' hk hKk hβ (subset_univ _)
      have him := (T.carries_mapDiffeomorph Φ hΦ.preserves).isImage
      obtain ⟨Ψ, hΨ, hoff⟩ := exists_isPush_moveOff (T := T.mapDiffeomorph Φ hΦ.preserves)
        isOpen_univ hK' hk hKk (subset_univ _)
        ((isCompact_Icc.image (Φ.continuous.comp hβ.1.continuous)).isClosed)
        (disjoint_left.2 fun x hx => (hΦβ hx).2) fun w hw => by
          rw [him.2] at hw
          obtain ⟨w, hw, rfl⟩ := hw
          rw [range_comp, image_comp]
          exact (hsq w hw).imp (fun h => image_mono h) fun h =>
            (disjoint_image_iff Φ.injective).2 h
      have hΨβ : ∀ x ∈ (⇑Φ ∘ β) '' Icc 0 1, Ψ x = x := fun x hx =>
        hΨ.eq_of_notMem fun h => h.2 hx
      obtain ⟨φ, h1, h2, -, h0, h3, B, hB, hBu, hfix⟩ :=
        hΦ.trans (hΨ.mono (subset_univ _))
      refine ⟨_, ⟨φ, h1, h2, h0, rfl, B, hB, hBu, hfix⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨x, hx, rfl⟩ hxK
      rw [h3] at hxK
      rcases hx with hx | ⟨p, hp, rfl⟩
      · refine (hoff (Φ x) ?_).2 hxK
        rw [InManifold.mapDiffeomorph_support]
        exact mem_image_of_mem _ hx
      · refine (hΦβ (mem_image_of_mem _ hp)).2 ?_
        rwa [← hΨβ _ (mem_image_of_mem _ hp)]
  refine ⟨D, N, ⟨hN, hD, hinj, fun x hx => ?_⟩, hsub⟩
  refine (Manifold.Orientation.preservesAt_iff_other o _ D x).2 ?_
  show Canon.PreservesOrientation _ _ ((Manifold.Orientation.euclidean 3).toOther.orient (D x))
  rw [Manifold.Orientation.toOther_euclidean]
  exact hpos x hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The domain of a chart of space is an open submanifold of Euclidean space. -/
theorem exists_opens_of_isSpaceChart [FiniteDimensional ℝ E] {ψ : ℝ × ℝ × ℝ → M}
    {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N) :
    ∃ (A : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (f : A → M),
      IsLocalDiffeomorph (𝓡 3) I ∞ f ∧ Injective f ∧
        ((Manifold.Orientation.euclidean 3).restrictOpens A).Preserves o f ∧ range f = ψ '' N := by
  have hc := Skein.coords3_ofCoords3
  have hc' : ∀ x, Skein.ofCoords3 (Knot.coords3 x) = x := fun x => Knot.coords3_injective (hc _)
  have hs := preserves_ofCoords3.isLocalDiffeomorph Skein.ofCoords3.contMDiff
  have hev : ∀ p, ψ ∘ Knot.coords3 ∘ Skein.ofCoords3 =ᶠ[𝓝 p] ψ := fun p =>
    .of_forall fun q => congrArg ψ (hc q)
  have hd : ∀ x, Knot.coords3 x ∈ N → IsLocalDiffeomorphAt (𝓡 3) I ∞ (ψ ∘ Knot.coords3) x :=
    fun x hx => by
      have h := (hψ.preservesAt _ hx).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hψ.isOpen.mem_nhds hx) fun y hy =>
          hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hy))
      have h' := Manifold.isLocalDiffeomorphAt_of_comp_right (ψ := ψ ∘ Knot.coords3) (hs _)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h (hev _).symm)
      rwa [hc'] at h'
  let A : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Knot.coords3 ⁻¹' N, hψ.isOpen.preimage Knot.coords3.continuous⟩
  refine ⟨A, fun x => ψ (Knot.coords3 x), fun x =>
    (Manifold.isLocalDiffeomorph_subtype_val A x).comp I M (hd x x.2), fun x y e =>
      Subtype.ext (Knot.coords3_injective (hψ.injOn x.2 y.2 e)), fun x => ?_, ?_⟩
  · have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := ψ ∘ Knot.coords3)
      (preserves_ofCoords3 (Knot.coords3 x)) ((hψ.preservesAt _ x.2).congr_of_eventuallyEq
        (hev _).symm) ((hd _ (by rw [hc']; exact x.2)).mdifferentiableAt (by simp))
      ((hs _).mdifferentiableAt (by simp))
    rw [hc'] at h
    exact h.comp ((Manifold.Orientation.euclidean 3).restrictOpens_preserves A x)
      ((hd x x.2).mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) A x).mdifferentiableAt (by simp))
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_image_of_mem ψ x.2
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨Skein.ofCoords3 p, show _ ∈ N by rwa [hc]⟩, congrArg ψ (hc p)⟩

/-- An embedding of an open set of a manifold without boundary has an inverse. -/
theorem exists_isRegionEmbedding_inverse [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [Nonempty X]
    {oX : Manifold.Orientation (𝓡 3) X} {Φ : X → M} {U : Set X} (hΦ : IsRegionEmbedding oX o Φ U) :
    ∃ Ψ, IsRegionEmbedding o oX Ψ (Φ '' U) ∧ ∀ x ∈ U, Ψ (Φ x) = x := by
  have hl : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) I ∞ Φ x := fun x hx =>
    (hΦ.preservesAt x hx).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hΦ.isOpen.mem_nhds hx) fun y hy =>
        hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen.mem_nhds hy))
  obtain ⟨Ψ, h1, h2, h3, h4, -⟩ := Manifold.Orientation.exists_inverse_of_bijOn hΦ.isOpen
    (fun x => hl x x.2) hΦ.injOn.bijOn_image hΦ.preservesAt
  refine ⟨Ψ, ⟨isOpen_iff_mem_nhds.2 ?_, fun y hy => (h1 ⟨y, hy⟩).contMDiffAt.contMDiffWithinAt,
    h2.injOn, h3⟩, h4⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hl x hx).map_nhds_eq' ▸ Filter.image_mem_map (hΦ.isOpen.mem_nhds hx)

/-- **A ribbon graph and a cube lie in one chart of space**, when each coupon of the graph lies in
the cube or misses it. -/
theorem exists_isSpaceChart_cube [T2Space M] (T : InManifold C o) {β : ℝ × ℝ × ℝ → M}
    (hβ : IsOrientedCube o β)
    (hsq : ∀ w ∈ T.coupons, range w.1 ⊆ β '' Icc 0 1 ∨ Disjoint (range w.1) (β '' Icc 0 1)) :
    ∃ ψ N, IsSpaceChart o ψ N ∧ T.support ∪ β '' Icc 0 1 ⊆ ψ '' N := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [IsOrientedCube.finrank_eq hβ]
    norm_num)
  -- the graph and the cube in an open part of a closed manifold
  obtain ⟨O, hO, hcO⟩ := exists_isSpaceChart_of_isOrientedCube hβ
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ Icc 0 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ψ, N, hψ, hN, hT⟩ : ∃ ψ N, IsSpaceChart o ψ N ∧ N.Nonempty ∧ T.support ⊆ ψ '' N := by
    obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
    · exact ⟨β, O, hO, ⟨0, hcO h0⟩, by simp [InManifold.void_support]⟩
    rcases P.nhd.eq_empty_or_nonempty with h | h
    · refine ⟨β, O, hO, ⟨0, hcO h0⟩, ?_⟩
      rw [P.support_graph, subset_eq_empty P.support_subset_nhd h, image_empty]
      exact empty_subset _
    · exact ⟨P.chart, P.nhd, isSpaceChart_drawing P, h,
        P.support_graph.trans_subset (image_mono P.support_subset_nhd)⟩
  obtain ⟨A, f, hf, hfi, hfo, hfr⟩ := exists_opens_of_isSpaceChart hψ
  obtain ⟨B, g, hg, hgi, hgo, hgr⟩ := exists_opens_of_isSpaceChart hO
  have : Nonempty A := range_nonempty_iff_nonempty.1 (hfr ▸ hN.image ψ)
  have : Nonempty B := range_nonempty_iff_nonempty.1
    (hgr ▸ (show O.Nonempty from ⟨0, hcO h0⟩).image β)
  obtain ⟨X, _, _, _, _, _, oX, G, ι, hG, hι, hιi, hιo, hK⟩ := Manifold.exists_closedModel hf hfi
    hfo hg hgi hgo (T.isCompact_support.union (isCompact_Icc.image hβ.1.continuous)) (by
      rw [hfr, hgr]
      exact union_subset_union hT (image_mono hcO))
  have hI : IsRegionEmbedding oX o ι G :=
    ⟨hG, fun x hx => (hι x hx).contMDiffAt.contMDiffWithinAt, hιi, hιo⟩
  have hβK : β '' Icc 0 1 ⊆ ι '' G := subset_union_right.trans hK
  have hTK : T.support ⊆ ι '' G := subset_union_left.trans hK
  have : Nonempty X := (hβK (mem_image_of_mem β h0)).nonempty
  obtain ⟨j, hj, hjι⟩ := exists_isRegionEmbedding_inverse hI
  obtain ⟨β', hβ', hev⟩ := hj.exists_orientedCube hβ hβK
  have hβ'' : β' '' Icc 0 1 = j '' (β '' Icc 0 1) := by
    rw [← image_comp]
    exact image_congr fun p hp => (hev p hp).self_of_nhds
  -- there they have a neighbourhood that embeds in space
  obtain ⟨D, W, hD, hDW⟩ := exists_isRegionEmbedding_cube (pushGraph (o' := oX) j T) hβ'
    fun w hw => by
      rw [(hj.isImage_pushGraph hTK).2] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      rw [hβ'', range_comp]
      refine (hsq w hw).imp (fun h => image_mono h) fun h => disjoint_left.2 ?_
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ ⟨y, hy, e⟩
      have hq : w.1 q ∈ T.support := by
        rw [InManifold.support_eq_figure]
        exact .inr (mem_biUnion hw (mem_range_self q))
      exact disjoint_left.1 h (mem_range_self q) (hj.injOn (hβK hy) (hTK hq) e ▸ hy)
  rw [hj.support_pushGraph hTK, hβ'', ← image_union] at hDW
  obtain ⟨e, he, heD⟩ := exists_isRegionEmbedding_inverse hD
  have hc : IsSpaceChart (Manifold.Orientation.euclidean 3) Skein.ofCoords3 univ :=
    ⟨isOpen_univ, Skein.ofCoords3.contMDiff.contMDiffOn, injective_ofCoords3.injOn,
      fun p _ => preserves_ofCoords3 p⟩
  refine ⟨_, _, hI.comp_isSpaceChart (he.comp_isSpaceChart hc), fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hK hx
  have hyW : y ∈ W := by
    rw [← hjι y hy]
    exact hDW (mem_image_of_mem j hx)
  have hyD : Skein.ofCoords3 (Knot.coords3 (D y)) = D y :=
    Knot.coords3_injective (Skein.coords3_ofCoords3 _)
  refine ⟨Knot.coords3 (D y), ⟨⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
  · rw [mem_preimage, hyD]
    exact mem_image_of_mem D hyW
  · rw [mem_preimage, Function.comp_apply, hyD, heD y hyW]
    exact hy
  · rw [Function.comp_apply, Function.comp_apply, hyD, heD y hyW]

end RibbonSkein

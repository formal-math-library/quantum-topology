/-
Diagrams in normal position with respect to a cutting into triangles are simple diagrams in normal
position.
-/
import Canon.Lemmas.Links3.Proofs.Surface.NormalLink
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.NormalSystem
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Admissible
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Equiv

/-!
# Diagrams in normal position

`Canon.SurfaceGluing.IsNormal G Tp α β` says that the tangle `α` is an embedded diagram whose
inverse images `β` in the pieces of a cutting of the surface into triangles consist of arcs, each
between two different edges.  `Surface.IdealTriangulation.IsNormalPosition` says of a simple diagram
that it has on each edge the least number of points among all isotopic diagrams.  A simple diagram
consists of closed curves, and for diagrams of closed curves the two agree:

* `Published3.Links.isNormal_tangle_iff_isNormalPosition`.

Both are compared with the normal position of the link of the loops of the diagram,
`Canon.IdealTriangulation.IsNormal`: a loop inside a triangle, or one that returns in a triangle to
the side by which it has entered, is no part of a family of disjoint arcs between different sides.
-/

open Canon.IdealTriangulation Canon.Skein Filter Function Set Surface Topology
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Canon.MarkedSurface} {G : Canon.SurfaceGluing M} {T : Canon.IdealTriangulation M}
  {Tp : ∀ k, Canon.IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Canon.Skein.Tangle M.punctured} {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured}

/-- A connected set in a union of finitely many disjoint connected closed sets that meets one of
them lies in it. -/
theorem subset_of_isPreconnected {X ι : Type*} [TopologicalSpace X] [Finite ι] {c : ι → Set X}
    (hc : ∀ i, IsPreconnected (c i)) (hcl : ∀ i, IsClosed (c i))
    (hd : Pairwise (Disjoint on c)) {C : Set X} (hC : IsPreconnected C) (hCc : C ⊆ ⋃ i, c i)
    {i : ι} {x : X} (hx : x ∈ C) (hi : x ∈ c i) : C ⊆ c i :=
  connectedComponentIn_iUnion_of_mem hc hcl hd hi ▸ hC.subset_connectedComponentIn hx hCc

/-- An arc across the triangle has at most one point on each side. -/
theorem eq_of_mem_side {u : ℝ → Canon.EuclideanPlane} (hu : Canon.IsFaceArc u) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {k : Fin 3}
    (hus : u s ∈ Canon.stdTriangleSide k) (hut : u t ∈ Canon.stdTriangleSide k) : s = t := by
  obtain ⟨m, n, hmn, h0, h1⟩ := hu.exists_sides
  have hside : ∀ {z : Canon.EuclideanPlane} {l}, z ∈ Canon.stdTriangleSide k →
      z ∈ Canon.stdTriangleSide l → k = l := fun h h' =>
    by_contra fun hne => (Canon.disjoint_stdTriangleSide hne).notMem_of_mem_left h h'
  have hend : ∀ {r}, u r ∈ Canon.stdTriangleSide k → r ∉ Ioo (0 : ℝ) 1 := fun h hr =>
    (Canon.disjoint_side_interior k).notMem_of_mem_left h (hu.mapsTo hr)
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [rfl, absurd ((hside hus h0).symm.trans (hside hut h1)) hmn, absurd h (hend hut)]
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [absurd ((hside hut h0).symm.trans (hside hus h1)) hmn, rfl, absurd h (hend hut)]
  · exact absurd h (hend hus)

/-- A tangle with inverse images in the triangles of a cutting crosses the edges transversally. -/
theorem isTransverseTangle_of_isPreimage (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (h : G.IsPreimage α β) : T.IsTransverseTangle α := by
  obtain ⟨bd⟩ := T.exists_edgeBands
  intro c t ht e he hm
  let d : T.InteriorEdge := ⟨e, he⟩
  have hx : strandPos α c t ∈ (bd.levelBand d).strip 0 0 := by
    rw [bd.strip_levelBand]
    exact hm
  have hv := isTransverseAt_of_isPreimage bd.pairwise_disjoint_levelBand
    (fun x hx c hc => by
      obtain ⟨i, hi⟩ := hG.2.2 c
      exact hx ⟨i, show (T.edge i).inner ⊆ M.interior from hi ▸ G.cutArc_isInterior c⟩
        ((bd.strip_levelBand _).symm ▸ show (x : M.carrier) ∈ (T.edge i).inner from hi ▸ hc))
    (fun d => (Canon.SurfaceGluing.exists_cut htri hG d.2).imp fun c hc => by
      rw [bd.strip_levelBand, hc]) h d c t ht hx
  have hr := (bd.levelBand d).strip_subset_range 0 0 hx
  have hin := α.isTangle_strands.mem_innerTimes ht ((bd.levelBand d).isInteriorPoint hr)
  have hmem := bd.inner_subset_range d hm
  set B := bd.band d
  have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 (α.strandShadow c) t :=
    (contMDiffAt_strandShadow hin).of_le (by simp)
  have hB : DifferentiableAt ℝ (B.coord ∘ α.strandShadow c) t :=
    ((((B.contMDiffAt_coord hmem).of_le (by simp)).comp t hγ).contDiffAt).differentiableAt
      (by simp)
  refine (show _ = e from bd.side_eq d) ▸
    (B.crossesTransversally_iff hγ hmem).2 ⟨(B.mem_inner_iff _).1 ?_, fun h0 => hv ?_⟩
  · rw [B.toFun_coord hmem, bd.side_eq d]
    exact hm
  · have h1 := hasFDerivAt_fst.comp_hasDerivAt t (((bd.levelBand d).contDiffAt_coords_comp
      (α.isTangle_strands.contMDiffAt hin) hr).fst.differentiableAt (by simp)).hasDerivAt
    refine h1.unique (((hasFDerivAt_snd.comp_hasDerivAt t hB.hasDerivAt).congr_of_eventuallyEq
      ?_).congr_deriv h0)
    filter_upwards [hγ.continuousAt.eventually_mem
      (B.isOpenEmbedding.isOpen_range.mem_nhds hmem)] with u ⟨z, hz⟩
    show (bd.levelBand d).level (strandPos α c u) = (B.coord (α.strandShadow c u)).2
    rw [← hz, B.coord_toFun, show strandPos α c u = (bd.levelBand d).toFun z.swap from
      Subtype.ext (hz.symm.trans rfl), LevelBand.level_toFun]
    rfl

/-- The loops of an embedded diagram are immersed in the surface. -/
theorem curveVelocity_strandShadow_ne_zero (hd : α.IsEmbeddedDiagram) (i : Fin α.numLoops)
    (t : ℝ) : Canon.curveVelocity (𝓡∂ 2) (α.strandShadow (.inl i)) t ≠ 0 := fun h0 => by
  have hs : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (strandPos α (.inl i)) t :=
    (contMDiffOn_univ.1 (contMDiffOn_strandPos (T := α) (.inl i)) t).mdifferentiableAt (by simp)
  refine Tangle.IsEmbeddedDiagram.strandVelocity_ne_zero hd (c := .inl i) (mem_univ t) ?_
  change mfderiv 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ strandPos α (.inl i)) t (1 : ℝ) = 0 at h0
  rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hs] at h0
  rw [strandVelocity, show times (Sum.inl i) = univ from rfl, mfderivWithin_univ]
  exact (Canon.ManifoldOrientation.bijective_differential_val M.punctured _).injective
    (h0.trans (map_zero _).symm)

/-- The loops of an embedded diagram that crosses the edges transversally form a link that is
transverse to the edges. -/
theorem isTransverseToEdges_loopsLink (hd : α.IsEmbeddedDiagram) (h : T.IsTransverseTangle α) :
    T.IsTransverseToEdges α.loopsLink :=
  have hint : ∀ i t, α.strandShadow (.inl i) t ∈ M.interior := fun i t =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 (α.isTangleBand.loop_interior i t)
  { embedded := fun i j t u e => hd.2.2.1 i j t u (Subtype.ext e)
    immersed := fun i t => curveVelocity_strandShadow_ne_zero hd i t
    mem_interior := hint
    transverse := fun i t e he => h (.inl i) t (mem_univ t) e
      ((T.edge e).isInterior_or_isBoundary.resolve_right fun hb =>
        (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hint i t) (hb he)) he }

/-- A connected set in the shadow of an embedded diagram that meets a strand stays on it. -/
theorem subset_strandShadow (hd : α.IsEmbeddedDiagram) {C : Set M.carrier}
    (hC : IsPreconnected C) (hCα : C ⊆ α.surfaceShadow) {c : Fin α.numLoops ⊕ Fin α.numArcs}
    {x : M.carrier} (hx : x ∈ C) (hc : x ∈ α.strandShadow c '' times c) :
    C ⊆ α.strandShadow c '' times c := by
  refine subset_of_isPreconnected (c := fun c => α.strandShadow c '' times c)
    (fun c => (isPreconnected_times c).image _ (continuousOn_strandShadow c)) (fun c => ?_)
    (fun c d hcd => disjoint_left.2 ?_) hC (fun y hy => ?_) hx hc
  · rcases c with l | l
    · rw [show times (Sum.inl l) = univ from rfl, image_univ]
      have hp : Function.Periodic (α.strandShadow (.inl l)) 1 := fun t => by
        simpa using α.strandShadow_add_intCast (c := .inl l) (m := 1) (by simp) t
      exact (hp.compact_of_continuous one_ne_zero
        (continuousOn_univ.1 (continuousOn_strandShadow (.inl l)))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (continuousOn_strandShadow (.inr l))).isClosed
  · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact hcd (Tangle.IsEmbeddedDiagram.eq_of_strandPos_eq hd hs ht (Subtype.ext e.symm)).1
  · obtain ⟨c, t, ht, e⟩ := mem_surfaceShadow_iff.1 (hCα hy)
    exact mem_iUnion.2 ⟨c, t, ht, e⟩

/-- The loops of a diagram in normal position form a link in normal position. -/
theorem isNormal_loopsLink (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (h : G.IsNormal Tp α β) : T.IsNormal α.loopsLink := by
  have hT := isTransverseTangle_of_isPreimage htri hG h.isPreimage
  have hL := isTransverseToEdges_loopsLink h.isEmbeddedDiagram hT
  refine ⟨hL, fun (i : Fin α.numLoops) => ?_, fun (i : Fin α.numLoops) a b p hb => ?_⟩
  · rcases T.cover (α.strandShadow (.inl i) 0) with hm | ⟨e, he⟩ | ⟨f, w, hw, hwx⟩
    · exact absurd hm (strandShadow_notMem_marked _ 0)
    · exact ⟨0, e, he⟩
    -- an arc of the diagram in the face runs along the loop and ends on an edge
    obtain ⟨N, u, hu, -, hcov⟩ := h.exists_faceArcs htri hG f
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 (hcov.subset ⟨Canon.stdTriangleInterior_subset hw,
      mem_surfaceShadow_iff.2 ⟨.inl i, 0, mem_univ 0, hwx.symm⟩⟩)
    obtain ⟨k, -, -, hk, -⟩ := (hu j).exists_sides
    obtain ⟨t, -, ht⟩ := subset_strandShadow h.isEmbeddedDiagram
      (isPreconnected_Icc.image (fun s => T.face f (u j s)) ((T.face_continuousOn f).comp
        (hu j).continuousOn (hu j).mapsTo_stdTriangle))
      (image_subset_iff.2 fun s hs => (hcov.superset (mem_iUnion.2 ⟨j, mem_image_of_mem _ hs⟩)).2)
      (mem_image_of_mem _ hs) ⟨0, mem_univ 0, hwx.symm⟩
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    exact ⟨t, _, ht ▸ (T.face_side f k).mapsTo hk⟩
  · have hsk : ∀ {t e}, α.strandShadow (.inl i) t ∈ (T.edge e).inner →
        α.strandShadow (.inl i) t ∈ T.skeleton := fun ht => .inr (mem_iUnion.2 ⟨_, ht⟩)
    obtain ⟨f, z, hz⟩ := hT.exists_piece (c := .inl i) hb.lt (mem_univ a) (mem_univ b)
      (hsk hb.left_mem) (hsk hb.right_mem) fun s hs =>
        (T.disjoint_openFace_skeleton p.1).notMem_of_mem_left (hb.mapsTo hs)
    obtain ⟨k, l, hk, hl, hka, hlb⟩ := hz.exists_sides
    obtain ⟨t, ht, ht'⟩ := (hka.and hb.left_sector).exists
    obtain rfl : (f, k) = p := T.eq_of_mem_image_sector (p := (f, k)) ht ht'
    obtain ⟨t, ht, ht'⟩ := (hlb.and hb.right_sector).exists
    obtain rfl : l = k := congrArg Prod.snd (T.eq_of_mem_image_sector (p := (f, l)) ht ht')
    -- both ends of the returning arc are the end on this side of one arc of the diagram
    obtain ⟨N, u, hu, hd, hcov⟩ := h.exists_faceArcs htri hG f
    have hzu : z '' Icc a b ⊆ ⋃ j, u j '' Icc 0 1 := image_subset_iff.2 fun t ht =>
      hcov.subset ⟨hz.mem_stdTriangle ht, mem_surfaceShadow_iff.2
        ⟨.inl i, t, mem_univ t, (hz.face_eq t ht).symm⟩⟩
    have ha := mem_image_of_mem z (left_mem_Icc.2 hb.lt.le)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hzu ha)
    have hsub := subset_of_isPreconnected
      (fun j => isPreconnected_Icc.image _ (hu j).continuousOn)
      (fun j => (isCompact_Icc.image_of_continuousOn (hu j).continuousOn).isClosed) hd
      (isPreconnected_Icc.image _ hz.continuousOn) hzu ha hj
    obtain ⟨s, hs, hsa⟩ := hj
    obtain ⟨t, ht, htb⟩ := hsub (mem_image_of_mem z (right_mem_Icc.2 hb.lt.le))
    obtain rfl := eq_of_mem_side (hu j) hs ht (hsa ▸ hk) (htb ▸ hl)
    obtain ⟨-, m, hm, rfl⟩ := Tangle.IsEmbeddedDiagram.eq_of_strandPos_eq h.isEmbeddedDiagram
      (c := .inl i) (d := .inl i) (s := a) (t := b) (mem_univ a) (mem_univ b) <| Subtype.ext <|
        (hz.face_eq a (left_mem_Icc.2 hb.lt.le)).symm.trans <|
          (congrArg (T.face f) (hsa.symm.trans htb)).trans (hz.face_eq b (right_mem_Icc.2 hb.lt.le))
    -- so the loop does not pass from side to side there
    obtain ⟨q₁, q₂, hne, -, -, h₁, h₂⟩ := hT.crossesAt (c := .inl i) (mem_univ a)
      (hL.isInterior hb.left_mem) hb.left_mem
    have hlt : Tendsto (fun t : ℝ => t + m) (𝓝[<] a) (𝓝[<] (a + m)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_add_const (m : ℝ)).continuousAt.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht =>
          mem_Iio.2 (add_lt_add_left (mem_Iio.1 ht) (m : ℝ)))
    obtain ⟨t, ht₁, ht₂⟩ := (h₁.and (hlt.eventually hlb)).exists
    rw [α.strandShadow_add_intCast hm] at ht₂
    obtain ⟨t', ht₁', ht₂'⟩ := (h₂.and hka).exists
    exact hne ((T.eq_of_mem_image_sector ht₁ (q := (f, l)) ht₂).trans
      (T.eq_of_mem_image_sector (p := (f, l)) ht₂' ht₁'))

/-- An embedded diagram without arcs whose loops form a link in normal position is in normal
position. -/
theorem isNormal_of_isNormal_loopsLink (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hα : α.numArcs = 0) (hd : α.IsEmbeddedDiagram)
    (hβ : G.IsPreimage α β) (h : T.IsNormal α.loopsLink) : G.IsNormal Tp α β := by
  have : IsEmpty (Fin α.numArcs) := hα ▸ Fin.isEmpty
  obtain ⟨H, -, β', hβ'⟩ := Canon.SurfaceGluing.exists_isNormal_of_forall_not_isBackPiece htri hG
    (isTransverseTangle_of_isPreimage htri hG hβ) hd
    (fun l => (h.meets_edge l).imp fun t ⟨e, ht⟩ => .inr (mem_iUnion.2 ⟨e, ht⟩))
    fun c a b p z hb => by
      rcases c with i | i
      · obtain ⟨k, l, hk, hl, hka, hlb⟩ := hb.exists_sides
        have hside : ∀ {w : Canon.EuclideanPlane} {l}, w ∈ Canon.stdTriangleSide l →
            w ∈ Canon.stdTriangleSide p.2 → l = p.2 := fun h h' =>
          by_contra fun hne => (Canon.disjoint_stdTriangleSide hne).notMem_of_mem_left h h'
        obtain rfl := hside hk hb.left_side
        obtain rfl := hside hl hb.right_side
        exact h.not_isBackArc i a b p ⟨hb.lt, hb.left_mem_inner.1, hb.left_mem_inner.2,
          fun t ht => hb.mem_openFace ht, hka, hlb⟩
      · exact isEmptyElim i
  -- the heights do not matter
  refine hβ'.of_shadow_eq ?_ hd hβ
  ext x
  rw [Tangle.mem_fst_image_iff, Tangle.mem_fst_image_iff]
  exact exists_congr fun c => by cases c <;> rfl

/-- An embedded diagram whose shadow consists of closed curves has no arcs. -/
theorem numArcs_eq_zero (hd : α.IsEmbeddedDiagram) (hX : IsMulticurve (Prod.fst '' α.image)) :
    α.numArcs = 0 := by
  by_contra hn
  let j : Fin α.numArcs := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨n, C, hC, -, hCX⟩ := hX
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hCX.subset
    (Tangle.mem_fst_image_iff.2 ⟨.inr j, 0, left_mem_Icc.2 zero_le_one, rfl⟩))
  obtain ⟨γ, hγ, hγC⟩ := (hC i).1
  -- the closed curve through an end of an arc stays on the arc
  have hsub := subset_strandShadow hd (c := .inr j)
    ((hC i).1.isConnected.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn)
    (image_subset_iff.2 fun y hy => by
      obtain ⟨c, t, ht, e⟩ := Tangle.mem_fst_image_iff.1 (hCX.superset (mem_iUnion.2 ⟨i, hy⟩))
      exact mem_surfaceShadow_iff.2 ⟨c, t, ht, congrArg Subtype.val e⟩)
    (mem_image_of_mem _ hi) ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  choose τ hτ hτγ using fun ζ : Circle =>
    hsub (mem_image_of_mem Subtype.val (hγC.subset (mem_range_self ζ)))
  let p : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have hp : Continuous p := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hc := Tangle.IsEmbeddedDiagram.continuousOn_lift_arc hd (i := j) (s := univ)
    (hγ.continuous.comp hp).continuousOn (ρ := τ ∘ p) (fun t _ => hτ _)
    fun t _ => Subtype.ext (hτγ (p t))
  obtain ⟨s, t, hst, hne⟩ := Canon.exists_eq_of_periodic (continuousOn_univ.1 hc) fun t =>
    congrArg τ (show p (t + 1) = p t by simp only [p, mul_add, mul_one, Circle.exp_add_two_pi])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ.injective (Subtype.ext
    ((hτγ (p t)).symm.trans ((congrArg _ hst.symm).trans (hτγ (p s))))))
  exact hne m (mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring)))

/-- **Diagrams in normal position.**  Let a marked surface be cut into the triangles of an ideal
triangulation.  A diagram of closed curves is in normal position, with the inverse images `β` in the
triangles, exactly when `β` are its inverse images, it is embedded, and its shadow is a simple
diagram in normal position, one with the least number of points on each edge.  So the two notions
agree on diagrams without arcs, and a diagram with arcs is no simple diagram. -/
theorem isNormal_tangle_iff_isNormalPosition (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) :
    α.numArcs = 0 ∧ G.IsNormal Tp α β ↔ G.IsPreimage α β ∧ α.IsEmbeddedDiagram ∧
      (idealTriangulation T).IsNormalPosition (Prod.fst '' α.image) := by
  have hX : α.numArcs = 0 →
      Prod.fst '' α.image = ⋃ i, range fun u => (α.loopsLink.curve i u).1 := fun hα => by
    have : IsEmpty (Fin α.numArcs) := hα ▸ Fin.isEmpty
    ext x
    rw [Tangle.mem_fst_image_iff, mem_iUnion]
    constructor
    · rintro ⟨i | i, t, -, rfl⟩
      exacts [⟨i, t, rfl⟩, isEmptyElim i]
    · rintro ⟨i, t, rfl⟩
      exact ⟨.inl i, t, mem_univ t, rfl⟩
  refine ⟨fun ⟨hα, h⟩ => ⟨h.isPreimage, h.isEmbeddedDiagram,
    hX hα ▸ isNormalPosition_iUnion (isNormal_loopsLink htri hG h)⟩, fun ⟨hβ, hd, h⟩ => ?_⟩
  have hα := numArcs_eq_zero hd h.1
  exact ⟨hα, isNormal_of_isNormal_loopsLink htri hG hα hd hβ (isNormal_iff_isNormalPosition.2
    ⟨isTransverseToEdges_loopsLink hd (isTransverseTangle_of_isPreimage htri hG hβ), hX hα ▸ h⟩)⟩

end Published3.Links

/-
Links in normal position over an ideal triangulation project to simple diagrams in normal position.
-/
import Canon.Lemmas.Links3.Proofs.Manifold.CompactIsotopy
import Canon.Lemmas.Links3.Proofs.Surface.FacePath
import Canon.Lemmas.Links3.Surface.NonreturningCurve
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPieceRemoval
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.InnerCircle
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.VerticalTangle

/-!
# Links in normal position

`Canon.IdealTriangulation.IsNormal T L` says that the projection of the link `L` to the surface is
embedded, crosses the edges of `T` transversally and has a point on an edge in each component, and
that no arc of it in a face has both ends on one side.
`Surface.IdealTriangulation.IsNormalPosition` says of a simple diagram that it has on each edge the
least number of points among all isotopic diagrams.  For links that are transverse to the edges the
two agree:

* `Published3.Links.isNormal_iff_isNormalPosition`.

A diagram without returning arcs has a reduced word of crossings, so it has the least number of
points.  Conversely a returning arc is pushed across its edge by an isotopy, which may be given
compact support and removes points from the edges.
-/

open Filter Published3.NormalPosition Set Surface Topology
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Canon.MarkedSurface} {T : Canon.IdealTriangulation M}
  {L : Canon.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (M.punctured × Canon.openUnitInterval)}

/-- The components of a link in normal position cross the edges without returning. -/
theorem exists_isNonreturning (h : T.IsNormal L) (i : Fin L.numComponents) :
    ∃ n t p q, IsNonreturning (idealTriangulation T) (fun u => (L.curve i u).1) n t p q := by
  obtain ⟨w, ⟨-, -, -, t, ht, hadd, hw⟩, hturn⟩ := h.exists_readsWord i
  have hlen : 0 < w.steps.length := List.length_pos_of_ne_nil w.steps_ne_nil
  let s : ℕ → Canon.TriangleGluing.Step (Fin T.numFaces) := fun j =>
    w.steps[j % w.steps.length]'(Nat.mod_lt _ hlen)
  have hglued : ∀ j, (s (j + 1)).entry ≠ (s j).exit := fun j => by
    refine (w.glued (s j, s (j + 1)) (List.mem_iff_getElem.2 ⟨j % w.steps.length, ?_, ?_⟩)).2
    · simpa using Nat.mod_lt _ hlen
    · simp [s, List.getElem_rotate]
  choose δ hδ h₀ h₁ hint hface _ _ _ _ using fun j => (hw j).2
  have hlt : ∀ j, t j < t (j + 1) := fun j => ht j.lt_succ_self
  have hT : ∀ j, MapsTo (δ j) (Icc (t j) (t (j + 1))) Canon.stdTriangle := fun j u hu => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
    exacts [Canon.stdTriangleSide_subset _ (h₀ j), Canon.stdTriangleSide_subset _ (h₁ j),
      Canon.stdTriangleInterior_subset (hint j hu')]
  choose y hy hyδ using fun j => exists_idealTriangle_lift T (s j).entry.1 (hδ j) (hT j)
    (c := fun u => (L.curve i u).1) (hface j)
  refine ⟨_, t, _, _, .of_lift (f := fun j => (s j).entry.1) (k := fun j => (s j).entry.2)
    (l := fun j => (s j).exit.2) hlen hlt hadd (fun j => ?_) hy (fun j u hu => (hyδ j u hu).2)
    (fun j u hu => coord_pos T (f := (s j).entry.1) (x := toSimplex (y j u)) ?_)
    (fun j => ?_) (fun j => ?_) (fun j hj => ?_) fun j => (hglued j).symm⟩
  · simp [s]
  · rw [(hyδ j u (Ioo_subset_Icc_self hu)).1]
    exact hint j hu
  · refine (coord_of_mem_side T (f := (s j).entry.1) (x := toSimplex (y j (t j))) ?_).1
    rw [(hyδ j _ (left_mem_Icc.2 (hlt j).le)).1]
    exact h₀ j
  · refine (coord_of_mem_side T (f := (s j).entry.1) (x := toSimplex (y j (t (j + 1)))) ?_).1
    rw [(hyδ j _ (right_mem_Icc.2 (hlt j).le)).1]
    exact h₁ j
  · refine absurd ?_ (hturn (s j) (List.getElem_mem _))
    revert hj
    exact (show ∀ (a : Fin 3) (b : Canon.TriangleGluing.Turn), a = b.exitSide a → b = .back by
      rintro a (_ | _ | _) h
      · exact absurd h ((show ∀ a : Fin 3, a ≠ a + 2 by decide) a)
      · exact absurd h ((show ∀ a : Fin 3, a ≠ a + 1 by decide) a)
      · rfl) _ _

/-- The projection of a link in normal position has the least number of points on each edge. -/
theorem isNormalPosition_iUnion (h : T.IsNormal L) :
    (idealTriangulation T).IsNormalPosition (⋃ i, range fun u => (L.curve i u).1) :=
  isNormalPosition_iUnion_range (fun i => (contMDiff_fst.comp
      (Canon.FramedLink.contMDiff_curve L i)).continuous)
    (fun i u => congrArg Prod.fst (Canon.FramedLink.periodic_curve L i u))
    (fun i j u v e => h.embedded i j u v (congrArg Subtype.val e)) (exists_isNonreturning h)

open Canon.IdealTriangulation in
/-- If the projection of a link is a simple diagram, each of its components meets an edge. -/
theorem exists_mem_edge (h : Canon.IdealTriangulation.HasEmbeddedProjection L)
    (hX : IsMulticurve (⋃ i, range fun u => (L.curve i u).1)) (i : Fin L.numComponents) :
    ∃ t e, surfaceCurve L i t ∈ (T.edge e).inner := by
  by_contra! hi
  obtain ⟨f, hf⟩ := T.exists_subset_openFace
    (isPreconnected_range (contMDiff_surfaceCurve (L := L) i).continuous) (range_nonempty _)
    (disjoint_union_right.2 ⟨disjoint_left.2 fun x ⟨t, ht⟩ hm =>
        surfaceCurve_notMem_marked i t (ht ▸ hm),
      disjoint_iUnion_right.2 fun e => disjoint_left.2 fun x ⟨t, ht⟩ hx => hi t e (ht ▸ hx)⟩)
  have hinj : ∀ j j' t u, (L.curve j t).1 = (L.curve j' u).1 → j = j' ∧ ∃ k : ℤ, u = t + k :=
    fun j j' t u hjt => h.embedded j j' t u (congrArg Subtype.val hjt)
  let c : Fin L.numComponents → Canon.SimpleClosedCurve (𝓡∂ 2) M.punctured := fun i =>
    { toFun := fun t => (L.curve i t).1
      contMDiff_toFun := contMDiff_fst.comp (Canon.FramedLink.contMDiff_curve L i)
      periodic := fun t => congrArg Prod.fst (Canon.FramedLink.periodic_curve L i t)
      injective_mod := fun s t hst => (hinj i i s t hst).2
      immersion := fun t => curveVelocity_fst_ne_zero (h.immersed i t) }
  have hd : BoundsDisk (range fun t => (L.curve i t).1) :=
    boundsDisc_of_mem_openFace (c i) (f := f) fun t => hf ⟨t, rfl⟩
  obtain ⟨n, C, hC, hCd, hCX⟩ := hX
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hCX.subset (mem_iUnion.2 ⟨i, 0, rfl⟩))
  have h1 := connectedComponentIn_iUnion_of_mem (fun j => (hC j).1.isConnected.isPreconnected)
    (fun j => (hC j).1.isCompact.isClosed) hCd hj
  have h2 := connectedComponentIn_iUnion_of_mem (c := fun i => range fun t => (L.curve i t).1)
    (fun i => isPreconnected_range (c i).contMDiff_toFun.continuous)
    (fun i => ((c i).periodic.compact_of_continuous one_ne_zero
      (c i).contMDiff_toFun.continuous).isClosed) (fun i j hij => ?_) (i := i) ⟨0, rfl⟩
  · rw [← hCX] at h1
    exact (hC j).2 (h1 ▸ h2.symm ▸ hd)
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    exact hij (hinj i j t u hu.symm).1

open Canon.IdealTriangulation Canon.Skein in
/-- If the projection of a transverse link has the least number of points on each edge, it does not
return in a face to the side by which it has entered. -/
theorem not_isBackArc (h : T.IsTransverseToEdges L)
    (hX : (idealTriangulation T).IsNormalPosition (⋃ i, range fun u => (L.curve i u).1))
    {i : Fin L.numComponents} {a b : ℝ} {p : Fin T.numFaces × Fin 3} :
    ¬ T.IsBackArc L i a b p := by
  intro hb
  set X : Set M.punctured := ⋃ i, range fun u => (L.curve i u).1
  obtain ⟨α, hα0, hα, ⟨e, he⟩, -⟩ := h.exists_verticalTangle
  have : IsEmpty (Fin α.numArcs) := hα0 ▸ Fin.isEmpty
  have hshadow : ∀ i, α.strandShadow (.inl i) = surfaceCurve L (e i) := fun i => funext (he i)
  have hT : T.IsTransverseTangle α := by
    rintro (j | j) t - e' - ht
    · rw [hshadow] at ht ⊢
      exact h.transverse _ t e' ht
    · exact isEmptyElim j
  -- the returning arc as a piece of the tangle
  obtain ⟨f, k, k', z, hz, hzi, hzf, hk, hk', hgr, hgl⟩ := exists_lift_between_crossings
    (T := T) (contMDiff_surfaceCurve (L := L) i).continuous.continuousOn hb.lt
    (fun s hs => (T.disjoint_openFace_skeleton p.1).notMem_of_mem_left (hb.mapsTo hs))
    (h.crossesAt hb.left_mem) (h.crossesAt hb.right_mem)
  have hpk : (f, k) = p := by
    obtain ⟨u, hu, hu'⟩ := (hgr.and hb.left_sector).exists
    exact T.eq_of_mem_image_sector (p := (f, k)) hu hu'
  have hpk' : (f, k') = p := by
    obtain ⟨u, hu, hu'⟩ := (hgl.and hb.right_sector).exists
    exact T.eq_of_mem_image_sector (p := (f, k')) hu hu'
  subst hpk
  obtain rfl : k' = k := congrArg Prod.snd hpk'
  have hsk : ∀ {t e'}, surfaceCurve L i t ∈ (T.edge e').inner → surfaceCurve L i t ∈ T.skeleton :=
    fun ht => .inr (mem_iUnion.2 ⟨_, ht⟩)
  have hi : α.strandShadow (.inl (e.symm i)) = surfaceCurve L i := by
    rw [hshadow, e.apply_symm_apply]
  obtain ⟨c, a', b', z', hz'⟩ := hT.exists_isEmptyBackPiece hα (c₀ := .inl (e.symm i))
    (a₀ := a) (b₀ := b) (p := (f, k')) (z₀ := z)
    { lt := hb.lt
      left_mem := mem_univ _
      right_mem := mem_univ _
      left_mem_skeleton := hi ▸ hsk hb.left_mem
      right_mem_skeleton := hi ▸ hsk hb.right_mem
      continuousOn := hz
      mapsTo := hzi
      face_eq := hi ▸ hzf
      left_side := hk
      right_side := hk' }
  -- it is pushed across the edge, by an isotopy that may be given compact support
  obtain ⟨Φ, hΦ, hΦ0, -, hΦT, hlt⟩ := hz'.exists_family_fewer hT hα (fun l => by
    obtain ⟨t, e', ht⟩ := exists_mem_edge (T := T) h.toHasEmbeddedProjection hX.1 (e l)
    exact ⟨t, by rw [hshadow]; exact .inr (mem_iUnion.2 ⟨e', ht⟩)⟩) (h.isInterior hb.left_mem)
  have hpos : ∀ l t, strandPos α (.inl l) t = (L.curve (e l) t).1 := fun l t =>
    Subtype.ext (he l t)
  have h1 : α.surfaceShadow = Subtype.val '' X := by
    ext x
    rw [mem_surfaceShadow_iff]
    constructor
    · rintro ⟨l | l, t, -, rfl⟩
      · exact ⟨_, mem_iUnion.2 ⟨e l, t, rfl⟩, congrArg Subtype.val (hpos l t).symm⟩
      · exact isEmptyElim l
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨.inl (e.symm j), t, mem_univ _, by rw [hshadow, e.apply_symm_apply]; rfl⟩
  have h2 : (α.map (Φ 1)).surfaceShadow = Subtype.val '' (Φ 1 '' X) := by
    ext x
    rw [mem_surfaceShadow_iff]
    constructor
    · rintro ⟨l | l, t, -, rfl⟩
      · exact ⟨_, ⟨_, mem_iUnion.2 ⟨e l, t, rfl⟩, rfl⟩,
          congrArg (fun y => (Φ 1 y : M.carrier)) (hpos l t).symm⟩
      · exact isEmptyElim (α := Fin α.numArcs) l
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨.inl (e.symm j), t, mem_univ _,
        (congrFun (Tangle.strandShadow_map α (Φ 1) (.inl (e.symm j))) t).trans
          (congrArg (fun y => (Φ 1 y : M.carrier)) (by rw [hpos, e.apply_symm_apply]))⟩
  have := (idealTriangulation T).secondCountableTopology
  have hiso := isotopicWithCompactSupport_image hΦ hΦ0 (K := X) hX.1.isCompact <| by
    refine iUnion_subset fun i => range_subset_iff.2 fun t => ?_
    exact ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (h.mem_interior i t)
  have hle : (Subtype.val '' X ∩ T.skeleton).encard ≤
      (Subtype.val '' (Φ 1 '' X) ∩ T.skeleton).encard := by
    rw [encard_image_inter_skeleton, encard_image_inter_skeleton]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hX.2 e, inter_comm _ ((idealTriangulation T).edgeSet e)]
    exact geometricIntersection_le_encard_inter (.refl _) hiso
  rw [← h1, ← h2] at hle
  rw [← Nat.cast_lt (α := ℕ∞), hT.finite_shadow_skeleton.cast_ncard_eq,
    hΦT.finite_shadow_skeleton.cast_ncard_eq] at hlt
  exact hlt.not_ge hle

/-- **Links in normal position.**  A link over a marked surface is in normal position with respect
to an ideal triangulation exactly when it is transverse to the edges and projects to a simple
diagram in normal position, one with the least number of points on each edge. -/
theorem isNormal_iff_isNormalPosition : T.IsNormal L ↔ T.IsTransverseToEdges L ∧
    (idealTriangulation T).IsNormalPosition (⋃ i, range fun u => (L.curve i u).1) :=
  ⟨fun h => ⟨h.toIsTransverseToEdges, isNormalPosition_iUnion h⟩, fun ⟨h, hX⟩ =>
    ⟨h, exists_mem_edge h.toHasEmbeddedProjection hX.1, fun _ _ _ _ => not_isBackArc h hX⟩⟩

end Published3.Links

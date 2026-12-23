import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ChordCrossing
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeRegion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceTransition
import Canon.Other.Proofs.Lemmas.Topology.Plane.TriangleWinding

/-!
# Lifts of the faces of another triangulation

A face of any triangulation, less its corners, lifts to a crossing covering of a triangulation, with
a cusp at each corner, and its sides are then lifts of its edges. In the Farey covering a lift on
developed sheets puts three distinct corner cusps in anticlockwise order.

## Main results

* `Canon.IdealTriangulation.exists_face_lift`
* `Canon.IdealTriangulation.IsFaceLift.liftJoins_edge`, `IsFaceLift.exists_liftJoins`
* `Canon.IdealTriangulation.IsFaceLift.sbtw_cuspFarey`
-/

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric

namespace Canon

/-- The closed triangle less its vertices. -/
def truncatedTriangle : Set (EuclideanSpace ℝ (Fin 2)) := stdTriangle \ range stdTriangleVertex

/-- The triangle less its vertices is convex. -/
lemma convex_truncatedTriangle : Convex ℝ truncatedTriangle := by
  rintro x ⟨hx, hxv⟩ y ⟨hy, hyv⟩ a b ha hb hab
  refine ⟨convex_stdTriangle hx hy ha hb hab, ?_⟩
  rintro ⟨n, hn⟩
  have hzero : ∀ {z}, z ∈ stdTriangle → z ∉ range stdTriangleVertex →
      stdTriangleCoord n z < 1 := by
    intro z hz hzv
    by_contra hge
    refine hzv ⟨n, (eq_of_stdTriangleCoord_eq fun i => ?_).symm⟩
    have h := mem_stdTriangle_iff_coord.1 hz
    have := sum_stdTriangleCoord z
    have := h 0; have := h 1; have := h 2
    rw [stdTriangleCoord_vertex]
    fin_cases i <;> fin_cases n <;> simp at hge ⊢ <;> linarith
  have hc : stdTriangleCoord n (a • x + b • y) =
      a * stdTriangleCoord n x + b * stdTriangleCoord n y := by
    obtain rfl : a = 1 - b := by linarith
    fin_cases n <;> simp [stdTriangleCoord]; ring
  rw [← hn, stdTriangleCoord_vertex, if_pos rfl] at hc
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    linarith [hzero hy hyv]
  · nlinarith [mul_lt_mul_of_pos_left (hzero hx hxv) ha',
      mul_le_mul_of_nonneg_left (hzero hy hyv).le hb]

/-- The open triangle lies in the triangle less its vertices. -/
lemma stdTriangleInterior_subset_truncatedTriangle : stdTriangleInterior ⊆ truncatedTriangle := by
  intro z hz
  refine ⟨⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩, ?_⟩
  rintro ⟨n, rfl⟩
  fin_cases n <;> simp [stdTriangleInterior, stdTriangleVertex] at hz

/-- The open sides lie in the triangle less its vertices. -/
lemma stdTriangleSide_subset_truncatedTriangle (k : Fin 3) :
    stdTriangleSide k ⊆ truncatedTriangle := fun z hz =>
  ⟨stdTriangleSide_subset k hz, fun ⟨n, hn⟩ => stdTriangleVertex_notMem_side k n
    (by rwa [hn])⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T T' : IdealTriangulation S)

section Lift

variable {A : Type*} (w : Fin T.numFaces → Fin 3 → Equiv.Perm A) [TopologicalSpace A]
  [DiscreteTopology A]

/-- A lift of a face of `T'`, less its corners, to a crossing covering of `T`, with a cusp at each
corner. -/
structure IsFaceLift (f' : Fin T'.numFaces) (G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace w)
    (c : Fin 3 → T.Cusp w) : Prop where
  continuousOn : ContinuousOn G truncatedTriangle
  proj_eq : ∀ z ∈ truncatedTriangle, (T.crossingProj w (G z)).1 = T'.face f' z
  hasCusp : ∀ n, ∀ᶠ z in 𝓝[truncatedTriangle] stdTriangleVertex n, T.HasCusp w (G z) (c n)

/-- Off the corners a face avoids the marked points. -/
lemma face_notMem_marked_of_truncated (f' : Fin T'.numFaces) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ truncatedTriangle) : T'.face f' z ∉ S.marked := by
  rcases mem_stdTriangle_cases hz.1 with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact T'.notMem_marked f' z hi
  · obtain ⟨t, ht, e⟩ := (T'.face_side f' k).mapsTo hk
    exact fun hm => (T'.edge _).notMem_marked t ht (e.symm ▸ hm)
  · exact absurd ⟨n, rfl⟩ hz.2

/-- Through every point over an open face of `T'` passes a lift of the face, with a cusp at each
corner. -/
theorem exists_face_lift (f' : Fin T'.numFaces) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ truncatedTriangle) {e : T.CrossingSpace w}
    (he : (T.crossingProj w e).1 = T'.face f' z₀) :
    ∃ G c, T.IsFaceLift T' w f' G c ∧ G z₀ = e := by
  classical
  have hX := convex_truncatedTriangle
  have := hX.contractibleSpace ⟨z₀, hz₀⟩
  have : LocallyPathConnectedSpace truncatedTriangle := hX.locallyPathConnectedSpace
  let F : C(truncatedTriangle, S.punctured) :=
    ⟨fun z => ⟨T'.face f' z, T'.face_notMem_marked_of_truncated f' z.2⟩, Continuous.subtype_mk
      ((T'.face_continuousOn f').comp_continuous continuous_subtype_val fun z => z.2.1) _⟩
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := (T.isCoveringMap_crossingProj w).existsUnique_continuousMap_lifts
    F ⟨z₀, hz₀⟩ e (Subtype.ext he)
  let G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace w :=
    fun z => if hz : z ∈ truncatedTriangle then L ⟨z, hz⟩ else e
  have hG : ContinuousOn G truncatedTriangle := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun q =>
      (dif_pos (c := (q : EuclideanSpace ℝ (Fin 2)) ∈ truncatedTriangle) (t := fun h => L ⟨q, h⟩)
        (e := fun _ => e) q.2).symm
  have hp : ∀ z ∈ truncatedTriangle, (T.crossingProj w (G z)).1 = T'.face f' z := fun z hz => by
    simp only [G, dif_pos hz]
    exact congrArg Subtype.val (congrFun hL ⟨z, hz⟩)
  have hcusp : ∀ n, ∃ c, ∀ᶠ z in 𝓝[truncatedTriangle] stdTriangleVertex n, T.HasCusp w (G z) c := by
    intro n
    set v := T'.face f' (stdTriangleVertex n)
    have hv : v ∈ S.marked := T'.face_vertex_mem_marked f' n
    obtain ⟨r, hr, hrU⟩ := mem_nhdsWithin_iff.1 ((T'.face_continuousOn f' _
      (stdTriangleVertex_mem n)).preimage_mem_nhdsWithin ((T.isOpen_cuspNhd T.depth v).mem_nhds
        (T.mem_cuspNhd T.isSmallDepth_depth.1 hv)))
    set W := truncatedTriangle ∩ ball (stdTriangleVertex n) r
    have hWne : W.Nonempty := by
      have hcl : stdTriangleVertex n ∈ closure stdTriangleInterior := by
        rw [← interior_stdTriangle,
          convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
          ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
            rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩]
        exact subset_closure (stdTriangleVertex_mem n)
      obtain ⟨z, hzb, hzi⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
      exact ⟨z, stdTriangleInterior_subset_truncatedTriangle hzi, hzb⟩
    obtain ⟨c, hc⟩ := exists_cusp_of_isPreconnected (v := v)
      (hX.inter (convex_ball _ r)).isPreconnected (hG.mono inter_subset_left)
      (fun z hz => (hp z hz.1).symm ▸ hrU ⟨hz.2, hz.1.1⟩) hWne
    refine ⟨c, ?_⟩
    filter_upwards [inter_mem_nhdsWithin truncatedTriangle (ball_mem_nhds _ hr)] with z hz
    exact hc z hz
  choose c hc using hcusp
  exact ⟨G, c, ⟨hG, hp, hc⟩, by simp only [G, dif_pos hz₀]; exact hL₀⟩

variable {T T' w} {f' : Fin T'.numFaces} {G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace w}
  {c : Fin 3 → T.Cusp w}

/-- Along each side a lift of a face is a lift of the path along the side. -/
lemma IsFaceLift.liftJoins_side (h : T.IsFaceLift T' w f' G c) (k : Fin 3) :
    T.LiftJoins w (fun s => T'.face f' (sidePath k s)) (G ∘ sidePath k) (c k) (c (k + 1)) := by
  have hm : MapsTo (sidePath k) (Ioo 0 1) truncatedTriangle := fun s hs =>
    stdTriangleSide_subset_truncatedTriangle k (sidePath_image k ▸ mem_image_of_mem _ hs)
  refine ⟨h.continuousOn.comp (continuous_sidePath k).continuousOn hm,
    fun s hs => h.proj_eq _ (hm hs), ?_, ?_⟩
  · have l : Tendsto (sidePath k) (𝓝[>] 0) (𝓝[truncatedTriangle] stdTriangleVertex k) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hm⟩
      have h₀ := (continuous_sidePath k).tendsto 0
      rw [show sidePath k 0 = stdTriangleVertex k by simp [sidePath]] at h₀
      exact h₀.mono_left nhdsWithin_le_nhds
    exact l.eventually (h.hasCusp k)
  · have l : Tendsto (sidePath k) (𝓝[<] 1) (𝓝[truncatedTriangle] stdTriangleVertex (k + 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hm⟩
      have h₁ := (continuous_sidePath k).tendsto 1
      rw [show sidePath k 1 = stdTriangleVertex (k + 1) by simp [sidePath]] at h₁
      exact h₁.mono_left nhdsWithin_le_nhds
    exact l.eventually (h.hasCusp (k + 1))

/-- A lift of the edge along a side of a lifted face which meets it there joins the corners at the
ends of the side, as the side runs along the edge. -/
theorem IsFaceLift.liftJoins_edge (h : T.IsFaceLift T' w f' G c) {k : Fin 3}
    {L : ℝ → T.CrossingSpace w} {e e' : T.Cusp w}
    (hL : T.LiftJoins w (T'.edge (T'.side f' k)) L e e') {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hLs : L (T'.sideParam f' k s) = G (sidePath k s)) :
    T'.sideEnd f' k k = 0 ∧ e = c k ∧ e' = c (k + 1) ∨
      T'.sideEnd f' k k = 1 ∧ e = c (k + 1) ∧ e' = c k := by
  obtain ⟨hbij, hends⟩ := T'.sideParam_bijOn_and_ends f' k
  have heq : EqOn (T'.edge (T'.side f' k) ∘ T'.sideParam f' k)
      (fun s => T'.face f' (sidePath k s)) (Ioo 0 1) :=
    fun s hs => T'.edge_sideParam f' k (Ioo_subset_Icc_self hs)
  have hend : T'.sideEnd f' k k = T'.sideParam f' k 0 := by rw [sideEnd, if_pos rfl]
  rcases hends with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨-, r₁, r₂⟩ := (((hL.reparam (T'.continuousOn_sideParam f' k) hbij.mapsTo).1 a b).congr
      heq).eq_of_apply_eq (h.liftJoins_side k) hs hLs
    exact .inl ⟨hend.trans a, r₁, r₂⟩
  · obtain ⟨-, r₁, r₂⟩ := (((hL.reparam (T'.continuousOn_sideParam f' k) hbij.mapsTo).2 a b).congr
      heq).eq_of_apply_eq (h.liftJoins_side k) hs hLs
    exact .inr ⟨hend.trans a, r₂, r₁⟩

/-- Through each point of each side of a lifted face passes a lift of the edge along it, which
joins the corners at the ends of the side. -/
theorem IsFaceLift.exists_liftJoins (h : T.IsFaceLift T' w f' G c) (k : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ L e e', T.LiftJoins w (T'.edge (T'.side f' k)) L e e' ∧
      T'.sideParam f' k s ∈ Ioo (0 : ℝ) 1 ∧ L (T'.sideParam f' k s) = G (sidePath k s) ∧
      (T'.sideEnd f' k k = 0 ∧ e = c k ∧ e' = c (k + 1) ∨
        T'.sideEnd f' k k = 1 ∧ e = c (k + 1) ∧ e' = c k) := by
  have ht := (T'.sideParam_bijOn_and_ends f' k).1.mapsTo hs
  obtain ⟨L, e, e', hL, hLs⟩ := IdealTriangulation.exists_liftJoins (T := T) (w := w)
    (T'.edge (T'.side f' k)) (e := G (sidePath k s)) ht
    (((h.liftJoins_side k).2.1 _ hs).trans
      (T'.edge_sideParam f' k (Ioo_subset_Icc_self hs)).symm)
  exact ⟨L, e, e', hL, ht, hLs, h.liftJoins_edge hL hs hLs⟩

/-- Two lifts of a face with a common point agree and have the same corners. -/
lemma IsFaceLift.eq_of_apply_eq (h : T.IsFaceLift T' w f' G c)
    {G' : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace w} {c' : Fin 3 → T.Cusp w}
    (h' : T.IsFaceLift T' w f' G' c') {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ truncatedTriangle)
    (he : G z = G' z) : EqOn G G' truncatedTriangle ∧ c = c' := by
  have heq : EqOn G G' truncatedTriangle := (T.isCoveringMap_crossingProj w).eqOn_of_comp_eqOn
    convex_truncatedTriangle.isPreconnected h.continuousOn h'.continuousOn
    (fun y hy => Subtype.ext ((h.proj_eq y hy).trans (h'.proj_eq y hy).symm)) hz he
  refine ⟨heq, funext fun n => ?_⟩
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hm : sidePath n (1 / 2) ∈ truncatedTriangle :=
    stdTriangleSide_subset_truncatedTriangle n (sidePath_image n ▸ mem_image_of_mem _ hs)
  exact ((h.liftJoins_side n).eq_of_apply_eq (h'.liftJoins_side n) hs (heq hm)).2.1

/-- A symmetry of the fibre moves lifts of faces to lifts of faces. -/
lemma IsFaceLift.deck {g : Equiv.Perm A} (hg : ∀ f k, Commute g (w f k))
    (h : T.IsFaceLift T' w f' G c) :
    T.IsFaceLift T' w f' (deckMap w g ∘ G) (cuspMap hg ∘ c) :=
  ⟨(continuous_deckMap hg).comp_continuousOn h.continuousOn, h.proj_eq, fun n =>
    (h.hasCusp n).mono fun _ ⟨p, hp, hpc⟩ => ⟨_, InCorner.deck hg hp, by
      rw [Function.comp_apply, ← hpc]; rfl⟩⟩

end Lift

open ModularWord FareyCusp

variable {T T'} [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]
  {d : Fin T.numFaces × Fin 3} {f' : Fin T'.numFaces}
  {G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
  {c : Fin 3 → T.Cusp T.fareyCocycle}

/-- A lift of a face which somewhere lies on developed sheets lies on them throughout. -/
lemma IsFaceLift.forall_mem_devDomain (h : T.IsFaceLift T' T.fareyCocycle f' G c)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) :
    ∀ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d) := by
  obtain ⟨z₀, hz₀, f, y, b, hp, hNb⟩ := hN
  obtain ⟨p, hpar⟩ := T.exists_isUnfoldedNode d hNb
  intro z hz
  obtain ⟨g, y', b', hq, hpar'⟩ := (T.isStraightTiling_fareyPos d p).mem_domain_of_isPreconnected
    convex_truncatedTriangle.isPreconnected h.continuousOn hz₀ hz ⟨f, y, b, hp, hpar⟩
  exact ⟨g, y', b', hq, hpar'.isNode⟩

omit [TopologicalSpace ModularWord] [DiscreteTopology ModularWord] in
/-- The open face of a triangulation has a point in an open face of any other. -/
lemma exists_mem_openFace (T T' : IdealTriangulation S) (f' : Fin T'.numFaces) :
    ∃ f, ∃ y ∈ stdTriangleInterior, ∃ z ∈ stdTriangleInterior, T.face f y = T'.face f' z := by
  obtain ⟨x, hx⟩ : (T'.openFace f').Nonempty :=
    (show stdTriangleInterior.Nonempty from
      ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
        norm_num [stdTriangleInterior]⟩).image _
  have hm : x ∉ S.marked := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact T'.notMem_marked f' z hz
  rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, y, hy, e⟩
  · exact absurd h hm
  · obtain ⟨⟨f, k⟩, rfl⟩ := T.exists_side_eq i
    obtain ⟨x', ⟨z, hz, hzx⟩, y, hy, hyx⟩ := mem_closure_iff.1
      (T.inner_subset_closure_openFace hi) _ (T'.isOpen_openFace f') hx
    exact ⟨f, y, hy, z, hz, hyx.trans hzx.symm⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨f, y, hy, z, hz, e⟩

/-- The developed lift of a face extends continuously to the triangle by the points of its corner
cusps. -/
theorem IsFaceLift.exists_devExtension (h : T.IsFaceLift T' T.fareyCocycle f' G c) (e₀ : ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℂ, ContinuousOn g stdTriangle ∧
      (∀ n, g (stdTriangleVertex n) = circlePoint (T.cuspFarey (c n))) ∧
      ∀ z ∈ truncatedTriangle, g z = devMap T.fareyPos e₀ (G z) := by
  classical
  let P : Fin 3 → ℂ := fun n => circlePoint (T.cuspFarey (c n))
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun z =>
    if hz : ∃ n, stdTriangleVertex n = z then P hz.choose else devMap T.fareyPos e₀ (G z)
  have hgv : ∀ n, g (stdTriangleVertex n) = P n := fun n => by
    have hex : ∃ m, stdTriangleVertex m = stdTriangleVertex n := ⟨n, rfl⟩
    simp only [g, dif_pos hex]
    rw [injective_stdTriangleVertex hex.choose_spec]
  have hgX : ∀ z ∈ truncatedTriangle, g z = devMap T.fareyPos e₀ (G z) := fun z hz => by
    simp only [g, dif_neg (show ¬∃ n, stdTriangleVertex n = z from hz.2)]
  have hgc : ContinuousOn g stdTriangle := by
    intro z hz
    by_cases hv : ∃ n, stdTriangleVertex n = z
    · obtain ⟨n, rfl⟩ := hv
      have hsub : stdTriangle ⊆ insert (stdTriangleVertex n)
          (truncatedTriangle ∪ range stdTriangleVertex) := fun y hy => by
        by_cases h' : y ∈ range stdTriangleVertex
        exacts [.inr (.inr h'), .inr (.inl ⟨hy, h'⟩)]
      refine ContinuousWithinAt.mono ?_ hsub
      rw [continuousWithinAt_insert_self, ContinuousWithinAt, nhdsWithin_union, tendsto_sup, hgv]
      refine ⟨(tendsto_congr' (eventually_nhdsWithin_of_forall hgX)).2
        (T.tendsto_devMap_fareyPos (γ := T'.face f') (T'.face_vertex_mem_marked f' n)
          ((T'.face_continuousOn f' _ hz).mono fun y hy => hy.1)
          (eventually_nhdsWithin_of_forall h.proj_eq) (h.hasCusp n)), ?_⟩
      have hiso : ∀ᶠ y in 𝓝[range stdTriangleVertex] stdTriangleVertex n,
          y = stdTriangleVertex n := by
        have hopen : (range stdTriangleVertex \ {stdTriangleVertex n})ᶜ ∈ 𝓝 (stdTriangleVertex n) :=
          (((finite_range stdTriangleVertex).subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
            fun h => h.2 rfl
        filter_upwards [inter_mem_nhdsWithin _ hopen] with y hy
        by_contra hne
        exact hy.2 ⟨hy.1, hne⟩
      refine (tendsto_congr' (hiso.mono fun y hy => ?_)).2 tendsto_const_nhds
      rw [hy, hgv]
    · have hzX : z ∈ truncatedTriangle := ⟨hz, hv⟩
      have hnear : truncatedTriangle ∈ 𝓝[stdTriangle] z := by
        have hopen : (range stdTriangleVertex)ᶜ ∈ 𝓝 z :=
          (finite_range stdTriangleVertex).isClosed.isOpen_compl.mem_nhds hv
        exact mem_of_superset (inter_mem_nhdsWithin _ hopen) fun y hy => ⟨hy.1, hy.2⟩
      exact ((((continuous_devMap (T := T) (pos := T.fareyPos) (e₀ := e₀)).comp_continuousOn
        h.continuousOn).congr hgX) z hzX).mono_of_mem_nhdsWithin hnear
  exact ⟨g, hgc, hgv, hgX⟩

/-- **Orientation of lifted faces**: the corner cusps of a lift of a face on developed sheets, when
distinct, are met anticlockwise. -/
theorem IsFaceLift.sbtw_cuspFarey (h : T.IsFaceLift T' T.fareyCocycle f' G c)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d))
    (hdist : Function.Injective fun n => T.cuspFarey (c n)) :
    sbtw (T.cuspFarey (c 0)) (T.cuspFarey (c 1)) (T.cuspFarey (c 2)) := by
  have hmem := h.forall_mem_devDomain hN
  obtain ⟨f, y₁, hy₁, z₁, hz₁, hyz⟩ := exists_mem_openFace T T' f'
  obtain ⟨e₀, he₀, hmargin⟩ : ∃ e₀ > 0, ∀ j, e₀ < stdTriangleCoord j y₁ := by
    have hp := mem_stdTriangleInterior_iff_coord.1 hy₁
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, r < stdTriangleCoord j y₁ :=
      eventually_all.2 fun j => mem_of_superset (Ioo_mem_nhdsGT (hp j)) fun r hr => hr.2
    obtain ⟨r, hr, hr'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  -- the developed face
  let P : Fin 3 → ℂ := fun n => circlePoint (T.cuspFarey (c n))
  obtain ⟨g, hgc, hgv, hgX⟩ := h.exists_devExtension e₀
  have hball : ∀ z ∈ truncatedTriangle, ‖g z‖ < 1 := fun z hz => by
    obtain ⟨f₁, y, b, hp, hNb⟩ := hmem z hz
    obtain ⟨p, hpar⟩ := T.exists_isUnfoldedNode d hNb
    rw [hgX z hz, ← mem_ball_zero_iff]
    exact (T.isStraightTiling_fareyPos d p).devMap_mem_ball ⟨f₁, y, b, hp, hpar⟩
  have hkey : ∀ z ∈ stdTriangleInterior, ∀ z' ∈ truncatedTriangle, g z = g z' →
      T'.face f' z = T'.face f' z' := by
    intro z hz z' hz' he
    have hzX := stdTriangleInterior_subset_truncatedTriangle hz
    rw [hgX z hzX, hgX z' hz'] at he
    have hint : (T.crossingProj T.fareyCocycle (G z)).1 ∈ S.interior := by
      rw [h.proj_eq z hzX]
      exact isInteriorPoint_of_mem_openFace T' ⟨z, hz, rfl⟩
    rw [← h.proj_eq z hzX, ← h.proj_eq z' hz',
      T.eq_of_devMap_eq d (hmem z hzX) (hmem z' hz') hint he]
  -- the derivative over an open face of the base
  have hI : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  obtain ⟨φ, L, hφ₀, hφ, hLdet, hφev⟩ := T.exists_hasFDerivAt_face_transition (f := f) hI
    ((T'.face_continuousOn f').mono stdTriangleInterior_subset) (T'.face_injOn f') hz₁ hy₁ hyz
    (((T'.face_contMDiffOn f').contMDiffAt (hI.mem_nhds hz₁)).mdifferentiableAt (by simp))
    (T'.face_positive f' z₁ hz₁)
  set a := T.sheet T.fareyCocycle (.inl f) (G z₁)
  let Q : Fin 3 → ℂ := fun n => circlePoint (corner a n)
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (Q 1 - Q 0) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (Q 2 - Q 0)
  have haff : devAffine T.fareyPos f a = fun y => Q 0 + M y := by
    funext y
    simp [devAffine, cornerPos, fareyPos, Q, M, stdTriangleCoord]
    ring
  have hder : HasFDerivAt g (M.comp (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      z₁ := by
    have hM : HasFDerivAt (fun y => Q 0 + M y) M (φ z₁) := M.hasFDerivAt.const_add _
    refine (hM.comp z₁ hφ).congr_of_eventuallyEq ?_
    have hcoord : ∀ᶠ z in 𝓝 z₁, ∀ j, e₀ ≤ stdTriangleCoord j (φ z) :=
      eventually_all.2 fun j => (((continuous_stdTriangleCoord j).continuousAt.comp
        hφ.continuousAt).eventually
            (lt_mem_nhds (by rw [Function.comp_apply, hφ₀]; exact hmargin j))).mono
          fun z hz => hz.le
    have hsheet : ∀ᶠ z in 𝓝 z₁, T.sheet T.fareyCocycle (.inl f) (G z) = a :=
      (h.continuousOn.continuousAt (mem_of_superset (hI.mem_nhds hz₁)
        stdTriangleInterior_subset_truncatedTriangle)).eventually
        (T.eventually_sheet_eq T.fareyCocycle (c := .inl f) (e := G z₁)
          (show (T.crossingProj T.fareyCocycle (G z₁)).1 ∈ T.openFace f from
            (h.proj_eq z₁ (stdTriangleInterior_subset_truncatedTriangle hz₁)).symm ▸
                ⟨y₁, hy₁, hyz⟩))
    filter_upwards [hcoord, hsheet, hφev, hI.mem_nhds hz₁] with z hzc hzs hzφ hzi
    have hzX := stdTriangleInterior_subset_truncatedTriangle hzi
    rw [hgX z hzX, devMap_eq_devAffine he₀ (hzφ.2.trans (h.proj_eq z hzX).symm) hzc, hzs, haff]
    rfl
  have hpos : 0 < (conj (M (L (EuclideanSpace.single 0 1))) *
      M (L (EuclideanSpace.single 1 1))).im := by
    have hdet : (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det =
        L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
          L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 0 := by
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      ring
    have harea : 0 < (conj (Q 1 - Q 0) * (Q 2 - Q 0)).im := area_pos_iff.2 (sbtw_corner a)
    have e : (conj (M (L (EuclideanSpace.single 0 1))) * M (L (EuclideanSpace.single 1 1))).im =
        (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det *
          (conj (Q 1 - Q 0) * (Q 2 - Q 0)).im := by
      rw [hdet]
      simp [M]
      ring
    rw [e]
    exact mul_pos hLdet harea
  refine area_pos_iff.1 ?_
  have := area_pos_of_triangle_map hgc (fun n => by rw [hgv]; exact norm_circlePoint _)
    (fun m n he => hdist (circlePoint_injective ((hgv m).symm.trans (he.trans (hgv n)))))
    (fun z hz => hball z (stdTriangleInterior_subset_truncatedTriangle hz))
    (fun k z hz => hball z (stdTriangleSide_subset_truncatedTriangle k hz))
    (fun z hz z' hz' he => T'.face_injOn f' hz hz'
      (hkey z hz z' (stdTriangleInterior_subset_truncatedTriangle hz') he))
    (fun z hz k y hy he => disjoint_left.1 (T'.edge_face_disjoint _ f')
      ((T'.face_side f' k).mapsTo hy)
      ⟨z, hz, hkey z hz y (stdTriangleSide_subset_truncatedTriangle k hy) he⟩)
    hz₁ hder hpos
  simpa [hgv, P, FareyCusp.area] using this

end IdealTriangulation

end Canon

end

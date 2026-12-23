/-
The space of a handle is covered by its pieces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleCharts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandlePieces
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleReading

/-!
# The space of a handle is covered by its pieces

The collars, the slab and the tube map onto the space of a handle by a local homeomorphism.  The
points of the two edges are reached once; every other point of the pieces is read, positively,
below the top or about the arc.

## Main definitions

* `FarTopology.ConformalBlocks.SeamDiscs.cover`: the map of the pieces.
* `IsEdge`: the edge points of the pieces.

## Main results

* `surjective_cover`, `isLocalHomeomorph_cover`, `edge_or_reads`, `eq_of_isEdge`.
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open BordismB.BicollarCut (Collar collarDiffeo)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.SeamDiscs

open HandlePieces

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} (K : SeamDiscs G)

/-- The squeezed height in the lower collar is less than this. -/
theorem bottomWidth_pos : (0 : ℝ) < 1 / 2 := by norm_num

/-- The squeezed depth in the upper collar is less than this. -/
theorem topWidth_pos' : (0 : ℝ) < 1 / 8 := by norm_num

/-- The collar of the bottom. -/
def bottomMap (u : Collar S.surface) : K.Space :=
  uncurry K.place (collarPush (1 / 2) bottomWidth_pos u)

/-- The collar of the top. -/
def topMap (u : Collar S'.surface) : K.Space :=
  uncurry K.top (collarPush (1 / 8) topWidth_pos' u)

/-- The slab in the space. -/
def slabMap (u : slab S) : K.Space :=
  uncurry K.place (slabVal u)

/-- The tube in the space. -/
def tubeMap (u : tube) : K.Space :=
  K.arc (tubeVal u)

/-- The map of the pieces onto the space. -/
def cover : Pieces S S' → K.Space :=
  Sum.elim (Sum.elim K.bottomMap K.topMap) (Sum.elim K.slabMap K.tubeMap)

/-- A point of the upper collar lies near the top. -/
theorem exists_top_eq_place {η : ℝ} (hη : 0 ≤ η) (y : S'.surface.carrier) :
    ∃ t x, t ∈ Icc (1 - η) 1 ∧ K.top η y = K.place t x := by
  by_cases hc : y ∈ range K.coord
  · obtain ⟨ζ, rfl⟩ := hc
    obtain ⟨x, hx, -⟩ := K.exists_slitValue_eq hη ζ
    exact ⟨_, x, ⟨by linarith [HandleSlit.abs_side_le hη ζ.re],
      by linarith [abs_nonneg (HandleSlit.side η ζ.re)]⟩, (K.top_coord η ζ).trans hx⟩
  · exact ⟨1 - η, _, ⟨le_rfl, by linarith⟩, K.top_of_notMem η hc⟩

/-- The two collars do not meet. -/
theorem bottomMap_ne_topMap (u : Collar S.surface) (v : Collar S'.surface) :
    K.bottomMap u ≠ K.topMap v := by
  intro h
  obtain ⟨h0, h1⟩ := fst_collarPush_mem (c := 1 / 2) (hc := bottomWidth_pos) u
  obtain ⟨h2, h3⟩ := fst_collarPush_mem (c := 1 / 8) (hc := topWidth_pos') v
  obtain ⟨t, x, ⟨ht, ht'⟩, e⟩ := K.exists_top_eq_place h2 (collarPush (1 / 8) topWidth_pos' v).2
  have := (K.eq_of_place_eq ⟨h0, by linarith⟩ ⟨by linarith, ht'⟩ (by linarith)
    (h.trans e)).1
  linarith

/-- The lower collar is injective. -/
theorem injective_bottomMap : Injective K.bottomMap := by
  intro u v h
  have hu := fst_collarPush_mem (c := 1 / 2) (hc := bottomWidth_pos) u
  have hv := fst_collarPush_mem (c := 1 / 2) (hc := bottomWidth_pos) v
  obtain ⟨e, e'⟩ := K.eq_of_place_eq ⟨hu.1, by linarith [hu.2]⟩ ⟨hv.1, by linarith [hv.2]⟩
    (by linarith [hu.2]) h
  exact injective_collarPush (Prod.ext e e')

/-- The upper collar is injective. -/
theorem injective_topMap : Injective K.topMap := by
  intro u v h
  have hu := fst_collarPush_mem (c := 1 / 8) (hc := topWidth_pos') u
  have hv := fst_collarPush_mem (c := 1 / 8) (hc := topWidth_pos') v
  exact injective_collarPush
    (K.injOn_top ⟨⟨hu.1, hu.2.le⟩, trivial⟩ ⟨⟨hv.1, hv.2.le⟩, trivial⟩ h)

/-- The point of a tube as a point of the cylinder. -/
theorem arc_eq_place (v : ℝ × ℂ) :
    K.arc v = K.place (1 - |v.1 - 1|) (K.arcSide v).2 := by
  rw [K.arc_eq_place_arcSide]
  exact congrArg (fun t => K.place t (K.arcSide v).2) (K.fst_arcSide v)

/-- A point of the top outside the open unit discs is reached by the edge of the top. -/
theorem exists_top_zero_of_notMem {x : S.surface.carrier} (hP : x ∉ K.P '' ball 0 1)
    (hQ : x ∉ K.Q '' ball 0 1) : ∃ y, K.top 0 y = K.place 1 x := by
  have key : ∀ γ, 0 < γ → γ ≤ 1 / 8 → ∃ η y, 0 ≤ η ∧ η < γ ∧ K.top η y = K.place 1 x := by
    intro γ hγ hγ'
    have hsub : closedBall (0 : ℂ) (1 - γ / 4) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
    obtain ⟨η, y, h0, h1, e⟩ := K.exists_top_eq hγ hγ' (b := 0) le_rfl (by linarith)
      (fun h => hP (image_mono hsub h)) fun h => hQ (image_mono hsub h)
    exact ⟨η, y, h0, h1, by rw [e, sub_zero]⟩
  obtain ⟨η, y, h0, h1, e⟩ := key _ topWidth_pos' le_rfl
  rcases h0.eq_or_lt with rfl | h
  · exact ⟨y, e⟩
  obtain ⟨ξ, y', h2, h3, e'⟩ := key η h h1.le
  have := congrArg Prod.fst (K.injOn_top (x₁ := (η, y)) (x₂ := (ξ, y')) ⟨⟨h0, h1.le⟩, trivial⟩
    ⟨⟨h2, by linarith⟩, trivial⟩ (e.trans e'.symm))
  simp only at this
  linarith

/-- **The pieces cover the space.** -/
theorem surjective_cover : Surjective K.cover := by
  intro w
  obtain ⟨t, ⟨h0, h1⟩, x, rfl⟩ := K.exists_place_eq w
  rcases h0.eq_or_lt with rfl | h0'
  · refine ⟨Sum.inl (Sum.inl (collarDiffeo S.surface (Manifold.halfLineMk 0, x))), ?_⟩
    show uncurry K.place (collarPush _ _ _) = _
    rw [collarPush_collarDiffeo le_rfl (by norm_num)]
    rfl
  rcases h1.lt_or_eq with h1' | rfl
  · obtain ⟨u, hu⟩ := exists_slabVal_eq (v := (t, x)) ⟨h0', h1'⟩
    exact ⟨Sum.inr (Sum.inl u), congrArg (uncurry K.place) hu⟩
  by_cases hP : x ∈ K.P '' ball 0 1
  · obtain ⟨z, hz, rfl⟩ := hP
    obtain ⟨u, hu⟩ := exists_tubeVal_eq (v := (1, z)) ⟨⟨one_pos, one_lt_two⟩, hz⟩
    refine ⟨Sum.inr (Sum.inr u), ?_⟩
    show K.arc (tubeVal u) = _
    rw [hu, K.arc_of_le le_rfl]
  by_cases hQ : x ∈ K.Q '' ball 0 1
  · obtain ⟨z, hz, rfl⟩ := hQ
    obtain ⟨u, hu⟩ := exists_tubeVal_eq (v := (1, conj z))
      ⟨⟨one_pos, one_lt_two⟩, by simpa using hz⟩
    refine ⟨Sum.inr (Sum.inr u), ?_⟩
    show K.arc (tubeVal u) = _
    rw [hu, K.arc_of_le le_rfl, K.place_one_eq (by simpa using (mem_ball_zero_iff.1 hz).le)]
    simp
  obtain ⟨y, hy⟩ := K.exists_top_zero_of_notMem hP hQ
  refine ⟨Sum.inl (Sum.inr (collarDiffeo S'.surface (Manifold.halfLineMk 0, y))), ?_⟩
  show uncurry K.top (collarPush _ _ _) = _
  rw [collarPush_collarDiffeo le_rfl (by norm_num)]
  exact hy

/-- The points of the two edges of the pieces. -/
def IsEdge (a : Pieces S S') : Prop :=
  Sum.elim (Sum.elim (fun u => (collarPush (1 / 2) bottomWidth_pos u).1 = 0)
    fun v => (collarPush (1 / 8) topWidth_pos' v).1 = 0) (fun _ => False) a

/-- **Points of the edges are reached once.** -/
theorem eq_of_isEdge {a b : Pieces S S'} (ha : IsEdge a) (h : K.cover a = K.cover b) : a = b := by
  rcases a with (u | v) | w
  · have h0 : (collarPush (1 / 2) bottomWidth_pos u).1 = 0 := ha
    have hu : K.cover (Sum.inl (Sum.inl u)) = K.place 0 (collarPush _ bottomWidth_pos u).2 :=
      congrArg (fun t => K.place t (collarPush _ bottomWidth_pos u).2) h0
    rcases b with (u' | v') | (w' | w')
    · rw [K.injective_bottomMap h]
    · exact absurd h (K.bottomMap_ne_topMap u v')
    · obtain ⟨⟨t0, t1⟩, -⟩ := slabVal_mem w'
      exact absurd (K.eq_of_place_eq (left_mem_Icc.2 zero_le_one) ⟨t0.le, t1.le⟩ one_pos
        (hu.symm.trans h)).1 t0.ne
    · obtain ⟨⟨t0, t1⟩, -⟩ := tubeVal_mem w'
      have hlt : |(tubeVal w').1 - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have := (K.eq_of_place_eq (left_mem_Icc.2 zero_le_one)
        ⟨by linarith, by linarith [abs_nonneg ((tubeVal w').1 - 1)]⟩ one_pos
        (hu.symm.trans (h.trans (K.arc_eq_place _)))).1
      linarith
  · obtain ⟨x, hx, hxP, hxQ⟩ := K.exists_top_zero_eq (collarPush (1 / 8) topWidth_pos' v).2
    have h0 : (collarPush (1 / 8) topWidth_pos' v).1 = 0 := ha
    have hv : K.cover (Sum.inl (Sum.inr v)) = K.place 1 x :=
      (congrArg (fun t => K.top t (collarPush _ topWidth_pos' v).2) h0).trans hx
    rcases b with (u' | v') | (w' | w')
    · exact absurd h.symm (K.bottomMap_ne_topMap u' v)
    · rw [K.injective_topMap h]
    · obtain ⟨⟨t0, t1⟩, -⟩ := slabVal_mem w'
      exact absurd (K.eq_of_place_eq ⟨t0.le, t1.le⟩ (right_mem_Icc.2 zero_le_one) t1
        (h.symm.trans hv)).1 t1.ne
    · obtain ⟨⟨t0, t1⟩, hz⟩ := tubeVal_mem w'
      have hlt : |(tubeVal w').1 - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      rcases eq_or_ne (tubeVal w').1 1 with e | e
      · have h1 : K.arc (tubeVal w') = K.place 1 (K.P (tubeVal w').2) := by
          rw [K.arc_of_le e.le, e]
        exfalso
        rcases (K.place_eq_iff (right_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) _ _).1
          (hv.symm.trans (h.trans h1)) with ⟨-, e'⟩ | ⟨-, -, z, hz', ⟨-, e'⟩ | ⟨rfl, e'⟩⟩
        · exact hxP ⟨_, hz, e'.symm⟩
        · exact K.P_ne_Q _ _ e'
        · exact hxQ ⟨_, by rw [mem_ball_zero_iff, Complex.norm_conj, ← K.injective_P e']
                           exact mem_ball_zero_iff.1 hz, rfl⟩
      · have := (K.eq_of_place_eq ⟨by linarith, by linarith [abs_nonneg ((tubeVal w').1 - 1)]⟩
          (right_mem_Icc.2 zero_le_one) (by linarith [abs_pos.2 (sub_ne_zero.2 e)])
          (((K.arc_eq_place _).symm.trans h.symm).trans hv)).1
        exact absurd this (by linarith [abs_pos.2 (sub_ne_zero.2 e)])
  · exact ha.elim

/-- Being read below the top. -/
abbrev ReadsBody (a : Pieces S S') : Prop :=
  Reads (pieceOrientation S S') (Manifold.lineOrientation.prod S.surface.orientation)
    (uncurry K.place) (Ioo 0 1 ×ˢ univ) K.cover a

/-- Being read about the middle of the arc. -/
abbrev ReadsArc (a : Pieces S S') : Prop :=
  Reads (pieceOrientation S S') (Manifold.lineOrientation.prod planeOrientation)
    K.arc ({(1 : ℝ)} ×ˢ ball (0 : ℂ) 1) K.cover a

/-- Off its edge the lower collar is read below the top. -/
theorem readsBody_bottom {u : Collar S.surface}
    (hu : 0 < (collarPush (1 / 2) bottomWidth_pos u).1) : K.ReadsBody (Sum.inl (Sum.inl u)) := by
  refine Reads.inl (Reads.inl ⟨collarPush (1 / 2) bottomWidth_pos, ?_, ?_,
    (regular_collarPush hu).1, (regular_collarPush hu).2⟩)
  · exact ⟨⟨hu, by linarith [(fst_collarPush_mem (c := 1 / 2) (hc := bottomWidth_pos) u).2]⟩,
      trivial⟩
  · exact Eventually.of_forall fun _ => rfl

/-- Off its edge the upper collar is read below the top or about the arc. -/
theorem reads_top {v : Collar S'.surface} (hv : 0 < (collarPush (1 / 8) topWidth_pos' v).1) :
    K.ReadsBody (Sum.inl (Sum.inr v)) ∨ K.ReadsArc (Sum.inl (Sum.inr v)) := by
  obtain ⟨hd, hp⟩ := regular_collarPush hv
  have hlt := (fst_collarPush_mem (c := 1 / 8) (hc := topWidth_pos') v).2
  have hev : ∀ᶠ z in 𝓝 v, 0 < (collarPush (1 / 8) topWidth_pos' z).1 :=
    (continuous_fst.comp continuous_collarPush).continuousAt.eventually (lt_mem_nhds hv)
  rcases em ((collarPush (1 / 8) topWidth_pos' v).2 ∈ range G.seam) with hy | hy
  · obtain ⟨g, hg1, hg2, hge, hgd, hgp⟩ := K.exists_seamPoint hv hlt hy
    refine Or.inr (Reads.inl (Reads.inr ⟨g ∘ collarPush (1 / 8) topWidth_pos', ?_, ?_,
      IsLocalDiffeomorphAt.comp _ _ hd hgd, ?_⟩))
    · exact ⟨hg1, mem_ball_zero_iff.2 hg2⟩
    · exact continuous_collarPush.continuousAt.eventually hge
    · exact Manifold.Orientation.preservesAt_neg_left_iff.2
        (Manifold.Orientation.PreservesAt.comp (g := g)
          (f := collarPush (1 / 8) topWidth_pos') hgp hp (hgd.mdifferentiableAt (by simp))
          (hd.mdifferentiableAt (by simp)))
  · obtain ⟨hgd, hgp⟩ := K.topPoint_regular hv hlt hy
    refine Or.inl (Reads.inl (Reads.inr ⟨K.topPoint ∘ collarPush (1 / 8) topWidth_pos', ?_, ?_,
      IsLocalDiffeomorphAt.comp _ _ hd hgd, ?_⟩))
    · exact ⟨K.fst_topPoint_mem hv (by linarith) hy, trivial⟩
    · filter_upwards [hev] with z hz
      exact K.top_eq_place hz _
    · exact Manifold.Orientation.preservesAt_neg_left_iff.2
        (Manifold.Orientation.PreservesAt.comp (g := K.topPoint)
          (f := collarPush (1 / 8) topWidth_pos') hgp hp (hgd.mdifferentiableAt (by simp))
          (hd.mdifferentiableAt (by simp)))

/-- The slab is read below the top. -/
theorem readsBody_slab (u : slab S) : K.ReadsBody (Sum.inr (Sum.inl u)) :=
  Reads.inr (Reads.inl ⟨slabVal, slabVal_mem u, Eventually.of_forall fun _ => rfl,
    regular_slabVal u, Manifold.Orientation.preserves_comap _ _ _ _ u⟩)

/-- The tube is read below the top or about the arc. -/
theorem reads_tube (u : tube) :
    K.ReadsBody (Sum.inr (Sum.inr u)) ∨ K.ReadsArc (Sum.inr (Sum.inr u)) := by
  obtain ⟨⟨t0, t1⟩, hz⟩ := tubeVal_mem u
  have hd := regular_tubeVal u
  have hp : tubeOrientation.PreservesAt (Manifold.lineOrientation.prod planeOrientation)
      tubeVal u := Manifold.Orientation.preserves_comap _ _ _ _ u
  rcases eq_or_ne (tubeVal u).1 1 with e | e
  · exact Or.inr (Reads.inr (Reads.inr ⟨tubeVal, ⟨e, hz⟩, Eventually.of_forall fun _ => rfl,
      hd, hp⟩))
  · refine Or.inl (Reads.inr (Reads.inr ⟨K.arcSide ∘ tubeVal, ?_, ?_,
      IsLocalDiffeomorphAt.comp _ _ hd (K.arcSide_regular e).1, ?_⟩))
    · have hlt : |(tubeVal u).1 - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have hpos := abs_pos.2 (sub_ne_zero.2 e)
      refine ⟨?_, trivial⟩
      show (K.arcSide (tubeVal u)).1 ∈ Ioo (0 : ℝ) 1
      rw [K.fst_arcSide]
      exact ⟨by linarith, by linarith⟩
    · exact Eventually.of_forall fun z => K.arc_eq_place_arcSide (tubeVal z)
    · exact (K.arcSide_regular e).2.comp hp ((K.arcSide_regular e).1.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))

/-- **Every point of the pieces is on an edge or is read.** -/
theorem edge_or_reads (a : Pieces S S') : IsEdge a ∨ K.ReadsBody a ∨ K.ReadsArc a := by
  rcases a with (u | v) | (u | u)
  · rcases (fst_collarPush_mem (c := 1 / 2) (hc := bottomWidth_pos) u).1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (K.readsBody_bottom h))
  · rcases (fst_collarPush_mem (c := 1 / 8) (hc := topWidth_pos') v).1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (K.reads_top h)
  · exact Or.inr (Or.inl (K.readsBody_slab u))
  · exact Or.inr (K.reads_tube u)

/-- Below the top the coordinates are injective. -/
theorem injOn_place : InjOn (uncurry K.place) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun _ hv _ hw h =>
  (fun e => Prod.ext e.1 e.2)
    (K.eq_of_place_eq (Ioo_subset_Icc_self hv.1) (Ioo_subset_Icc_self hw.1) hv.1.2 h)

/-- Near points read in the coordinates the map of the pieces is open. -/
theorem image_cover_mem_nhds {a : Pieces S S'} (ha : K.ReadsBody a ∨ K.ReadsArc a)
    {s : Set (Pieces S S')} (hs : s ∈ 𝓝 a) : K.cover '' s ∈ 𝓝 (K.cover a) := by
  rcases ha with ha | ha
  · exact ha.image_mem_nhds (isOpen_Ioo.prod isOpen_univ)
      (fun O hO hsub => K.isOpen_image_place hO hsub) hs
  · exact (ha.mono (prod_mono (singleton_subset_iff.2
      (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 from ⟨one_pos, one_lt_two⟩)) subset_rfl)
      ).image_mem_nhds (isOpen_Ioo.prod isOpen_ball)
      (fun O hO hsub => K.isOpen_image_arc hO hsub) hs

/-- The lower collar is open. -/
theorem image_bottomMap_mem_nhds (u : Collar S.surface) {s : Set (Collar S.surface)}
    (hs : s ∈ 𝓝 u) : K.bottomMap '' s ∈ 𝓝 (K.bottomMap u) := by
  rcases (fst_collarPush_mem (c := 1 / 2) (hc := bottomWidth_pos) u).1.eq_or_lt with h | h
  · set x := (collarPush (1 / 2) bottomWidth_pos u).2 with hx
    have hu : collarDiffeo S.surface (Manifold.halfLineMk 0, x) = u :=
      collarDiffeo_eq_of_edge h.symm
    have hm : K.bottomMap u = K.place 0 x := congrArg (fun t => K.place t x) h.symm
    rw [hm]
    refine K.mem_nhds_place fun t ht x' he => ?_
    obtain ⟨rfl, rfl⟩ :=
      K.eq_of_place_eq (left_mem_Icc.2 zero_le_one) ht one_pos he.symm
    have hcont : ContinuousAt (fun a : ℝ × S.surface.carrier =>
        collarDiffeo S.surface (Manifold.halfLineMk a.1, a.2)) (0, x) :=
      ((collarDiffeo S.surface).continuous.comp ((Manifold.continuous_halfLineMk.comp
        continuous_fst).prodMk continuous_snd)).continuousAt
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hcont.preimage_mem_nhds (by rw [hu]; exact hs))),
      mem_nhdsWithin_of_mem_nhds ((continuous_fst.continuousAt (x := ((0 : ℝ), x))).eventually
        (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))] with a ha ha' ha''
    refine ⟨_, ha', ?_⟩
    rw [bottomMap, collarPush_collarDiffeo ha.1.1 (by linarith)]
  · rw [show K.bottomMap '' s = K.cover '' ((Sum.inl ∘ Sum.inl) '' s) from
      (image_image K.cover (Sum.inl ∘ Sum.inl) s).symm]
    refine K.image_cover_mem_nhds (Or.inl (K.readsBody_bottom h)) ?_
    exact (IsOpenEmbedding.inl.comp IsOpenEmbedding.inl).isOpenMap.image_mem_nhds hs

/-- The upper collar is open. -/
theorem image_topMap_mem_nhds (v : Collar S'.surface) {s : Set (Collar S'.surface)}
    (hs : s ∈ 𝓝 v) : K.topMap '' s ∈ 𝓝 (K.topMap v) := by
  rcases (fst_collarPush_mem (c := 1 / 8) (hc := topWidth_pos') v).1.eq_or_lt with h | h
  · set y := (collarPush (1 / 8) topWidth_pos' v).2 with hy
    have hv : collarDiffeo S'.surface (Manifold.halfLineMk 0, y) = v :=
      collarDiffeo_eq_of_edge h.symm
    have hm : K.topMap v = K.top 0 y := congrArg (fun t => K.top t y) h.symm
    set f := fun a : ℝ × S'.surface.carrier =>
      collarDiffeo S'.surface (Manifold.halfLineMk a.1, a.2)
    set N := f ⁻¹' interior s
    have hN : IsOpen N := isOpen_interior.preimage ((collarDiffeo S'.surface).continuous.comp
      ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))
    have hyN : (0, y) ∈ N := by
      show collarDiffeo S'.surface _ ∈ interior s
      rw [hv]
      exact mem_interior_iff_mem_nhds.2 hs
    set C : Set (ℝ × S'.surface.carrier) := Icc (0 : ℝ) (1 / 32) ×ˢ univ \ N
    have hC : IsClosed (uncurry K.top '' C) :=
      (((isCompact_Icc.prod isCompact_univ).diff hN).image_of_continuousOn
        (K.continuousOn_top.mono fun a ha =>
          ⟨⟨ha.1.1.1, by linarith [ha.1.1.2]⟩, trivial⟩)).isClosed
    have hnot : K.top 0 y ∉ uncurry K.top '' C := by
      rintro ⟨a, ha, e⟩
      refine ha.2 ?_
      rw [K.injOn_top (x₁ := a) (x₂ := (0, y)) ⟨⟨ha.1.1.1, by linarith [ha.1.1.2]⟩, trivial⟩
        ⟨⟨le_rfl, by norm_num⟩, trivial⟩ e]
      exact hyN
    rw [hm]
    filter_upwards [K.image_top_mem_nhds (γ := 1 / 32) (by norm_num) (by norm_num) y,
      hC.isOpen_compl.mem_nhds hnot] with w hw hw'
    obtain ⟨a, ha, rfl⟩ := hw
    have haN : a ∈ N := by_contra fun hn => hw' ⟨a, ⟨⟨⟨ha.1.1, ha.1.2.le⟩, trivial⟩, hn⟩, rfl⟩
    refine ⟨f a, interior_subset haN, ?_⟩
    show uncurry K.top (collarPush _ _ _) = _
    rw [collarPush_collarDiffeo ha.1.1 (by linarith [ha.1.2])]
  · rw [show K.topMap '' s = K.cover '' ((Sum.inl ∘ Sum.inr) '' s) from
      (image_image K.cover (Sum.inl ∘ Sum.inr) s).symm]
    refine K.image_cover_mem_nhds (K.reads_top h) ?_
    exact (IsOpenEmbedding.inl.comp IsOpenEmbedding.inr).isOpenMap.image_mem_nhds hs

/-- **The pieces map to the space by a local homeomorphism.** -/
theorem isLocalHomeomorph_cover : IsLocalHomeomorph K.cover := by
  have hopen : ∀ {A : Type} [TopologicalSpace A] (f : A → K.Space),
      (∀ x, ∀ s ∈ 𝓝 x, f '' s ∈ 𝓝 (f x)) → IsOpenMap f := fun f h O hO =>
    isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact h x O (hO.mem_nhds hx))
  refine Manifold.isLocalHomeomorph_sumElim (Manifold.isLocalHomeomorph_sumElim ?_ ?_)
    (Manifold.isLocalHomeomorph_sumElim ?_ ?_)
  · exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (K.continuous_place.comp continuous_collarPush) K.injective_bottomMap
      (hopen _ fun u _ hs => K.image_bottomMap_mem_nhds u hs)).isLocalHomeomorph
  · refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (K.continuousOn_top.comp_continuous continuous_collarPush fun v => ⟨?_, trivial⟩)
      K.injective_topMap
      (hopen _ fun v _ hs => K.image_topMap_mem_nhds v hs)).isLocalHomeomorph
    exact Ico_subset_Icc_self (fst_collarPush_mem v)
  · refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (K.continuous_place.comp (continuous_iff_continuousAt.2 fun u =>
        (regular_slabVal u).contMDiffAt.continuousAt))
      (fun u v h => injective_slabVal (K.injOn_place (slabVal_mem u) (slabVal_mem v) h))
      fun O hO => ?_).isLocalHomeomorph
    rw [image_comp]
    exact K.isOpen_image_place (IsLocalDiffeomorph.isOpenMap regular_slabVal O hO)
      (image_subset_iff.2 fun u _ => slabVal_mem u)
  · refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (K.continuousOn_arc.comp_continuous (continuous_iff_continuousAt.2 fun u =>
        (regular_tubeVal u).contMDiffAt.continuousAt) fun u =>
          ⟨trivial, ball_subset_closedBall (tubeVal_mem u).2⟩)
      (fun u v h => injective_tubeVal (K.injOn_arc (tubeVal_mem u) (tubeVal_mem v) h))
      fun O hO => ?_).isLocalHomeomorph
    rw [image_comp]
    exact K.isOpen_image_arc (IsLocalDiffeomorph.isOpenMap regular_tubeVal O hO)
      (image_subset_iff.2 fun u _ => tubeVal_mem u)

/-- **Points with one image are joined by positive transitions.** -/
theorem exists_transition_cover {a b : Pieces S S'} (h : K.cover a = K.cover b) :
    ∃ φ : Pieces S S' → Pieces S S', ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ φ a ∧ φ a = b ∧
      (∀ᶠ z in 𝓝 a, K.cover (φ z) = K.cover z) ∧
      (pieceOrientation S S').PreservesAt (pieceOrientation S S') φ a := by
  have hcross : ∀ {a b : Pieces S S'}, K.ReadsBody a → K.ReadsArc b → K.cover a ≠ K.cover b := by
    intro a b ha hb he
    obtain ⟨v, hv, e⟩ := ha.exists_eq
    obtain ⟨w, ⟨hw, -⟩, e'⟩ := hb.exists_eq
    rw [e, e', K.arc_eq_place, mem_singleton_iff.1 hw, sub_self, abs_zero, sub_zero] at he
    exact absurd (K.eq_of_place_eq (Ioo_subset_Icc_self hv.1) (right_mem_Icc.2 zero_le_one)
      hv.1.2 he).1 hv.1.2.ne
  by_cases hab : a = b
  · subst hab
    exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl,
      Manifold.Orientation.preservesAt_id _ _⟩
  rcases K.edge_or_reads a with ha | ha
  · exact absurd (K.eq_of_isEdge ha h) hab
  rcases K.edge_or_reads b with hb | hb
  · exact absurd (K.eq_of_isEdge hb h.symm).symm hab
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ha.exists_transition hb K.injOn_place h
  · exact absurd h (hcross ha hb)
  · exact absurd h.symm (hcross hb ha)
  · exact ha.exists_transition hb
      (K.injOn_arc.mono (prod_mono (singleton_subset_iff.2
      (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 from ⟨one_pos, one_lt_two⟩)) subset_rfl)) h

end FarTopology.ConformalBlocks.SeamDiscs

end

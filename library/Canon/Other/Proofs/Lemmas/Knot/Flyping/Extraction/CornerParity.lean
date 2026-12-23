import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.RimDegree
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteSurface
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCoords

/-!
# The parity at the end of an edge of the link

Near the end of a vertical arc two strips make the cells: a white one lies in the vertical plane
of the link and the arc, a black one leaves the arc to opposite sides of this plane. A connected
set off the cells next to the arc lies in the sector told by the white and the black triangle
that it borders, so the parity on the horizontal side of the link is that of one sector: zero at
an over end.

## Main definitions

* `Canon.Flyping.FrameCells.CornerGerm`: the two strips near the end of an arc.

## Main results

* `Canon.Flyping.FrameCells.exists_subset_upper_or_lower`: the sector of a set next to the arc.
* `Canon.Flyping.FrameCells.CornerGerm.eventually_parity_over`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] {S : FrameCells F E}

/-- **The sector of a set next to an arc.** Near an inner point of a vertical arc a connected set
off the cells that borders an axis triangle of a white corner and one of the black corner at it,
or at the other one, lies in the sector above, respectively below, that corner. -/
theorem exists_subset_upper_or_lower {c : C} {f : Finset E}
    (hf : f ∈ chainEdges (S.axis c) (S.axisLength c)) {y : E} (hy : y ∈ openFace f) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ ∀ B ⊆ U, IsPreconnected B → Disjoint B S.space →
      ∀ (b σ : Bool), ∀ t ∈ S.white (c, b), f ⊆ t → ∀ m ∈ openFace t, m ∈ closure B →
        ∀ t' ∈ S.black (c, if σ then b else !b), f ⊆ t' → ∀ m' ∈ openFace t', m' ∈ closure B →
          B ⊆ if σ then S.upper (c, b) else S.lower (c, b) := by
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 (S.near_axis c f hf y hy)
  refine ⟨U, hUo, hyU, fun B hBU hB hBs b σ t ht hft m hm hmB t' ht' hft' m' hm' hmB' => ?_⟩
  have hns : ∀ {z τ}, z ∈ B → τ ∈ S.triangles → z ∉ convexHull ℝ (τ : Set E) :=
    fun hz hτ h => Set.disjoint_left.1 hBs hz (Set.mem_iUnion₂.2 ⟨_, hτ, h⟩)
  -- the witnesses of the two triangles
  obtain ⟨V, hV, hVo, hmV⟩ := eventually_nhds_iff.1 (S.near_white (c, b) f hf t ht hft m hm)
  obtain ⟨z, hzV, hzB⟩ := mem_closure_iff.1 hmB V hVo hmV
  have hz : z ∈ S.upper (c, b) ∨ z ∈ S.lower (c, b) :=
    (hV z hzV).resolve_left (hns hzB ((S.mem_triangles t).2 (.inl ⟨_, ht⟩)))
  obtain ⟨V', hV', hVo', hmV'⟩ :=
    eventually_nhds_iff.1 (S.near_black (c, if σ then b else !b) f hf t' ht' hft' m' hm')
  obtain ⟨z', hzV', hzB'⟩ := mem_closure_iff.1 hmB' V' hVo' hmV'
  have hz' := (hV' z' hzV').resolve_left (hns hzB' ((S.mem_triangles t').2 (.inr ⟨_, ht'⟩)))
  -- the set lies in one of the four sectors
  have hsub : B ⊆ (S.upper (c, b) ∪ S.upper (c, !b)) ∪ (S.lower (c, b) ∪ S.lower (c, !b)) := by
    intro w hw
    rcases hU w (hBU hw) with ⟨τ, hτ, hwτ⟩ | ⟨b', h | h⟩
    · exact absurd hwτ (hns hw hτ)
    · rcases Bool.eq_or_eq_not b' b with rfl | rfl
      exacts [.inl (.inl h), .inl (.inr h)]
    · rcases Bool.eq_or_eq_not b' b with rfl | rfl
      exacts [.inr (.inl h), .inr (.inr h)]
  have hpar : Disjoint (S.upper (c, b) ∪ S.upper (c, !b))
      (S.lower (c, b) ∪ S.lower (c, !b)) := by
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    have h0 : S.parity w = 0 := hw.elim (S.parity_upper _ w) (S.parity_upper _ w)
    have h1 : S.parity w = 1 := hw'.elim (S.parity_lower _ w) (S.parity_lower _ w)
    simp [h0] at h1
  have hup := Set.disjoint_left.1 (S.disjoint_upper (c, b))
  have hlo := Set.disjoint_left.1 (S.disjoint_lower (c, b))
  have hul : ∀ {k k' w}, w ∈ S.upper k → w ∉ S.lower k' := fun hw hw' => by
    simpa [S.parity_upper _ _ hw] using S.parity_lower _ _ hw'
  simp only [Frame.flip_apply] at hup hlo
  have hz'' : z' ∈ S.upper (c, if σ then b else !b) ∨ z' ∈ S.lower (c, if σ then !b else b) := by
    cases σ <;> simpa using hz'
  rcases hB.subset_or_subset ((S.isOpen_upper _).union (S.isOpen_upper _))
    ((S.isOpen_lower _).union (S.isOpen_lower _)) hpar hsub with h | h
  · rcases hB.subset_or_subset (S.isOpen_upper _) (S.isOpen_upper _)
      (S.disjoint_upper (c, b)) h with h | h
    · cases σ
      · rcases hz'' with h' | h'
        · exact absurd h' (hup (h hzB'))
        · exact absurd h' (hul (h hzB'))
      · exact h
    · rcases hz with h' | h'
      · exact absurd (h hzB) (hup h')
      · exact absurd h' (hul (h hzB))
  · rcases hB.subset_or_subset (S.isOpen_lower _) (S.isOpen_lower _)
      (S.disjoint_lower (c, b)) h with h | h
    · cases σ
      · exact h
      · rcases hz'' with h' | h'
        · exact absurd (h hzB') (hul h')
        · exact absurd h' (hlo (h hzB'))
    · rcases hz with h' | h'
      · exact absurd (h hzB) (hul h')
      · exact absurd (h hzB) (hlo h')

/-- **A connected part of the white surface off the black one** lies in one white face; when it
reaches an edge of the link and a vertical arc, the triangles at the arc that it enters belong to
the white face of that edge. -/
theorem exists_white_triangle_at_axis {A : Set E} (hA : IsPreconnected A)
    (hAw : ∀ z ∈ A, ∃ k, ∃ t ∈ S.white k, z ∈ convexHull ℝ (t : Set E))
    (hAb : ∀ z ∈ A, ∀ k, ∀ t ∈ S.black k, z ∉ convexHull ℝ (t : Set E))
    {k : C × Bool} {e : Finset E} (he : e ∈ chainEdges (S.link k) (S.linkLength k)) {q : E}
    (hq : q ∈ openFace e) (hqA : q ∈ closure A) {c : C} {f : Finset E}
    (hf : f ∈ chainEdges (S.axis c) (S.axisLength c)) {y : E} (hy : y ∈ openFace f)
    (hyA : y ∈ closure A) {O : Set E} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ t ∈ S.white (F.under k), f ⊆ t ∧ ∃ z ∈ A, z ∈ O ∧ z ∈ convexHull ℝ (t : Set E) := by
  classical
  have hwtri : ∀ {l t}, t ∈ S.white l → t ∈ S.triangles := fun h =>
    (S.mem_triangles _).2 (.inl ⟨_, h⟩)
  have hclosed : ∀ T : Finset (Finset E), IsClosed (⋃ t ∈ T, convexHull ℝ (t : Set E)) := fun T =>
    T.finite_toSet.isClosed_biUnion fun t _ => t.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨z₀, hz₀⟩ : A.Nonempty := closure_nonempty_iff.1 ⟨q, hqA⟩
  obtain ⟨l, t₀, ht₀, hzt₀⟩ := hAw z₀ hz₀
  -- two white faces meet on the link and the arcs only
  have hone : ∀ z ∈ A, ∀ s ∈ S.white l, z ∈ convexHull ℝ (s : Set E) → ∀ l', ∀ t ∈ S.white l',
      z ∈ convexHull ℝ (t : Set E) → t ∈ S.white l := by
    intro z hz s hs hzs l' t ht hzt
    obtain ⟨g, hg, hgne, hzg⟩ := Canon.exists_mem_openFace (E := E) (t := s ∩ t)
      (x := z) (by
        have := S.isEmbedded.convexHull_inter s (hwtri hs) t (hwtri ht)
        simp only [Set.image_id] at this
        exact this ⟨hzs, hzt⟩)
    have hgs := hg.trans inter_subset_left
    have hgt := hg.trans inter_subset_right
    have hnob : ∀ {e'}, (∃ l'', ∃ u ∈ S.black l'', e' ⊆ u) → g ⊆ e' → False :=
      fun {e'} ⟨l'', u, hu, heu⟩ hge => hAb z hz l'' u hu
        (convexHull_mono (coe_subset.2 (hge.trans heu)) (openFace_subset_convexHull g hzg))
    have hcard : g.card ≤ 3 := (card_le_card hgs).trans (S.isEmbedded.card_eq s (hwtri hs)).le
    have hpos := hgne.card_pos
    rcases (show g.card = 1 ∨ g.card = 2 ∨ g.card = 3 by omega) with h1 | h2 | h3
    · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
      rw [singleton_subset_iff] at hgs hgt
      rcases S.white_meet l l' v (mem_vertices.2 ⟨s, hs, hgs⟩) (mem_vertices.2 ⟨t, ht, hgt⟩) with
        hll | ⟨c', ⟨i, hi, rfl⟩, -, -⟩
      · rwa [white_eq hll]
      obtain ⟨e', he', hie⟩ : ∃ e' ∈ chainEdges (S.axis c') (S.axisLength c'),
          S.axis c' i ∈ e' := by
        have := S.axisLength_pos c'
        rcases Nat.lt_or_ge i (S.axisLength c') with h | h
        · exact ⟨_, mem_image_of_mem _ (mem_range.2 h), by simp⟩
        · exact ⟨_, mem_image_of_mem _ (mem_range.2 (Nat.sub_lt this one_pos)), by
            rw [show i = S.axisLength c' - 1 + 1 by omega]; simp⟩
      obtain ⟨u, hu⟩ := card_pos.1 ((S.card_black_axis (c', false) e' he').symm ▸ Nat.one_pos)
      exact (hnob ⟨_, u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
        (singleton_subset_iff.2 hie)).elim
    · have hge : g ∈ edges S.triangles := mem_edges.2 ⟨h2, s, hwtri hs, hgs⟩
      by_cases ha : ∃ c', g ∈ chainEdges (S.axis c') (S.axisLength c')
      · obtain ⟨c', hc'⟩ := ha
        obtain ⟨u, hu⟩ := card_pos.1 ((S.card_black_axis (c', false) g hc').symm ▸ Nat.one_pos)
        exact (hnob ⟨_, u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩ subset_rfl).elim
      by_cases hl : ∃ k', g ∈ chainEdges (S.link k') (S.linkLength k')
      · obtain ⟨k', hk'⟩ := hl
        obtain ⟨u, hu⟩ := card_pos.1 ((S.card_black_link k' g hk').symm ▸ Nat.one_pos)
        exact (hnob ⟨_, u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩ subset_rfl).elim
      push Not at ha hl
      exact (S.same_face g hge ha hl s (hwtri hs) t (hwtri ht) hgs hgt l).1 hs
    · obtain rfl := eq_of_subset_of_card_le hgs
        (by rw [S.isEmbedded.card_eq s (hwtri hs), h3])
      exact eq_of_subset_of_card_le hgt
        (by rw [S.isEmbedded.card_eq t (hwtri ht), h3]) ▸ hs
  have hAl : A ⊆ ⋃ t ∈ S.white l, convexHull ℝ (t : Set E) := by
    let R := S.whiteTriangles.filter (· ∉ S.white l)
    have hcov : A ⊆ (⋃ t ∈ S.white l, convexHull ℝ (t : Set E)) ∪
        ⋃ t ∈ R, convexHull ℝ (t : Set E) := fun z hz => by
      obtain ⟨l', t, ht, hzt⟩ := hAw z hz
      by_cases h : t ∈ S.white l
      · exact .inl (Set.mem_iUnion₂.2 ⟨t, h, hzt⟩)
      · exact .inr (Set.mem_iUnion₂.2
          ⟨t, mem_filter.2 ⟨mem_whiteTriangles.2 ⟨l', ht⟩, h⟩, hzt⟩)
    have hdis : A ∩ ((⋃ t ∈ S.white l, convexHull ℝ (t : Set E)) ∩
        ⋃ t ∈ R, convexHull ℝ (t : Set E)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, h, h'⟩ => ?_
      obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 h'
      obtain ⟨hw, hnot⟩ := mem_filter.1 ht
      obtain ⟨l', hl'⟩ := mem_whiteTriangles.1 hw
      exact hnot (hone z hz s hs hzs l' t hl' hzt)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _ (hclosed (S.white l)) (hclosed R)
      hcov hdis with h | h
    · exact h
    · obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 (h hz₀)
      obtain ⟨hw, hnot⟩ := mem_filter.1 ht
      obtain ⟨l', hl'⟩ := mem_whiteTriangles.1 hw
      exact absurd (hone z₀ hz₀ t₀ ht₀ hzt₀ l' t hl' hzt) hnot
  -- the face is that of the edge of the link
  have hl : S.white l = S.white (F.under k) := by
    obtain ⟨t, ht, hqt⟩ := Set.mem_iUnion₂.1 (closure_minimal hAl (hclosed _) hqA)
    obtain ⟨u, hu⟩ := card_pos.1 ((S.card_white_link k e he).symm ▸ Nat.one_pos)
    obtain ⟨huw, heu⟩ := mem_filter.1 hu
    have het := S.isEmbedded.subset_of_mem_openFace (hwtri huw) (hwtri ht) heu subset_rfl hq hqt
    rcases S.mem_of_mem_link k e he t (hwtri ht) het with h | h
    · exact white_eq (S.white_apart l _ t ht h)
    · exact absurd h (disjoint_left.1 (S.disjoint_white_black l k) ht)
  have hnear : ∀ᶠ z in 𝓝 y, ∀ t ∈ S.triangles, z ∈ convexHull ℝ (t : Set E) →
      y ∈ convexHull ℝ (t : Set E) := (eventually_all_finset _).2 fun t _ => by
    by_cases h : y ∈ convexHull ℝ (t : Set E)
    · exact .of_forall fun _ _ => h
    · exact ((t.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.eventually_mem h).mono
        fun z hz h' => absurd h' hz
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 hnear
  obtain ⟨z, ⟨hzO, hzV⟩, hzA⟩ := mem_closure_iff.1 hyA _ (hO.inter hVo) ⟨hyO, hyV⟩
  obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 (hAl hzA)
  obtain ⟨u, hu⟩ := card_pos.1 ((S.card_white_axis (c, false) f hf).symm ▸ Nat.one_pos)
  exact ⟨t, hl ▸ ht, S.isEmbedded.subset_of_mem_openFace (hwtri (mem_filter.1 hu).1) (hwtri ht)
    (mem_filter.1 hu).2 subset_rfl hy (hV z hzV t (hwtri ht) hzt), z, hzA, hzO, hzt⟩

/-- The same for the black surface. -/
theorem exists_black_triangle_at_axis {A : Set E} (hA : IsPreconnected A)
    (hAb : ∀ z ∈ A, ∃ k, ∃ t ∈ S.black k, z ∈ convexHull ℝ (t : Set E))
    (hAw : ∀ z ∈ A, ∀ k, ∀ t ∈ S.white k, z ∉ convexHull ℝ (t : Set E))
    {k : C × Bool} {e : Finset E} (he : e ∈ chainEdges (S.link k) (S.linkLength k)) {q : E}
    (hq : q ∈ openFace e) (hqA : q ∈ closure A) {c : C} {f : Finset E}
    (hf : f ∈ chainEdges (S.axis c) (S.axisLength c)) {y : E} (hy : y ∈ openFace f)
    (hyA : y ∈ closure A) {O : Set E} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ t ∈ S.black k, f ⊆ t ∧ ∃ z ∈ A, z ∈ O ∧ z ∈ convexHull ℝ (t : Set E) := by
  obtain ⟨t, ht, h⟩ := exists_white_triangle_at_axis (S := S.mirror) hA hAb
    (fun z hz l t ht => hAw z hz _ t ht) (k := F.mirror.under.symm k) (e := e)
    (by simp only [mirror, chainEdges_rev, Equiv.apply_symm_apply]; exact he) hq hqA (c := c)
    (by simp only [mirror, chainEdges_rev]; exact hf) hy hyA hO hyO
  rw [Equiv.apply_symm_apply] at ht
  exact ⟨t, ht, h⟩

/-- The two strips at the end `x` of a vertical arc: near it the white cells are four triangles
on the link and the spoke along the arc in the vertical plane, the black ones four with tips on
opposite sides of it, and all tips are on the side of the link of the arc. -/
structure CornerGerm (S : FrameCells F E) (x : E) where
  /-- A point of the spoke along the arc. -/
  spoke : E
  /-- The points of the link on the two sides. -/
  core : Bool → E
  /-- The tips of the strip in the plane. -/
  straight : Bool → E
  /-- The tips of the strip across the plane. -/
  bent : Bool → E
  /-- A height over the link, positive towards the arc. -/
  height : E →ᴬ[ℝ] ℝ
  /-- An equation of the plane of the link and the spoke. -/
  plane : E →ᴬ[ℝ] ℝ
  /-- A coordinate along the link, zero at the spoke. -/
  along : E →ᴬ[ℝ] ℝ
  height_self : height x = 0
  height_core : ∀ b, height (core b) = 0
  height_spoke : 0 < height spoke
  height_straight : ∀ b, 0 < height (straight b)
  height_bent : ∀ b, 0 < height (bent b)
  plane_self : plane x = 0
  plane_core : ∀ b, plane (core b) = 0
  plane_spoke : plane spoke = 0
  plane_straight : ∀ b, plane (straight b) = 0
  plane_bent_false : plane (bent false) < 0
  plane_bent_true : 0 < plane (bent true)
  along_self : along x = 0
  along_spoke : along spoke = 0
  along_core_false : along (core false) < 0
  along_core_true : 0 < along (core true)
  along_straight : 0 < along (straight true)
  white_iff : ∀ᶠ z in 𝓝 x, (∃ k, ∃ t ∈ S.white k, z ∈ convexHull ℝ (t : Set E)) ↔
    ∃ b, z ∈ convexHull ℝ {x, core b, straight b} ∨ z ∈ convexHull ℝ {x, straight b, spoke}
  black_iff : ∀ᶠ z in 𝓝 x, (∃ k, ∃ t ∈ S.black k, z ∈ convexHull ℝ (t : Set E)) ↔
    ∃ b, z ∈ convexHull ℝ {x, core b, bent b} ∨ z ∈ convexHull ℝ {x, bent b, spoke}

omit [DecidableEq E] in
/-- Two triangles on a side, cut by open half spaces, make a preconnected set. -/
private theorem isPreconnected_corner {x p f a : E} {g h : E →ᴬ[ℝ] ℝ} {O : Set E}
    (hO : Convex ℝ O) {z : E} (hz₁ : z ∈ convexHull ℝ {x, p, f})
    (hz₂ : z ∈ convexHull ℝ {x, f, a}) (hzO : z ∈ O) (hgz : 0 < g z) (hhz : 0 < h z) :
    IsPreconnected {m | (m ∈ convexHull ℝ {x, p, f} ∨ m ∈ convexHull ℝ {x, f, a}) ∧
      m ∈ O ∧ 0 < g m ∧ 0 < h m} := by
  have hcut : Convex ℝ {m | m ∈ O ∧ 0 < g m ∧ 0 < h m} :=
    hO.inter (((convex_Ioi 0).affine_preimage (g : E →ᵃ[ℝ] ℝ)).inter
      ((convex_Ioi 0).affine_preimage (h : E →ᵃ[ℝ] ℝ)))
  have hpiece : ∀ {s : Set E}, IsPreconnected (convexHull ℝ s ∩ {m | m ∈ O ∧ 0 < g m ∧ 0 < h m}) :=
    fun {s} => ((convex_convexHull ℝ s).inter hcut).isPreconnected
  convert IsPreconnected.union z
    (s := convexHull ℝ {x, p, f} ∩ {m | m ∈ O ∧ 0 < g m ∧ 0 < h m})
    (t := convexHull ℝ {x, f, a} ∩ {m | m ∈ O ∧ 0 < g m ∧ 0 < h m})
    ⟨hz₁, hzO, hgz, hhz⟩ ⟨hz₂, hzO, hgz, hhz⟩ hpiece hpiece using 1
  exact Set.union_inter_distrib_right _ _ _

/-- **The parity next to a corner.** At the end of an arc with the germ, the parity on the
side of the link away from the arc is that of the sector between the white face of one side and the
black face of the other. -/
theorem CornerGerm.eventually_parity {x : E} (G : S.CornerGerm x) {c : C} {w : E}
    (hw : {x, w} ∈ chainEdges (S.axis c) (S.axisLength c))
    (hws : ∃ s : ℝ, 0 < s ∧ w = x + s • (G.spoke - x)) {k : Bool → C × Bool} {v : Bool → E}
    (hv : ∀ b, {x, v b} ∈ chainEdges (S.link (k b)) (S.linkLength (k b)))
    (hvs : ∀ b, ∃ s : ℝ, 0 < s ∧ v b = x + s • (G.core b - x)) {b₀ σ : Bool}
    (hwhite : S.white (F.under (k true)) = S.white (c, b₀))
    (hblack : S.black (k false) = S.black (c, if σ then b₀ else !b₀)) :
    ∀ᶠ z in 𝓝 x, G.height z ≤ 0 → z ∉ S.linkSet → S.parity z = if σ then 0 else 1 := by
  classical
  obtain ⟨a, p, f, g, ν, μ, l, hν, hνp, hνa, hνf, hνg, hμ, hμp, hμa, hμf, hμg, hμg', hl, hla,
    hlp', hlp, hlf, hwiff, hbiff⟩ := G
  simp only at hws hvs ⊢
  obtain ⟨sa, hsa, hwa⟩ := hws
  choose s hs hvp using hvs
  have hlpne : ∀ b, l (p b) ≠ 0 := by
    intro b; cases b
    exacts [hlp'.ne, hlp.ne']
  -- the equation of the back triangle on the negative side
  let φ : E →ᴬ[ℝ] ℝ := l + (-(l (g false)) / μ (g false)) • μ
  have hφ : ∀ z, φ z = l z + (-(l (g false)) / μ (g false)) * μ z := fun z => by simp [φ]
  have hφg : φ (g false) = 0 := by rw [hφ, div_mul_cancel₀ _ hμg.ne]; ring
  have hφ0 : ∀ {z}, μ z = 0 → φ z = l z := fun {z} h => by rw [hφ, h]; ring
  -- the link near `x` is on the two segments
  have hsmall : ∀ᶠ z in 𝓝 x, ∀ b, |l z| < s b * |l (p b)| := by
    refine eventually_all.2 fun b => ?_
    exact ((l.continuous.abs).continuousAt.eventually_lt_const (show |l x| < _ by
      rw [hl, abs_zero]; exact mul_pos (hs b) (abs_pos.2 (hlpne b))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hwiff.and (hbiff.and hsmall))
  set O := Metric.ball x r with hOdef
  have hxO : x ∈ O := Metric.mem_ball_self hr
  have hspace : ∀ z ∈ O, z ∈ S.space → 0 ≤ ν z ∧ (μ z < 0 → φ z ≤ 0) ∧
      (ν z ≤ 0 → z ∈ S.linkSet) := by
    intro z hz hzs
    have key : ∀ b (q : E), 0 < ν q →
        z ∈ convexHull ℝ {x, p b, q} ∨ z ∈ convexHull ℝ {x, q, a} →
        0 ≤ ν z ∧ (ν z ≤ 0 → z ∈ S.linkSet) := by
      intro b q hq hzq
      have hseg : z ∈ segment ℝ x (p b) → z ∈ S.linkSet := by
        rw [segment_eq_image']
        rintro ⟨θ, hθ, rfl⟩
        have hθs : θ < s b := by
          have := ((hball _ hz).2.2) b
          rw [affine_apply_add_smul, affine_contLinear_sub, hl, sub_zero, zero_add, abs_mul,
            abs_of_nonneg hθ.1] at this
          exact lt_of_mul_lt_mul_right this (abs_nonneg _)
        refine Set.mem_iUnion.2 ⟨k b, Set.mem_iUnion₂.2 ⟨_, hv b, ?_⟩⟩
        rw [coe_pair, convexHull_pair, segment_eq_image']
        exact ⟨θ / s b, ⟨div_nonneg hθ.1 (hs b).le, (div_le_one (hs b)).2 hθs.le⟩, by
          simp only [hvp b, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hs b).ne']⟩
      rcases hzq with h | h <;> obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := exists_coords_of_mem_triangle h
      · rw [affine_apply_coords ν α β hν, hνp, mul_zero, zero_add]
        refine ⟨mul_nonneg hβ hq.le, fun h0 => hseg ?_⟩
        obtain rfl : β = 0 := le_antisymm (nonpos_of_mul_nonpos_left h0 hq) hβ
        rw [segment_eq_image']
        exact ⟨α, ⟨hα, by linarith⟩, by simp⟩
      · rw [affine_apply_coords ν α β hν]
        refine ⟨by positivity, fun h0 => hseg ?_⟩
        obtain rfl : α = 0 := by nlinarith [mul_nonneg hβ hνa.le]
        obtain rfl : β = 0 := by nlinarith
        simpa using left_mem_segment ℝ x (p b)
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 hzs
    rcases (S.mem_triangles t).1 ht with hw' | hb'
    · obtain ⟨b, hb⟩ := (hball z hz).1.1 ⟨hw'.choose, t, hw'.choose_spec, hzt⟩
      refine ⟨(key b _ (hνf b) hb).1, fun hneg => absurd ?_ hneg.ne,
        (key b _ (hνf b) hb).2⟩
      rcases hb with h | h <;> obtain ⟨α, β, -, -, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
        simp [affine_apply_coords μ α β hμ, hμp, hμf, hμa]
    · obtain ⟨b, hb⟩ := (hball z hz).2.1.1 ⟨hb'.choose, t, hb'.choose_spec, hzt⟩
      refine ⟨(key b _ (hνg b) hb).1, fun hneg => ?_, (key b _ (hνg b) hb).2⟩
      cases b
      · rcases hb with h | h <;>
          obtain ⟨α, β, hα, hβ, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
          rw [affine_apply_coords φ α β (by rw [hφ0 hμ, hl])]
        · rw [hφg, mul_zero, add_zero, hφ0 (hμp false)]
          exact mul_nonpos_of_nonneg_of_nonpos hα hlp'.le
        · rw [hφg, hφ0 hμa, hla, mul_zero, mul_zero, add_zero]
      · exfalso
        rcases hb with h | h <;> obtain ⟨α, β, hα, hβ, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
          rw [affine_apply_coords μ α β hμ] at hneg <;> simp only [hμp, hμa] at hneg <;>
          nlinarith
  have hlink : S.linkSet ⊆ S.space := fun z hz => by
    obtain ⟨k', e, he, hze⟩ : ∃ k', ∃ e ∈ chainEdges (S.link k') (S.linkLength k'),
        z ∈ convexHull ℝ (e : Set E) := by simpa [linkSet] using hz
    obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_link k' e he).symm ▸ Nat.one_pos)
    exact Set.mem_iUnion₂.2 ⟨t, (S.mem_triangles t).2 (.inl ⟨_, (mem_filter.1 ht).1⟩),
      convexHull_mono (coe_subset.2 (mem_filter.1 ht).2) hze⟩
  -- the region between the plane and the back triangle, and below
  let B : Set E := O ∩ {z | μ z < 0 ∧ 0 < φ z}
  have hB : Convex ℝ B := (convex_ball x r).inter
    (((convex_Iio 0).affine_preimage (μ : E →ᵃ[ℝ] ℝ)).inter
      ((convex_Ioi 0).affine_preimage (φ : E →ᵃ[ℝ] ℝ)))
  have hBs : Disjoint B S.space := Set.disjoint_left.2 fun z hz hzs =>
    hz.2.2.not_ge ((hspace z hz.1 hzs).2.1 hz.2.1)
  have hBt : ∀ t ∈ S.triangles, Disjoint B (convexHull ℝ (t : Set E)) := fun t ht =>
    hBs.mono_right fun z hz => Set.mem_iUnion₂.2 ⟨t, ht, hz⟩
  obtain ⟨d, hμd, hνd, hφd⟩ : ∃ d : E, μ.contLinear d < 0 ∧ ν.contLinear d < 0 ∧
      0 < φ.contLinear d := by
    refine ⟨(g false - x) + (-((ν (g false) + 1) / ν a)) • (a - x) + (p true - x), ?_, ?_, ?_⟩ <;>
      simp only [map_add, map_smul, affine_contLinear_sub, hμ, hν, hμa, hμp, hνp, hφg,
        hφ0 hμ, hφ0 hμa, hφ0 (hμp _), hl, hla, smul_eq_mul, sub_zero, mul_zero, add_zero,
        zero_add, neg_mul, div_mul_cancel₀ _ hνa.ne']
    · exact hμg
    · linarith
    · exact hlp
  have hpush : ∀ (h : E →ᴬ[ℝ] ℝ) (u : E), ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (h.contLinear d < 0 → h u ≤ 0 → h (u + e • d) < 0) ∧
      (0 < h.contLinear d → 0 ≤ h u → 0 < h (u + e • d)) := fun h u => by
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [affine_apply_add_smul]
    exact ⟨fun h₁ h₂ => by nlinarith [Set.mem_Ioi.1 he],
      fun h₁ h₂ => by nlinarith [Set.mem_Ioi.1 he]⟩
  have hcl : ∀ {u : E} {P : Set E} {δ : E}, (∀ᶠ e in 𝓝[>] (0 : ℝ), u + e • δ ∈ P) →
      u ∈ closure P := fun {u P δ} h => mem_closure_of_tendsto
    (((show Continuous fun e : ℝ => u + e • δ by fun_prop).tendsto' 0 u (by simp)).mono_left
      nhdsWithin_le_nhds) h
  have hclB : ∀ m ∈ O, μ m ≤ 0 → 0 ≤ φ m → m ∈ closure B := fun m hm hm₁ hm₂ =>
    hcl ((((eventually_nhdsGT_add_smul (Metric.isOpen_ball.eventually_mem hm) d)).and
      ((hpush μ m).and (hpush φ m))).mono fun e ⟨h, h₁, h₂⟩ =>
        ⟨h, h₁.1 hμd hm₁, h₂.2 hφd hm₂⟩)
  -- the sector from the two axis triangles that border it
  obtain ⟨ε, ⟨hεp, hεf, hεg, hεa⟩, hε0, hε1⟩ :=
    (((eventually_all.2 fun b => (eventually_nhdsGT_add_smul
      (Metric.isOpen_ball.eventually_mem hxO) (p b - x)).and (Ioo_mem_nhdsGT (hs b))).and
      ((eventually_nhdsGT_add_smul (Metric.isOpen_ball.eventually_mem hxO) (f true - x)).and
        ((eventually_nhdsGT_add_smul (Metric.isOpen_ball.eventually_mem hxO) (g false - x)).and
          ((eventually_nhdsGT_add_smul (Metric.isOpen_ball.eventually_mem hxO) (a - x)).and
            (Ioo_mem_nhdsGT hsa))))).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  set y := x + ε • (a - x) with hydef
  have hw_ne : x ≠ w := fun h => by
    have := congrArg ν h
    rw [hwa, affine_apply_add_smul, affine_contLinear_sub, hν, sub_zero, zero_add] at this
    exact (mul_pos hsa hνa).ne this
  have hyf : y ∈ openFace ({x, w} : Finset E) := by
    convert add_smul_mem_openFace_pair hw_ne (α := ε / sa) (div_pos hε0 hsa)
      ((div_lt_one hsa).2 hεa.2.2) using 1
    rw [hydef, hwa, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hsa.ne']
  have hq : ∀ b, x + ε • (p b - x) ∈ openFace ({x, v b} : Finset E) := fun b => by
    have hne : x ≠ v b := fun h => by
      have := congrArg l h
      rw [hvp b, affine_apply_add_smul, affine_contLinear_sub, hl, sub_zero, zero_add] at this
      exact (mul_ne_zero (hs b).ne' (hlpne b)) this.symm
    convert add_smul_mem_openFace_pair hne (α := ε / s b) (div_pos hε0 (hs b))
      ((div_lt_one (hs b)).2 (hεp b).2.2) using 1
    rw [hvp b, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hs b).ne']
  have hyν : 0 < ν y := by
    rw [hydef, affine_apply_add_smul, affine_contLinear_sub, hν]
    nlinarith
  obtain ⟨U, hUo, hyU, hU⟩ := exists_subset_upper_or_lower hw hyf
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1
    (hUo.inter (Metric.isOpen_ball : IsOpen O)) y ⟨hyU, hεa.1⟩
  -- pushing from the link or the spoke towards a tip
  have hin : ∀ {P : Set E} {u h : E}, Convex ℝ P → u ∈ P → h ∈ P → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      u + e • (h - u) ∈ P := fun hP hu hh => by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he
    exact hP.add_smul_sub_mem hu hh ⟨he.1.le, he.2.le⟩
  have hval : ∀ (h : E →ᴬ[ℝ] ℝ) (q : E), h x = 0 → h (x + ε • (q - x)) = ε * h q :=
    fun h q h0 => by rw [affine_apply_add_smul, affine_contLinear_sub, h0, sub_zero, zero_add]
  have htri : ∀ {q u u' : E}, q ∈ ({x, u, u'} : Set E) →
      x + ε • (q - x) ∈ convexHull ℝ ({x, u, u'} : Set E) := fun hq' =>
    (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ hq') ⟨hε0.le, hε1.le⟩
  have hside : ∀ (b : Bool) (q : E) (h : E →ᴬ[ℝ] ℝ), h x = 0 → 0 ≤ h (p b) → 0 ≤ h a →
      0 < h q → 0 < ν q → x + ε • (q - x) ∈ O →
      let A := {m | (m ∈ convexHull ℝ {x, p b, q} ∨ m ∈ convexHull ℝ {x, q, a}) ∧
        m ∈ O ∧ 0 < ν m ∧ 0 < h m}
      IsPreconnected A ∧ x + ε • (p b - x) ∈ closure A ∧ y ∈ closure A := by
    intro b q h h0 hp ha hq' hνq hqO A
    have htip : 0 < ν (x + ε • (q - x)) ∧ 0 < h (x + ε • (q - x)) := by
      rw [hval ν q hν, hval h q h0]
      exact ⟨mul_pos hε0 hνq, mul_pos hε0 hq'⟩
    have hcl' : ∀ u, u ∈ O → 0 ≤ ν u → 0 ≤ h u →
        u ∈ convexHull ℝ {x, p b, q} ∨ u ∈ convexHull ℝ {x, q, a} → u ∈ closure A := by
      intro u hu hu₁ hu₂ hu₃
      refine hcl (δ := x + ε • (q - x) - u) ?_
      filter_upwards [hin (convex_ball x r) hu hqO, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he he'
      refine ⟨?_, he, ?_, ?_⟩
      · exact hu₃.imp
          (fun h₃ => (convex_convexHull ℝ _).add_smul_sub_mem h₃ (htri (by simp))
            ⟨he'.1.le, he'.2.le⟩)
          fun h₃ => (convex_convexHull ℝ _).add_smul_sub_mem h₃ (htri (by simp))
            ⟨he'.1.le, he'.2.le⟩
      all_goals rw [affine_apply_add_smul, affine_contLinear_sub]
      · nlinarith [mul_nonneg (sub_nonneg.2 he'.2.le) hu₁, mul_pos he'.1 htip.1]
      · nlinarith [mul_nonneg (sub_nonneg.2 he'.2.le) hu₂, mul_pos he'.1 htip.2]
    refine ⟨isPreconnected_corner (convex_ball x r) (htri (by simp)) (htri (by simp)) hqO
      htip.1 htip.2, hcl' _ (hεp b).1 ?_ ?_ (.inl (htri (by simp))),
      hcl' _ hεa.1 hyν.le ?_ (.inr (htri (by simp)))⟩
    · rw [hval ν _ hν, hνp, mul_zero]
    · rw [hval h _ h0]; positivity
    · rw [hydef, hval h _ h0]; positivity
  obtain ⟨hA₁, hq₁, hy₁⟩ :=
    hside true (f true) l hl hlp.le hla.ge hlf (hνf true) hεf
  obtain ⟨hA₂, hq₂, hy₂⟩ := hside false (g false) (-μ) (by simp [hμ]) (by simp [hμp])
    (by simp [hμa]) (by simpa using hμg) (hνg false) hεg
  -- the white triangle
  obtain ⟨t, ht, hft, z, hzA, hzO, hzt⟩ := exists_white_triangle_at_axis hA₁
    (fun z hz => (hball z hz.2.1).1.2 ⟨true, hz.1⟩) (fun z hz k' t ht hzt => by
      obtain ⟨b, hb⟩ := (hball z hz.2.1).2.1.1 ⟨k', t, ht, hzt⟩
      have hμz : μ z = 0 := by
        rcases hz.1 with h | h <;>
          obtain ⟨α, β, -, -, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
          simp [affine_apply_coords μ α β hμ, hμp, hμf, hμa]
      have hgne : μ (g b) ≠ 0 := by cases b; exacts [hμg.ne, hμg'.ne']
      have hνz := hz.2.2.1
      have hlz := hz.2.2.2
      rcases hb with h | h <;> obtain ⟨α, β, -, -, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
        simp only [affine_apply_coords μ α β hμ, hμp, hμa, mul_zero, zero_add, add_zero,
          mul_eq_zero, hgne, or_false] at hμz <;> subst hμz
      · rw [affine_apply_coords ν α 0 hν, hνp] at hνz; simp at hνz
      · rw [affine_apply_coords l 0 β hl, hla] at hlz; simp at hlz)
    (hv true) (hq true) hq₁ hw hyf hy₁ Metric.isOpen_ball (Metric.mem_ball_self hr')
  obtain ⟨m, hm, ⟨hmr, hml⟩⟩ := exists_mem_openFace_inter hzt
    (Metric.isOpen_ball.inter (isOpen_Ioi.preimage l.continuous)) ⟨hzO, hzA.2.2.2⟩
  have hμm : μ m = 0 := by
    obtain ⟨b, hb⟩ := (hball m (hball' hmr).2).1.1 ⟨_, t, ht, openFace_subset_convexHull _ hm⟩
    rcases hb with h | h <;> obtain ⟨α, β, -, -, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
      simp [affine_apply_coords μ α β hμ, hμp, hμf, hμa]
  -- the black triangle: near the arc the back side is the triangle on the spoke
  have hfar : IsClosed (convexHull ℝ ({x, p false, g false} : Set E)) :=
    (Set.toFinite _).isClosed_convexHull ℝ
  have hyfar : y ∉ convexHull ℝ ({x, p false, g false} : Set E) := fun h => by
    obtain ⟨α, β, -, -, -, he⟩ := exists_coords_of_mem_triangle h
    have h₁ := congrArg μ he
    have h₂ := congrArg ν he
    rw [affine_apply_coords μ α β hμ, hval μ a hμ, hμa, hμp] at h₁
    simp only [mul_zero, zero_add] at h₁
    obtain rfl := (mul_eq_zero.1 h₁.symm).resolve_right hμg.ne
    rw [affine_apply_coords ν α 0 hν, hνp] at h₂
    simp only [mul_zero, zero_mul, add_zero] at h₂
    linarith
  obtain ⟨t', ht', hft', z', hzA', hzO', hzt'⟩ := exists_black_triangle_at_axis hA₂
    (fun z hz => (hball z hz.2.1).2.1.2 ⟨false, hz.1⟩) (fun z hz k' t ht hzt => by
      obtain ⟨b, hb⟩ := (hball z hz.2.1).1.1 ⟨k', t, ht, hzt⟩
      have hμz : 0 < (-μ) z := hz.2.2.2
      rcases hb with h | h <;> obtain ⟨α, β, -, -, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
        simp [affine_apply_coords μ α β hμ, hμp, hμf, hμa] at hμz)
    (hv false) (hq false) hq₂ hw hyf hy₂ (Metric.isOpen_ball.inter hfar.isOpen_compl)
    ⟨Metric.mem_ball_self hr', hyfar⟩
  obtain ⟨m', hm', ⟨⟨hmr', hmfar⟩, hmμ⟩⟩ := exists_mem_openFace_inter hzt'
    ((Metric.isOpen_ball.inter hfar.isOpen_compl).inter (isOpen_Iio.preimage μ.continuous))
    ⟨hzO', show μ z' < 0 by simpa using hzA'.2.2.2⟩
  have hφm : φ m' = 0 := by
    replace hmμ : μ m' < 0 := hmμ
    obtain ⟨b, hb⟩ := (hball m' (hball' hmr').2).2.1.1
      ⟨_, t', ht', openFace_subset_convexHull _ hm'⟩
    cases b
    · rcases hb with h | h
      · exact absurd h hmfar
      · obtain ⟨α, β, -, -, -, rfl⟩ := exists_coords_of_mem_triangle h
        simp [affine_apply_coords φ α β (by rw [hφ0 hμ, hl]), hφg, hφ0 hμa, hla]
    · exfalso
      rcases hb with h | h <;> obtain ⟨α, β, hα, hβ, -, rfl⟩ := exists_coords_of_mem_triangle h <;>
        rw [affine_apply_coords μ α β hμ] at hmμ <;> simp only [hμp, hμa] at hmμ <;>
        nlinarith
  -- the parity on the small part of the region next to the arc
  have hclB' : ∀ u ∈ Metric.ball y r', μ u ≤ 0 → 0 ≤ φ u → u ∈ closure (B ∩ Metric.ball y r') :=
    fun u hu hu₁ hu₂ => closure_mono (Set.inter_comm _ _).subset
      (Metric.isOpen_ball.inter_closure ⟨hu, hclB u (hball' hu).2 hu₁ hu₂⟩)
  have hsec := hU (B ∩ Metric.ball y r') (fun u hu => (hball' hu.2).1)
    (hB.inter (convex_ball y r')).isPreconnected (hBs.mono_left Set.inter_subset_left) b₀ σ t (hwhite ▸ ht) hft m hm
    (hclB' m hmr hμm.le (by rw [hφ0 hμm]; exact (show 0 < l m from hml).le)) t' (hblack ▸ ht') hft'
    m' hm' (hclB' m' hmr' (show μ m' < 0 from hmμ).le hφm.ge)
  obtain ⟨u₀, hu₀⟩ : (B ∩ Metric.ball y r').Nonempty := closure_nonempty_iff.1
    ⟨y, hclB' y (Metric.mem_ball_self hr') (by rw [hydef, hval μ a hμ, hμa, mul_zero])
      (by rw [hydef, hval φ a (by rw [hφ0 hμ, hl]), hφ0 hμa, hla, mul_zero])⟩
  have hu₀par : S.parity u₀ = if σ then 0 else 1 := by
    have := hsec hu₀
    cases σ
    exacts [S.parity_lower _ _ this, S.parity_upper _ _ this]
  -- away from the arc one point of the region, and no cells
  let Ω₀ : Set E := O ∩ {z | ν z < 0}
  let Ω : Set E := O ∩ ({z | ν z ≤ 0} \ S.linkSet)
  have hΩ₀ : Ω₀ ⊆ Ω := fun z hz => ⟨hz.1, (show ν z < 0 from hz.2).le, fun h =>
    (show ν z < 0 from hz.2).not_ge (hspace z hz.1 (hlink h)).1⟩
  have hΩ : IsPreconnected Ω :=
    ((convex_ball x r).inter ((convex_Iio 0).affine_preimage (ν : E →ᵃ[ℝ] ℝ))).isPreconnected
      |>.subset_closure hΩ₀ fun z hz =>
        hcl (((eventually_nhdsGT_add_smul (Metric.isOpen_ball.eventually_mem hz.1) d)).and
          (hpush ν z) |>.mono fun e ⟨h, h'⟩ => ⟨h, h'.1 hνd hz.2.1⟩)
  have hΩt : ∀ t ∈ S.triangles, Disjoint Ω (convexHull ℝ (t : Set E)) := fun t ht =>
    Set.disjoint_left.2 fun z hz hzt =>
      hz.2.2 ((hspace z hz.1 (Set.mem_iUnion₂.2 ⟨t, ht, hzt⟩)).2.2 hz.2.1)
  obtain ⟨e, he, hmn, hnn, hpn⟩ :=
    ((eventually_nhdsGT_add_smul (Metric.isOpen_ball.eventually_mem hxO) d).and
      ((hpush μ x).and ((hpush ν x).and (hpush φ x)))).exists
  filter_upwards [Metric.isOpen_ball.eventually_mem hxO] with z hzO' hzν hzl
  rw [S.parity_eq Ω hΩ hΩt z ⟨hzO', hzν, hzl⟩ (x + e • d) (hΩ₀ ⟨he, hnn.1 hνd hν.le⟩),
    ← S.parity_eq B hB.isPreconnected hBt u₀ hu₀.1 (x + e • d)
      ⟨he, hmn.1 hμd hμ.le, hpn.2 hφd (by rw [hφ0 hμ, hl])⟩, hu₀par]

/-- **An over end.** On the side of the link away from the arc the parity at an over end is
zero. -/
theorem CornerGerm.eventually_parity_over {c : C} (G : S.CornerGerm (S.axis c 0))
    (hws : ∃ s : ℝ, 0 < s ∧ S.axis c 1 = S.axis c 0 + s • (G.spoke - S.axis c 0)) (b₁ : Bool)
    (hvs : ∀ b, ∃ s : ℝ, 0 < s ∧ S.link (c, if b then b₁ else !b₁) 1 =
      S.axis c 0 + s • (G.core b - S.axis c 0)) :
    ∀ᶠ z in 𝓝 (S.axis c 0), G.height z ≤ 0 → z ∉ S.linkSet → S.parity z = 0 := by
  have h := G.eventually_parity (c := c) (w := S.axis c 1) ?_ hws
    (k := fun b => (c, if b then b₁ else !b₁))
    (v := fun b => S.link (c, if b then b₁ else !b₁) 1) (fun b => ?_) hvs
    (b₀ := !b₁) (σ := true) ?_ (by simp)
  · simpa using h
  · exact mem_image.2 ⟨0, mem_range.2 (S.axisLength_pos c), rfl⟩
  · exact mem_image.2 ⟨0, mem_range.2 (S.linkLength_pos _), by simp [S.link_zero]⟩
  · simpa [Frame.whiteNext] using (S.white_next (F.under (c, b₁))).symm

end Canon.Flyping.FrameCells

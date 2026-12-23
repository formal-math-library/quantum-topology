import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets

/-!
# The edges of a complex along a line through a vertex

A set in a line through a vertex of a finite complex which is a union of its faces holds exactly
one edge at the vertex in each direction in which it leaves the vertex. The same holds where only
the part of the set near the vertex is known, apart from a further union of faces.

## Main results

* `Canon.exists_edge_of_ray`
* `Canon.exists_edges_of_line`
* `Canon.face_subset_of_eventually_subset`, `Canon.exists_edge_of_eventually_ray`
-/

open Set
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : Geometry.SimplicialComplex ℝ E} {J : Set E} {x u : E}

/-- In a direction in which a union of faces on a line leaves a vertex there is exactly one edge
of the complex in it. -/
theorem existsUnique_edge_along (hK : K.faces.Finite) (hx : ({x} : Finset E) ∈ K.faces)
    (hJK : J ⊆ K.space)
    (hfull : ∀ s ∈ K.faces, (openFace s ∩ J).Nonempty → convexHull ℝ (s : Set E) ⊆ J)
    (hline : ∀ y ∈ J, ∃ e : ℝ, y = x + e • u) (hu : u ≠ 0)
    (hmem : ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • u ∈ J) :
    ∃! q, ({x, q} : Finset E) ∈ K.faces ∧ q ∈ J ∧ ∃ c : ℝ, 0 < c ∧ q = x + c • u := by
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK hx
    (show x ∈ openFace ({x} : Finset E) by rw [openFace_singleton]; rfl)
  have hnear : ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • u ∈ U :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) x
      (by simp)).eventually (hU.mem_nhds hxU) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨e, he, heJ, heU⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and (hmem.and hnear)).exists
  obtain ⟨t, ht, hxt, hyt⟩ := hstar _ ⟨hJK heJ, heU⟩
  have hxt' : x ∈ t := hxt (Finset.mem_singleton_self x)
  have htJ := hfull t ht ⟨_, hyt, heJ⟩
  -- some vertex of the face lies on the positive side
  obtain ⟨w, hw, hw₁, hwy⟩ := hyt
  choose c hc using fun z => fun hz : z ∈ t => hline z (htJ (subset_convexHull ℝ _ hz))
  have hsum : ∑ z ∈ t.attach, w z.1 * c z.1 z.2 = e := by
    refine smul_left_injective ℝ hu (add_left_cancel (a := x) ?_)
    show x + (∑ z ∈ t.attach, w z.1 * c z.1 z.2) • u = x + e • u
    rw [← hwy, Finset.sum_smul, ← Finset.sum_attach t (fun y => w y • y)]
    have hx₁ : ∑ z ∈ t.attach, w z.1 • x = x := by
      rw [← Finset.sum_smul, Finset.sum_attach t w, hw₁, one_smul]
    conv_lhs => arg 1; rw [← hx₁]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    conv_rhs => arg 2; rw [hc z.1 z.2]
    rw [smul_add, smul_smul]
  obtain ⟨⟨q, hq⟩, -, hpos⟩ : ∃ z ∈ t.attach, 0 < w z.1 * c z.1 z.2 :=
    Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa [hsum] using he)
  have hcq : 0 < c q hq := pos_of_mul_pos_right hpos (hw q hq).le
  refine ⟨q, ⟨K.down_closed ht (Finset.insert_subset hxt' (Finset.singleton_subset_iff.2 hq))
    (Finset.insert_nonempty _ _), htJ (subset_convexHull ℝ _ hq), _, hcq, hc q hq⟩, ?_⟩
  have huniq : ∀ a b : E, ({x, a} : Finset E) ∈ K.faces → ({x, b} : Finset E) ∈ K.faces →
      ∀ α β : ℝ, 0 < α → α ≤ β → a = x + α • u → b = x + β • u → a = b := by
    intro a b ha hb α β hα hαβ haeq hbeq
    have hβ : 0 < β := hα.trans_le hαβ
    have hseg : a ∈ convexHull ℝ (↑({x, b} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image']
      refine ⟨α / β, ⟨by positivity, (div_le_one hβ).2 hαβ⟩, ?_⟩
      rw [haeq, hbeq]
      simp [smul_smul, div_mul_cancel₀ _ hβ.ne']
    have hae : a ∈ openFace ({a} : Finset E) := by rw [openFace_singleton]; rfl
    have hsing : ({a} : Finset E) ∈ K.faces :=
      K.down_closed ha (by simp) (Finset.singleton_nonempty a)
    have := face_subset_of_mem hsing hb hae hseg (Finset.mem_singleton_self a)
    rcases Finset.mem_insert.1 this with h | h
    · refine absurd (h.symm.trans haeq) ?_
      simp [hα.ne', hu]
    · exact Finset.mem_singleton.1 h
  rintro q' ⟨hq', -, c', hc', hq'eq⟩
  have hqf : ({x, q} : Finset E) ∈ K.faces :=
    K.down_closed ht (Finset.insert_subset hxt' (Finset.singleton_subset_iff.2 hq))
      (Finset.insert_nonempty _ _)
  rcases le_total c' (c q hq) with h | h
  · exact huniq q' q hq' hqf _ _ hc' h hq'eq (hc q hq)
  · exact (huniq q q' hqf hq' _ _ hcq h (hc q hq) hq'eq).symm

/-- A union of faces on a ray from a vertex holds exactly one edge at the vertex. -/
theorem exists_edge_of_ray (hK : K.faces.Finite) (hx : ({x} : Finset E) ∈ K.faces)
    (hJK : J ⊆ K.space)
    (hfull : ∀ s ∈ K.faces, (openFace s ∩ J).Nonempty → convexHull ℝ (s : Set E) ⊆ J)
    (hray : ∀ y ∈ J, ∃ e : ℝ, 0 ≤ e ∧ y = x + e • u) (hu : u ≠ 0)
    (hmem : ∀ᶠ e in 𝓝[≥] (0 : ℝ), x + e • u ∈ J) :
    ∃ q, ∀ q', q' ≠ x ∧ ({x, q'} : Finset E) ∈ K.faces ∧ q' ∈ J ↔ q' = q := by
  obtain ⟨q, ⟨hq, hqJ, c, hc, hqc⟩, huniq⟩ := existsUnique_edge_along hK hx hJK hfull
    (fun y hy => (hray y hy).imp fun e h => h.2) hu
    (hmem.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
  refine ⟨q, fun q' => ⟨fun ⟨hne, hf, hJ⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨c', hc', hq'⟩ := hray q' hJ
    exact huniq q' ⟨hf, hJ, c', hc'.lt_of_ne fun h => hne (by simp [hq', ← h]), hq'⟩
  · subst h
    exact ⟨by simp [hqc, hc.ne', hu], hq, hqJ⟩

/-- A union of faces on a line through a vertex, on both sides of it, holds exactly two edges at
the vertex. -/
theorem exists_edges_of_line (hK : K.faces.Finite) (hx : ({x} : Finset E) ∈ K.faces)
    (hJK : J ⊆ K.space)
    (hfull : ∀ s ∈ K.faces, (openFace s ∩ J).Nonempty → convexHull ℝ (s : Set E) ⊆ J)
    (hline : ∀ y ∈ J, ∃ e : ℝ, y = x + e • u) (hu : u ≠ 0)
    (hmem : ∀ᶠ e in 𝓝 (0 : ℝ), x + e • u ∈ J) :
    ∃ q r, q ≠ r ∧ ∀ q', q' ≠ x ∧ ({x, q'} : Finset E) ∈ K.faces ∧ q' ∈ J ↔ q' = q ∨ q' = r := by
  obtain ⟨q, ⟨hq, hqJ, c, hc, hqc⟩, huq⟩ := existsUnique_edge_along hK hx hJK hfull hline hu
    (hmem.filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, ⟨hr, hrJ, d, hd, hrd⟩, hur⟩ := existsUnique_edge_along (u := -u) hK hx hJK hfull
    (fun y hy => (hline y hy).elim fun e h => ⟨-e, by simpa using h⟩) (neg_ne_zero.2 hu)
    (((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hmem).filter_mono
      nhdsWithin_le_nhds |>.mono fun e h => by simpa using h)
  refine ⟨q, r, fun h => ?_, fun q' => ⟨fun ⟨hne, hf, hJ⟩ => ?_, ?_⟩⟩
  · rw [hqc, hrd, add_right_inj, smul_neg, ← neg_smul] at h
    have := smul_left_injective ℝ hu h
    linarith
  · obtain ⟨e, he⟩ := hline q' hJ
    rcases lt_trichotomy e 0 with h | h | h
    · exact .inr (hur q' ⟨hf, hJ, -e, neg_pos.2 h, by simp [he]⟩)
    · exact absurd (by simp [he, h]) hne
    · exact .inl (huq q' ⟨hf, hJ, e, h, he⟩)
  · rintro (rfl | rfl)
    · exact ⟨by simp [hqc, hc.ne', hu], hq, hqJ⟩
    · exact ⟨by simp [hrd, hd.ne', hu], hr, hrJ⟩

omit [DecidableEq E] in
/-- Where one union of faces lies in another near a point, so does each face around the point. -/
theorem face_subset_of_eventually_subset {P : Set E}
    (hfullP : ∀ s ∈ K.faces, (openFace s ∩ P).Nonempty → convexHull ℝ (s : Set E) ⊆ P)
    (hJP : ∀ᶠ y in 𝓝 x, y ∈ J → y ∈ P) {s : Finset E} (hs : s ∈ K.faces)
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hsJ : convexHull ℝ (s : Set E) ⊆ J) :
    convexHull ℝ (s : Set E) ⊆ P := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hJP
  obtain ⟨y, hys, hyV⟩ := exists_mem_openFace_inter hxs hVo hxV
  exact hfullP s hs ⟨y, hys, hV y hyV (hsJ (openFace_subset_convexHull s hys))⟩

/-- A union of faces which near a vertex consists of a further union of faces and a ray outside
that holds exactly one edge at the vertex that is outside that, and it is along the ray. -/
theorem exists_edge_of_eventually_ray {P : Set E} (hK : K.faces.Finite)
    (hx : ({x} : Finset E) ∈ K.faces) (hJK : J ⊆ K.space)
    (hfull : ∀ s ∈ K.faces, (openFace s ∩ J).Nonempty → convexHull ℝ (s : Set E) ⊆ J)
    (hfullP : ∀ s ∈ K.faces, (openFace s ∩ P).Nonempty → convexHull ℝ (s : Set E) ⊆ P)
    (hu : u ≠ 0) (hnear : ∀ᶠ y in 𝓝 x, y ∈ J → y ∈ P ∨ ∃ e : ℝ, 0 ≤ e ∧ y = x + e • u)
    (hmem : ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • u ∈ J ∧ x + e • u ∉ P) :
    ∃ q, ∃ c : ℝ, 0 < c ∧ q = x + c • u ∧ ∀ q', q' ≠ x ∧ ({x, q'} : Finset E) ∈ K.faces ∧
      convexHull ℝ (↑({x, q'} : Finset E) : Set E) ⊆ J ∧
      ¬ convexHull ℝ (↑({x, q'} : Finset E) : Set E) ⊆ P ↔ q' = q := by
  set S : Set (Finset E) := {s | s ∈ K.faces ∧ x ∈ s ∧ convexHull ℝ (s : Set E) ⊆ J ∧
    ¬ convexHull ℝ (s : Set E) ⊆ P}
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hnear
  -- the open faces of these lie on the ray
  have hon : ∀ s ∈ S, ∀ m ∈ openFace s, ∃ e : ℝ, 0 ≤ e ∧ m = x + e • u := by
    rintro s ⟨hs, hxs, hsJ, hsP⟩ m hm
    have hcont : Continuous fun l : ℝ => (1 - l) • x + l • m := by fun_prop
    have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ), (1 - l) • x + l • m ∈ V ∧ l ∈ Ioc (0 : ℝ) 1 :=
      (((hcont.tendsto' 0 x (by simp)).eventually (hVo.mem_nhds hxV)).filter_mono
        nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)
    obtain ⟨l, hlV, hl0, hl1⟩ := hev.exists
    have hlm := combo_mem_openFace (subset_convexHull ℝ _ hxs) hm hl0 hl1
    obtain ⟨e, he, hle⟩ :=
      (hV _ hlV (hsJ (openFace_subset_convexHull s hlm))).resolve_left
        fun h => hsP (hfullP s hs ⟨_, hlm, h⟩)
    refine ⟨e / l, div_nonneg he hl0.le, smul_right_injective E hl0.ne' ?_⟩
    show l • m = l • (x + (e / l) • u)
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hl0.ne']
    linear_combination (norm := module) hle
  have hline : ∀ y ∈ ⋃ s ∈ S, convexHull ℝ (s : Set E), ∃ e : ℝ, y = x + e • u := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    obtain ⟨m, hm⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs.1)
    obtain ⟨α, -, hα⟩ := hon s hs _ hm
    obtain ⟨β, -, hβ⟩ := hon s hs _ (combo_mem_openFace hys hm (l := 1 / 2) (by norm_num)
      (by norm_num))
    exact ⟨2 * β - α, by linear_combination (norm := module) (2 : ℝ) • hβ - hα⟩
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK hx
    (show x ∈ openFace ({x} : Finset E) by rw [openFace_singleton]; rfl)
  obtain ⟨q, ⟨hq, hqS, c, hc, hqc⟩, huniq⟩ := existsUnique_edge_along hK hx
    (J := ⋃ s ∈ S, convexHull ℝ (s : Set E))
    (iUnion₂_subset fun s hs => hs.2.2.1.trans hJK)
    (fun r hr ⟨y, hyr, hy⟩ => by
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
      exact (convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hr hs.1 hyr hys))).trans
        (subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E)) hs))
    hline hu (by
      filter_upwards [hmem, (((show Continuous fun e : ℝ => x + e • u by fun_prop).tendsto'
        (0 : ℝ) x (by simp)).eventually (hU.mem_nhds hxU)).filter_mono nhdsWithin_le_nhds]
        with e ⟨heJ, heP⟩ heU
      obtain ⟨t, ht, hxt, hyt⟩ := hstar _ ⟨hJK heJ, heU⟩
      exact mem_biUnion (show t ∈ S from ⟨ht, hxt (Finset.mem_singleton_self x),
        hfull t ht ⟨_, hyt, heJ⟩, fun h => heP (h (openFace_subset_convexHull t hyt))⟩)
        (openFace_subset_convexHull t hyt))
  refine ⟨q, c, hc, hqc, fun q' => ⟨fun ⟨hne, hf, hJ, hP⟩ => ?_, ?_⟩⟩
  · have hS : ({x, q'} : Finset E) ∈ S := ⟨hf, by simp, hJ, hP⟩
    have hq' : q' ∈ convexHull ℝ (↑({x, q'} : Finset E) : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • q' ∈ openFace ({x, q'} : Finset E) :=
      ⟨fun _ => 1 / 2, fun _ _ => by norm_num, by rw [Finset.sum_pair hne.symm]; norm_num,
        by rw [Finset.sum_pair hne.symm]⟩
    obtain ⟨e, he, heq⟩ := hon _ hS _ hmid
    have he' : q' = x + (2 * e) • u := by linear_combination (norm := module) (2 : ℝ) • heq
    refine huniq q' ⟨hf, mem_biUnion hS hq', 2 * e, ?_, he'⟩
    rcases he.eq_or_lt with rfl | h
    · exact absurd (by simpa using he') hne
    · linarith
  · rintro rfl
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 hqS
    have hsub := convexHull_min (show (↑({x, q'} : Finset E) : Set E) ⊆ convexHull ℝ (s : Set E) by
      simp [Set.insert_subset_iff, hqs, subset_convexHull ℝ (s : Set E) hs.2.1])
      (convex_convexHull ℝ _)
    refine ⟨by simp [hqc, hc.ne', hu], hq, hsub.trans hs.2.2.1, fun h => ?_⟩
    obtain ⟨e, ⟨-, heP⟩, he⟩ := (hmem.and (Ioc_mem_nhdsGT hc)).exists
    refine heP (h ?_)
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image']
    refine ⟨e / c, ⟨div_nonneg he.1.le hc.le, (div_le_one hc).2 he.2⟩, ?_⟩
    simp [hqc, smul_smul, div_mul_cancel₀ _ hc.ne']

end Canon

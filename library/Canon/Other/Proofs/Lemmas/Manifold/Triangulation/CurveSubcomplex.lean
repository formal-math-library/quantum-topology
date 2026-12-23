import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurvePieces

/-!
# Subcomplexes that are simple closed curves

Vertices of a triangulation whose simplices make up a simple closed curve have on it exactly two
edges at each vertex, and any two of them are connected by such edges.

## Main results

* `Canon.Triangulation.card_cofaces_eq_two_of_simplex_eq_range`
* `Canon.Triangulation.reflTransGen_edges_of_simplex_eq_range`
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

private theorem simplex_mono' {s t : Finset (Fin T.numVertices)} (h : s ⊆ t) :
    T.simplex s ⊆ T.simplex t :=
  image_mono (preimage_mono (closedSimplex_mono h))

private theorem isClosed_simplex' (s : Finset (Fin T.numVertices)) : IsClosed (T.simplex s) :=
  T.homeo.isClosedMap _ ((isClosed_closedSimplex s).preimage continuous_subtype_val)

/-- A point on the simplices spanned by some vertices is in the open simplex of a face of them. -/
theorem exists_face_mem_openSimplexImage {P : Finset (Fin T.numVertices)} {q : M}
    (hq : q ∈ T.simplex P) :
    ∃ u ∈ T.complex.faces, u ⊆ P ∧ q ∈ T.openSimplexImage u := by
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
  obtain ⟨t, hts, htne, hxt⟩ := exists_subset_mem_openSimplex hxs
  refine ⟨t, (T.complex.isRelLowerSet_faces hs).2 hts htne, fun v hv => ?_, x, hxt, rfl⟩
  exact by_contra fun h => (hxt.2 v hv).ne' (hx.2 v h)

/-- The open simplices are disjoint. -/
theorem eq_of_mem_openSimplexImage_of_mem {s t : Finset (Fin T.numVertices)} {q : M}
    (hs : q ∈ T.openSimplexImage s) (ht : q ∈ T.openSimplexImage t) : s = t := by
  obtain ⟨x, hx, rfl⟩ := hs
  obtain ⟨y, hy, hyx⟩ := ht
  obtain rfl := T.homeo.injective hyx
  exact eq_of_mem_openSimplex hx hy

private theorem openSimplexImage_subset_simplex {s P : Finset (Fin T.numVertices)} (h : s ⊆ P) :
    T.openSimplexImage s ⊆ T.simplex P :=
  (image_mono (preimage_mono fun _ hx => hx.1)).trans (T.simplex_mono' h)

private theorem openSimplex_subset_realization {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : openSimplex s ⊆ geometricRealization T.complex :=
  fun _ hx => mem_iUnion₂.2 ⟨s, hs, hx.1⟩

private theorem isPreconnected_openSimplexImage {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : IsPreconnected (T.openSimplexImage s) := by
  refine IsPreconnected.image ?_ _ T.homeo.continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
    Subtype.range_coe, inter_eq_left.2 (T.openSimplex_subset_realization hs)]
  exact (convex_openSimplex s).isPreconnected

/-- The open simplex of a vertex is a point, in the closures of those of its cofaces. -/
private theorem exists_vertex_point (v : Fin T.numVertices) :
    ∃ p, T.openSimplexImage {v} = {p} ∧
      ∀ s ∈ T.complex.faces, v ∈ s → p ∈ closure (T.openSimplexImage s) := by
  classical
  have hm : (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ openSimplex {v} :=
    ⟨⟨single_mem_stdSimplex _ v, fun w hw => by simp [Finset.mem_singleton.not.1 hw]⟩, by simp⟩
  refine ⟨T.homeo ⟨_, mem_iUnion₂.2 ⟨_, T.complex.singleton_mem v, hm.1⟩⟩,
    eq_singleton_iff_unique_mem.2 ⟨⟨_, hm, rfl⟩, ?_⟩, fun s hs hv => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine congrArg T.homeo (Subtype.ext (funext fun w => ?_))
    rcases eq_or_ne w v with rfl | hw
    · have := hx.1.1.2
      rw [Finset.sum_eq_single w (fun z _ hz => hx.1.2 z (by simp [hz])) (by simp)] at this
      simp [this]
    · simp [hw, hx.1.2 w (by simp [hw])]
  refine T.homeo.continuous.continuousAt.continuousWithinAt.mem_closure_image
    (closure_subtype.2 ?_)
  set b : Fin T.numVertices → ℝ := simplexBarycentre s
  have hb : b ∈ openSimplex s := simplexBarycentre_mem_openSimplex ⟨v, hv⟩
  rw [image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.2 (T.openSimplex_subset_realization hs)]
  have hc : Continuous fun r : ℝ => (1 - r) • (Pi.single v 1 : Fin T.numVertices → ℝ) + r • b := by
    fun_prop
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    ((hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
  refine ⟨⟨⟨fun w => ?_, ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 hr.2.le) ((single_mem_stdSimplex ℝ v).1 w))
      (mul_nonneg hr.1.le (hb.1.1.1 w))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hb.1.1.2]
  · simp [hb.1.2 w hw, show w ≠ v from fun h => hw (h ▸ hv)]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr.2.le)
      ((single_mem_stdSimplex ℝ v).1 w)) (mul_pos hr.1 (hb.2 w hw))

variable [T2Space M] {P : Finset (Fin T.numVertices)} {G : ℝ → M}

open Classical in
/-- If the simplices on some vertices make up a simple closed curve, each of these vertices has
exactly two cofaces among them. -/
theorem card_cofaces_eq_two_of_simplex_eq_range (hG : Continuous G) (hper : Periodic G 1)
    (hinj : ∀ s t, G s = G t → ∃ k : ℤ, t = s + k) (hP : T.simplex P = range G)
    (v : {s // s ∈ T.complex.faces}) (hv1 : v.1.card = 1) (hvP : v.1 ⊆ P) :
    (Finset.univ.filter fun e : {s // s ∈ T.complex.faces} => v.1 ⊂ e.1 ∧ e.1 ⊆ P).card = 2 := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hv1
  obtain ⟨p, hp, hpcl⟩ := T.exists_vertex_point w
  have hwP : w ∈ P := hvP (by simp [hw])
  obtain ⟨t₀, ht₀⟩ : p ∈ range G := by
    rw [← hP]
    exact T.openSimplexImage_subset_simplex (Finset.singleton_subset_iff.2 hwP) (hp ▸ rfl)
  subst ht₀
  have hpv : G t₀ ∈ T.openSimplexImage {w} := hp.symm.subset rfl
  set E := Finset.univ.filter fun e : {s // s ∈ T.complex.faces} => v.1 ⊂ e.1 ∧ e.1 ⊆ P with hE
  have hmem : ∀ e ∈ E, w ∈ e.1 ∧ e.1 ≠ {w} ∧ e.1 ⊆ P := fun e he => by
    obtain ⟨-, hlt, hsub⟩ := Finset.mem_filter.1 he
    exact ⟨hlt.1 (by simp [hw]), fun h => hlt.ne (hw.trans h.symm), hsub⟩
  have hpiece : ∀ e ∈ E, IsPreconnected (T.openSimplexImage e.1) ∧
      T.openSimplexImage e.1 ⊆ range G ∧ G t₀ ∉ T.openSimplexImage e.1 := fun e he =>
    ⟨T.isPreconnected_openSimplexImage e.2,
      hP ▸ T.openSimplexImage_subset_simplex (hmem e he).2.2,
      fun h => (hmem e he).2.1 (T.eq_of_mem_openSimplexImage_of_mem h hpv)⟩
  -- next to the vertex the curve runs in the open simplices of its cofaces
  have hnear : ∀ᶠ t in 𝓝 t₀, G t ≠ G t₀ → ∃ e ∈ E, G t ∈ T.openSimplexImage e.1 := by
    have hout : G t₀ ∉ T.simplex (P.erase w) := fun h => by
      obtain ⟨u, -, huP, hu⟩ := T.exists_face_mem_openSimplexImage h
      obtain rfl := T.eq_of_mem_openSimplexImage_of_mem hu hpv
      simp at huP
    filter_upwards [hG.continuousAt.eventually
      ((T.isClosed_simplex' _).isOpen_compl.mem_nhds hout)] with t ht hne
    obtain ⟨u, hu, huP, hqu⟩ := T.exists_face_mem_openSimplexImage (hP.symm.subset ⟨t, rfl⟩)
    have hwu : w ∈ u := by_contra fun h => ht (T.openSimplexImage_subset_simplex
      (fun x hx => Finset.mem_erase.2 ⟨fun (e : x = w) => h (e ▸ hx), huP hx⟩) hqu)
    refine ⟨⟨u, hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, huP⟩, hqu⟩
    rw [hw]
    refine (Finset.singleton_subset_iff.2 hwu).ssubset_of_ne fun h => hne ?_
    rw [← h, hp] at hqu
    exact hqu
  have hside : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 t₀ → (∀ᶠ t in l, G t ≠ G t₀) →
      ∃ e ∈ E, ∃ᶠ t in l, G t ∈ T.openSimplexImage e.1 := fun l _ hl hne => by
    have h : ∃ᶠ t in l, ∃ e : E, G t ∈ T.openSimplexImage e.1.1 :=
      (((hnear.filter_mono hl).and hne).mono fun t ht =>
        let ⟨e, he, hq⟩ := ht.1 ht.2; ⟨⟨e, he⟩, hq⟩).frequently
    obtain ⟨⟨e, he⟩, hq⟩ := frequently_exists.1 h
    exact ⟨e, he, hq⟩
  have hne : ∀ t, |t - t₀| < 1 → t ≠ t₀ → G t ≠ G t₀ := fun t ht hne h => by
    obtain ⟨k, hk⟩ := hinj _ _ h.symm
    rw [hk, add_sub_cancel_left, ← Int.cast_abs] at ht
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ht)
    exact hne (by simp [hk, hk0])
  obtain ⟨e₁, he₁, h₁⟩ := hside (𝓝[>] t₀) nhdsWithin_le_nhds <| by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one t₀)] with t ht
    exact hne t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.1.ne'
  obtain ⟨e₂, he₂, h₂⟩ := hside (𝓝[<] t₀) nhdsWithin_le_nhds <| by
    filter_upwards [Ioo_mem_nhdsLT (sub_one_lt t₀)] with t ht
    exact hne t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.2.ne
  have hR : ∀ᶠ t in 𝓝[>] t₀, G t ∈ T.openSimplexImage e₁.1 :=
    eventually_nhdsGT_mem_of_frequently hG hper hinj (hpiece e₁ he₁).1 (hpiece e₁ he₁).2.1
      (hpiece e₁ he₁).2.2 h₁
  have hL : ∀ᶠ t in 𝓝[<] t₀, G t ∈ T.openSimplexImage e₂.1 :=
    eventually_nhdsLT_mem_of_frequently hG hper hinj (hpiece e₂ he₂).1 (hpiece e₂ he₂).2.1
      (hpiece e₂ he₂).2.2 h₂
  have he12 : e₁ ≠ e₂ := by
    rintro rfl
    obtain ⟨b, hb, hbw⟩ : ∃ b ∈ e₁.1, b ≠ w := by
      by_contra! h
      exact (hmem e₁ he₁).2.1 (Finset.eq_singleton_iff_unique_mem.2 ⟨(hmem e₁ he₁).1, h⟩)
    obtain ⟨q, hq, -⟩ := T.exists_vertex_point b
    have hqb : q ∈ T.openSimplexImage {b} := hq.symm.subset rfl
    have hqr : q ∈ range G := hP ▸ T.openSimplexImage_subset_simplex
      (Finset.singleton_subset_iff.2 ((hmem e₁ he₁).2.2 hb)) hqb
    have hqe := range_diff_singleton_subset_of_sides hG hper hinj (hpiece e₁ he₁).1
      (hpiece e₁ he₁).2.1 (hpiece e₁ he₁).2.2 hR hL ⟨hqr, fun h => hbw <|
        Finset.singleton_inj.1 (T.eq_of_mem_openSimplexImage_of_mem hqb (hp.symm.subset h))⟩
    have := T.eq_of_mem_openSimplexImage_of_mem hqe hqb
    exact hbw (by simpa [this, eq_comm] using (hmem e₁ he₁).1)
  refine Finset.card_eq_two.2 ⟨e₁, e₂, he12, Finset.ext fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨hA, hsub, hout⟩ := hpiece e he
    rcases frequently_nhdsGT_or_nhdsLT_mem hG hper hinj hsub hout
      (hpcl e.1 e.2 (hmem e he).1) with h | h
    · obtain ⟨t, ht, ht'⟩ := (h.and_eventually hR).exists
      exact Finset.mem_insert.2 (Or.inl (Subtype.ext (T.eq_of_mem_openSimplexImage_of_mem ht ht')))
    · obtain ⟨t, ht, ht'⟩ := (h.and_eventually hL).exists
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.2
        (Subtype.ext (T.eq_of_mem_openSimplexImage_of_mem ht ht')))
  · rcases Finset.mem_insert.1 he with rfl | he
    exacts [he₁, Finset.mem_singleton.1 he ▸ he₂]

omit [T2Space M] in
/-- If the simplices on some vertices make up a connected set, these vertices are connected by
edges among them. -/
theorem reflTransGen_edges_of_simplex_eq_range (hG : Continuous G) (hP : T.simplex P = range G)
    (v v' : {s // s ∈ T.complex.faces}) (hv1 : v.1.card = 1) (hvP : v.1 ⊆ P)
    (hv'1 : v'.1.card = 1) (hv'P : v'.1 ⊆ P) :
    Relation.ReflTransGen (fun a b : {s // s ∈ T.complex.faces} =>
      ∃ e : {s // s ∈ T.complex.faces}, e.1 ⊆ P ∧ a.1 ⊂ e.1 ∧ b.1 ⊂ e.1) v v' := by
  classical
  set R := Relation.ReflTransGen (fun a b : {s // s ∈ T.complex.faces} =>
    ∃ e : {s // s ∈ T.complex.faces}, e.1 ⊆ P ∧ a.1 ⊂ e.1 ∧ b.1 ⊂ e.1)
  let pt : Fin T.numVertices → {s // s ∈ T.complex.faces} := fun a =>
    ⟨{a}, T.complex.singleton_mem a⟩
  set A := P.filter fun a => R v (pt a) with hA
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hv1
  obtain ⟨w', hw'⟩ := Finset.card_eq_one.1 hv'1
  obtain rfl : v = pt w := Subtype.ext hw
  obtain rfl : v' = pt w' := Subtype.ext hw'
  suffices h : w' ∈ A from (Finset.mem_filter.1 h).2
  have hwA : w ∈ A := Finset.mem_filter.2 ⟨hvP (by simp [pt]), .refl⟩
  have hstep : ∀ u ∈ T.complex.faces, u ⊆ P → u ⊆ A ∨ u ⊆ P \ A := fun u hu huP => by
    by_cases h : ∀ a ∈ u, a ∉ A
    · exact Or.inr fun a ha => Finset.mem_sdiff.2 ⟨huP ha, h a ha⟩
    push Not at h
    obtain ⟨a, ha, haA⟩ := h
    refine Or.inl fun b hb => Finset.mem_filter.2 ⟨huP hb, ?_⟩
    rcases eq_or_ne b a with rfl | hab
    · exact (Finset.mem_filter.1 haA).2
    refine (Finset.mem_filter.1 haA).2.tail ⟨⟨{a, b}, (T.complex.isRelLowerSet_faces hu).2
      (by simp [Finset.insert_subset_iff, ha, hb]) ⟨a, by simp⟩⟩, ?_, ?_, ?_⟩
    · simp [Finset.insert_subset_iff, huP ha, huP hb]
    · exact ⟨by simp [pt], fun h => hab (by simpa [pt] using h (show b ∈ {a, b} by simp))⟩
    · exact ⟨by simp [pt], fun h => hab
        (Finset.mem_singleton.1 (h (show a ∈ ({a, b} : Finset _) by simp))).symm⟩
  have hcover : range G ⊆ T.simplex A ∪ T.simplex (P \ A) := fun q hq => by
    obtain ⟨u, hu, huP, hqu⟩ := T.exists_face_mem_openSimplexImage (hP.symm.subset hq)
    exact (hstep u hu huP).imp (fun h => T.openSimplexImage_subset_simplex h hqu)
      fun h => T.openSimplexImage_subset_simplex h hqu
  have hpt : ∀ {S : Finset (Fin T.numVertices)} {a}, a ∈ S → S ⊆ P →
      (range G ∩ T.simplex S).Nonempty := fun {S a} ha hS => by
    obtain ⟨p, hp, -⟩ := T.exists_vertex_point a
    have h := T.openSimplexImage_subset_simplex (Finset.singleton_subset_iff.2 ha) (hp ▸ rfl :
      p ∈ T.openSimplexImage {a})
    exact ⟨p, hP ▸ T.simplex_mono' hS h, h⟩
  by_contra hw'A
  obtain ⟨q, -, hq₁, hq₂⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hG) _ _
    (T.isClosed_simplex' A) (T.isClosed_simplex' (P \ A)) hcover
    (hpt hwA (Finset.filter_subset _ _))
    (hpt (Finset.mem_sdiff.2 ⟨hv'P (by simp [pt]), hw'A⟩) Finset.sdiff_subset)
  obtain ⟨u, hu, huA, hqu⟩ := T.exists_face_mem_openSimplexImage hq₁
  obtain ⟨u', -, hu'A, hqu'⟩ := T.exists_face_mem_openSimplexImage hq₂
  obtain rfl := T.eq_of_mem_openSimplexImage_of_mem hqu hqu'
  obtain ⟨a, ha⟩ := (T.complex.isRelLowerSet_faces hu).1
  exact (Finset.mem_sdiff.1 (hu'A ha)).2 (huA ha)

end Canon.Triangulation

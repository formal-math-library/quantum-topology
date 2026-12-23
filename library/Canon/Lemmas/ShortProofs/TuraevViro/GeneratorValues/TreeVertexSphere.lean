/-
A vertex of valency two on an edge of the tree of a tree sphere.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeSubdivision
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSpine
import Canon.Lemmas.StringNet.VertexMoveCells

/-!
# Tree spheres with a vertex of valency two

If the erasure of a vertex of valency two leaves a tree sphere and the vertex was on none of its
loops, the decomposition with the vertex is the tree sphere with that edge of the tree cut in two.

## Main results

* `TreeShape.leaves_subdivide`, `TreeShape.paired_subdivide`, `TreeShape.spikes_subdivide`: the
  darts of the subdivided tree.
* `IsTreeSphere.subdivide`: the tree sphere with the vertex.
-/

universe v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet

namespace TreeShape

variable {ι' ι : Type t} {s' : ι' → ι'} {b : ι' → Bool} {s : ι → ι} {j : ι' → ι}
  (h₀ : ∀ y, b y = false → s (j y) = j (s' y))
  (h₁ : ∀ y, b y = true → s (s (j y)) = j (s' y))

include h₀ h₁

/-- The leaves of the subdivided tree lie over the leaves. -/
theorem leaves_subdivide : ∀ (T : TreeShape) (i : ι'), Marked (s' := s') (b := b) T i →
    (T.subdivide s' b i).leaves s (j i) = (T.leaves s' i).map j
  | nil, _, _ => rfl
  | leaf r, i, hm => by
    show j i :: (r.subdivide s' b (s' i)).leaves s (s (j i)) = _
    rw [h₀ i hm.1, leaves_subdivide r _ hm.2]
    rfl
  | spike a r, i, hm => by
    have ha := leaves_subdivide a _ hm.1
    have hr := leaves_subdivide r _ hm.2.1
    cases hb : b i with
    | false =>
      simp only [subdivide, hb, cond_false, leaves, List.map_append]
      rw [h₀ i hb, last_subdivide h₀ h₁ a _ hm.1, h₀ _ (hm.2.2.trans hb), ha, hr]
    | true =>
      simp only [subdivide, hb, cond_true, leaves, last, List.map_append]
      rw [h₁ i hb, last_subdivide h₀ h₁ a _ hm.1, h₁ _ (hm.2.2.trans hb), ha, hr,
        List.append_nil]

/-- The branches of the subdivided tree end at the partners of the darts before them. -/
theorem paired_subdivide {fl : ι → ι} {fl' : ι' → ι'}
    (hf₀ : ∀ y, b y = false → fl (j y) = j (fl' y))
    (hf₁ : ∀ y, b y = true → fl (j y) = s (j (fl' y)) ∧ fl (s (j y)) = j (fl' y)) :
    ∀ (T : TreeShape) (i : ι'), Marked (s' := s') (b := b) T i → T.Paired s' fl' i →
      (T.subdivide s' b i).Paired s fl (j i)
  | nil, _, _, _ => trivial
  | leaf r, i, hm, hp => by
    show (r.subdivide s' b (s' i)).Paired s fl (s (j i))
    rw [h₀ i hm.1]
    exact paired_subdivide hf₀ hf₁ r _ hm.2 hp
  | spike a r, i, hm, hp => by
    have ha := paired_subdivide hf₀ hf₁ a _ hm.1 hp.1
    have hr := paired_subdivide hf₀ hf₁ r _ hm.2.1 hp.2.1
    have hpq : a.last s' (s' i) = fl' i := hp.2.2
    cases hb : b i with
    | false =>
      simp only [subdivide, hb, cond_false, Paired]
      rw [h₀ i hb, last_subdivide h₀ h₁ a _ hm.1, h₀ _ (hm.2.2.trans hb), hf₀ i hb,
        ← hpq]
      exact ⟨ha, hr, rfl⟩
    | true =>
      simp only [subdivide, hb, cond_true, Paired, last]
      rw [h₁ i hb, last_subdivide h₀ h₁ a _ hm.1, h₁ _ (hm.2.2.trans hb), (hf₁ i hb).1,
        (hf₁ i hb).2, ← hpq]
      exact ⟨⟨ha, trivial, rfl⟩, hr, rfl⟩

/-- The first darts of the edges of the subdivided tree: those over the edges, with the second
one for a cut edge, and the first darts over the cut edges. -/
theorem spikes_subdivide : ∀ (T : TreeShape) (i : ι'), Marked (s' := s') (b := b) T i →
    ((T.subdivide s' b i).spikes s (j i)).Perm
      ((T.spikes s' i).map (fun y => cond (b y) (s (j y)) (j y)) ++
        ((T.spikes s' i).filter b).map j)
  | nil, _, _ => List.Perm.refl _
  | leaf r, i, hm => by
    show ((r.subdivide s' b (s' i)).spikes s (s (j i))).Perm _
    rw [h₀ i hm.1]
    exact spikes_subdivide r _ hm.2
  | spike a r, i, hm => by
    have ha := spikes_subdivide a _ hm.1
    have hr := spikes_subdivide r _ hm.2.1
    have h := (ha.append hr).trans ((List.Perm.of_eq (List.append_assoc _ _ _)).trans
      (((List.perm_append_comm_assoc _ _ _).append_left _).trans
        (List.Perm.of_eq (List.append_assoc _ _ _).symm)))
    rw [← List.map_append, ← List.map_append, ← List.filter_append] at h
    cases hb : b i with
    | false =>
      simp only [subdivide, hb, cond_false, spikes, List.map_cons, List.filter_cons,
        Bool.false_eq_true, if_false, List.cons_append]
      rw [h₀ i hb, last_subdivide h₀ h₁ a _ hm.1, h₀ _ (hm.2.2.trans hb)]
      exact h.cons _
    | true =>
      simp only [subdivide, hb, cond_true, spikes, last, List.map_cons, List.filter_cons, if_true,
        List.cons_append, List.append_nil]
      rw [h₁ i hb, last_subdivide h₀ h₁ a _ hm.1, h₁ _ (hm.2.2.trans hb)]
      exact (List.Perm.swap _ _ _).trans (((h.cons _).trans List.perm_middle.symm).cons _)

end TreeShape

section Erasure

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} (he : M.IsVertexErasure M' ι d)

include he

/-- The side after a side away from the merged edge. -/
theorem faceStep_of_not_merged {y : D'} (hy : isMerged M ι d y = false) :
    (M.rot⁻¹ * M.flip) (ι y) = ι ((M'.rot⁻¹ * M'.flip) y) := by
  have h : ¬(ι y = M.flip d ∨ ι y = M.flip (M.rot d)) := by
    rw [← isMerged_eq_true_iff, hy]
    decide
  show M.rot.symm (M.flip (ι y)) = ι (M'.rot.symm (M'.flip y))
  rw [he.rot_symm_apply, he.flip_apply y (fun h₁ => h (Or.inl h₁)) fun h₂ => h (Or.inr h₂)]

/-- The second side after an end of the merged edge. -/
theorem faceStep_of_merged {y : D'} (hy : isMerged M ι d y = true) :
    (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι y)) = ι ((M'.rot⁻¹ * M'.flip) y) := by
  show M.rot.symm (M.flip ((M.rot⁻¹ * M.flip) (ι y))) = ι (M'.rot.symm (M'.flip y))
  rw [he.faceStep_eq_flip y ((isMerged_eq_true_iff y).1 hy), M.flip_flip, he.rot_symm_apply]

/-- The partners of the two sides at an end of the merged edge. -/
theorem flip_of_merged {y : D'} (hy : isMerged M ι d y = true) :
    M.flip (ι y) = (M.rot⁻¹ * M.flip) (ι (M'.flip y)) ∧
      M.flip ((M.rot⁻¹ * M.flip) (ι y)) = ι (M'.flip y) := by
  have hy' := (isMerged_eq_true_iff y).1 hy
  refine ⟨?_, by rw [he.faceStep_eq_flip y hy', M.flip_flip]⟩
  rw [he.faceStep_eq_flip (M'.flip y) (he.flip_eq_or y hy'), M'.flip_flip]

/-- The partner of a side away from the merged edge. -/
theorem flip_of_not_merged {y : D'} (hy : isMerged M ι d y = false) :
    M.flip (ι y) = ι (M'.flip y) := by
  have h : ¬(ι y = M.flip d ∨ ι y = M.flip (M.rot d)) := by
    rw [← isMerged_eq_true_iff, hy]
    decide
  rw [he.flip_apply y (fun h₁ => h (Or.inl h₁)) fun h₂ => h (Or.inr h₂)]

/-- The 2-cell behind a side. -/
theorem face_flip_image (y : D') : M.face (M.flip (ι y)) = M.face (ι (M'.flip y)) := by
  cases hy : isMerged M ι d y with
  | false => rw [flip_of_not_merged he hy]
  | true =>
    rw [(flip_of_merged he hy).1]
    exact ((M.face_eq_iff _ _).2 ⟨1, by simp⟩).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {f₀ : F'} {T : TreeShape}

/-- The marking by the ends of the merged edge. -/
theorem marked_isMerged {i : D'} : ∀ {U : TreeShape},
    U.Paired (⇑(M'.rot⁻¹ * M'.flip)) M'.flip i →
    (∀ x ∈ U.leaves (⇑(M'.rot⁻¹ * M'.flip)) i, isMerged M ι d x = false) →
    TreeShape.Marked (s' := ⇑(M'.rot⁻¹ * M'.flip)) (b := isMerged M ι d) U i := by
  intro U
  induction U generalizing i with
  | nil => exact fun _ _ => trivial
  | leaf r ih =>
    exact fun hp hl =>
      ⟨hl _ List.mem_cons_self, ih hp fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩
  | spike a r iha ihr =>
    exact fun hp hl => ⟨iha hp.1 fun x hx => hl x (List.mem_append_left _ hx),
      ihr hp.2.1 fun x hx => hl x (List.mem_append_right _ hx),
      (congrArg _ hp.2.2).trans (isMerged_flip he i)⟩

/-- **A vertex on an edge of the tree.** With the erased vertex, the tree sphere is the tree
sphere with that edge cut in two. -/
theorem IsTreeSphere.subdivide (h' : IsTreeSphere M' base' Y' f₀ T)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hY : ∀ f, Y (M.face (ι (base' f))) = Y' f)
    (hl : ∀ x ∈ T.leaves (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀), isMerged M ι d x = false) :
    IsTreeSphere M base Y (M.face (ι (base' f₀)))
      (T.subdivide (⇑(M'.rot⁻¹ * M'.flip)) (isMerged M ι d) (base' f₀)) := by
  have h₀ := fun y hy => faceStep_of_not_merged he (y := y) hy
  have h₁ := fun y hy => faceStep_of_merged he (y := y) hy
  have hm := marked_isMerged he h'.paired hl
  have hsurj := (firstSideFace he h'.face_base).surjective
  have hfar : (((T.subdivide (⇑(M'.rot⁻¹ * M'.flip)) (isMerged M ι d) (base' f₀)).spikes
      (⇑(M.rot⁻¹ * M.flip)) (base (M.face (ι (base' f₀))))).map
        fun i => M.vert (M.flip i)).Perm
      (((T.spikes (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀)).map fun i =>
          M'.vert (M'.flip i)).map he.vertMap ++ [M.vert d]) := by
    rw [hbase]
    refine ((TreeShape.spikes_subdivide h₀ h₁ T _ hm).map _).trans ?_
    rw [List.map_append]
    refine List.Perm.append (List.Perm.of_eq ?_) ?_
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, he.vertMap_vert]
      cases hy : isMerged M ι d y with
      | false => exact congrArg M.vert (flip_of_not_merged he hy)
      | true => exact congrArg M.vert (flip_of_merged he hy).2
    · have hex : ∃ x ∈ T.spikes (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀),
          isMerged M ι d x = true := by
        obtain ⟨x, hx⟩ := he.exists_eq_flip
        have hxm : isMerged M ι d x = true := (isMerged_eq_true_iff x).2 (Or.inl hx)
        by_cases hxf : M'.face x = f₀
        · have hw := (mem_walk_base_iff M' h'.face_base f₀ x).2 hxf
          rw [h'.word_eq] at hw
          rcases T.mem_word_cases (⇑(M'.rot⁻¹ * M'.flip)) M'.flip M'.flip_flip 0 _ h'.paired x
            hw with hc | hc | hc | hc
          · rw [hl x hc] at hxm
            cases hxm
          · exact ⟨x, hc, hxm⟩
          · exact ⟨_, hc, (isMerged_flip he x).trans hxm⟩
          · exact absurd hc List.not_mem_nil
        · obtain ⟨i, hi, hi'⟩ := h'.covered _ hxf
          have hw := (mem_walk_base_iff M' h'.face_base (M'.face x) x).2 rfl
          rw [← hi', h'.disc i hi, List.mem_singleton] at hw
          rw [hw, isMerged_flip he, hl i hi] at hxm
          cases hxm
      obtain ⟨x, hx, hxm⟩ := hex
      have huniq : ∀ y ∈ T.spikes (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀),
          isMerged M ι d y = true → y = x := by
        intro y hy hym
        by_contra hne
        have hyx : y = M'.flip x := by
          have hy' := (isMerged_eq_true_iff y).1 hym
          have hx' := (isMerged_eq_true_iff x).1 hxm
          rcases hx' with h | h
          · exact he.injective ((hy'.resolve_left fun h2 => hne (he.injective
              (h2.trans h.symm))).trans (he.flip_apply_flip x h).symm)
          · exact he.injective ((hy'.resolve_right fun h2 => hne (he.injective
              (h2.trans h.symm))).trans (he.flip_apply_flip_rot x h).symm)
        obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hx
        rw [hsp] at hy
        rcases List.mem_append.1 hy with hy1 | hy1
        · exact ((h'.vert_spike_ne hsp).2 y hy1).1 (congrArg M'.vert hyx)
        · rcases List.mem_cons.1 hy1 with hy2 | hy2
          · exact hne hy2
          · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hy2
            refine ((h'.vert_spike_ne (l₁ := l₁ ++ x :: m₁) (j := y) (l₂ := m₂)
              (by rw [hsp]; simp)).2 x
              (List.mem_append_right _ List.mem_cons_self)).1 ?_
            rw [hyx, M'.flip_flip]
      have hnd : (T.spikes (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀)).Nodup :=
        List.Nodup.of_map _ h'.nodup_far
      have hfilt : ((T.spikes (⇑(M'.rot⁻¹ * M'.flip)) (base' f₀)).filter
          (isMerged M ι d)).Perm [x] := by
        rw [List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_singleton x)]
        intro y
        rw [List.mem_filter, List.mem_singleton]
        exact ⟨fun h => huniq y h.1 h.2, fun h => h ▸ ⟨hx, hxm⟩⟩
      refine ((hfilt.map ι).map _).trans (List.Perm.of_eq ?_)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rcases (isMerged_eq_true_iff x).1 hxm with h | h
      · rw [h, M.flip_flip]
      · rw [h, M.flip_flip, M.vert_rot_eq]
  constructor
  · exact face_base_of_compatible he hbase h'.face_base
  · rw [hY, h'.ordinary]
  · rw [hbase]
    have hw := congrArg List.length (walk_eq_flatMap_sides he (base' f₀))
    rw [walk, List.length_iterate] at hw
    rw [hw, h'.word_eq]
    have hi := congrArg List.length
      (TreeShape.iterate_subdivide h₀ h₁ T 0 0 (base' f₀) hm rfl)
    rw [List.length_iterate] at hi
    rw [hi]
    exact congrArg (fun g => (List.flatMap g _).length) (funext fun y => sides_eq _ _)
  · rw [hbase]
    exact TreeShape.paired_subdivide h₀ h₁ (fun y hy => flip_of_not_merged he hy)
      (fun y hy => flip_of_merged he hy) T _ hm h'.paired
  · intro i hi
    rw [hbase, TreeShape.leaves_subdivide h₀ h₁ T _ hm] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    have hd := h'.disc x hx
    have hh : base' (M'.face (M'.flip x)) = M'.flip x :=
      List.mem_singleton.1 (hd ▸ (mem_walk_iff M' _ _).2 rfl)
    have hf : M.flip (ι x) = ι (M'.flip x) := flip_of_not_merged he (hl x hx)
    rw [hf]
    conv_lhs => rw [← hh, hbase, hh, walk_eq_flatMap_sides he]
    rw [hh] at hd
    rw [hd, List.flatMap_cons, List.flatMap_nil, List.append_nil, isMerged_flip he, hl x hx]
    rfl
  · intro f hf
    obtain ⟨f', rfl⟩ := hsurj f
    obtain ⟨x, hx, he'⟩ := h'.covered f' fun hc => hf (by subst hc; rfl)
    rw [hbase, TreeShape.leaves_subdivide h₀ h₁ T _ hm]
    refine ⟨ι x, List.mem_map_of_mem hx, ?_⟩
    rw [face_flip_image he]
    exact (he.face_eq_iff _ _).1 (he'.trans (h'.face_base f').symm)
  · rw [hfar.nodup_iff, List.nodup_append]
    refine ⟨h'.nodup_far.map he.vertMap_injective, List.nodup_singleton _,
      fun a ha c hc hac => ?_⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    have : he.vertMap p ∈ Set.range he.vertMap := ⟨p, rfl⟩
    rw [he.range_vertMap] at this
    exact this (hac.trans (List.mem_singleton.1 hc))
  · intro p
    rw [hfar.mem_iff, List.mem_append, List.mem_singleton, hbase, ← he.vertMap_vert]
    by_cases hp : p = M.vert d
    · subst hp
      refine iff_of_true (Or.inr rfl) fun hc => ?_
      have : he.vertMap (M'.vert (base' f₀)) ∈ Set.range he.vertMap := ⟨_, rfl⟩
      rw [he.range_vertMap] at this
      exact this hc.symm
    · have : p ∈ Set.range he.vertMap := by
        rw [he.range_vertMap]
        exact hp
      obtain ⟨q, rfl⟩ := this
      rw [List.mem_map_of_injective he.vertMap_injective, h'.far_iff, or_iff_left hp,
        he.vertMap_injective.ne_iff]

end Erasure

end ShortProofs.TuraevViroExtended

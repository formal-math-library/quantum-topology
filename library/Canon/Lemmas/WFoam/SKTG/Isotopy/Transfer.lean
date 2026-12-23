import Canon.Lemmas.WFoam.SKTG.Isotopy.Double

/-!
# Moves in a small part of a diagram and the unzip

A Reidemeister move changes a few words of marks in a small part of a diagram. After the unzip of an
edge the same part contains the copies of these words. When a sequence of moves carries the copies
of the old words to the copies of the new ones, the two unzipped diagrams are isotopic.

## Main results

* `WFoamB.SKTG.leads_unzipNamed`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel

variable {s σ : ℕ → Bool} {d : Diagram Bool} {v v' N : ℕ} {u : List Mark}

theorem Segment.fuse (h : Segment u d) (ε : End) : Segment u (Diagram.fuse ε d) := by
  obtain ⟨w, hw, hu⟩ := h
  suffices H : ∃ w' ∈ (Diagram.fuse ε d).words, w <:+: w' by
    obtain ⟨w', hw', h⟩ := H
    exact ⟨w', hw', hu.trans h⟩
  cases hx : d.strandInto ε with
  | none => exact ⟨w, by rwa [fuse_of_strandInto_eq_none hx], List.infix_refl w⟩
  | some x =>
    cases hy : d.strandFrom ε with
    | none => exact ⟨w, by rwa [fuse_of_strandFrom_eq_none hy], List.infix_refl w⟩
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy]
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
          by_cases hzx : z = x
          · exact ⟨_, List.mem_append_right _ List.mem_cons_self, hzx ▸ List.infix_refl _⟩
          · exact ⟨_, List.mem_append_left _
              (List.mem_map_of_mem ((List.mem_erase_of_ne hzx).2 hz)), List.infix_refl _⟩
        · exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), List.infix_refl w⟩
      · rw [fuse_of_ne hx hy hxy]
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
          by_cases hzx : z = x
          · exact ⟨_, List.mem_append_left _ List.mem_cons_self, hzx ▸ ⟨[], y.2.1, rfl⟩⟩
          by_cases hzy : z = y
          · exact ⟨_, List.mem_append_left _ List.mem_cons_self, hzy ▸ ⟨x.2.1, [], by simp⟩⟩
          · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _
              ((List.mem_erase_of_ne hzy).2 ((List.mem_erase_of_ne hzx).2 hz)))), List.infix_refl _⟩
        · exact ⟨w, List.mem_append_right _ hw, List.infix_refl w⟩

theorem Segment.finish (P : Closing) (h : Segment u d) : Segment u (P.finish d) := by
  have h1 : Segment u (P.fused.foldr Diagram.fuse d) := by
    induction P.fused with
    | nil => exact h
    | cons ε L ih => exact ih.fuse ε
  obtain ⟨w, hw, hu⟩ := h1
  refine ⟨w, ?_, hu⟩
  have h2 : (P.finish d).words = (P.fused.foldr Diagram.fuse d).words :=
    congrArg (· ++ _) List.map_map
  rwa [h2]

/-- Two maps of marks to words that agree on some disjoint parts of a word and on the marks outside
of these parts change the word in the same way. -/
theorem flatMap_eq_of_blocks {α β : Mark → List Mark} {w : List Mark} (hw : w.Nodup)
    {L : List (List Mark)} (hL : ∀ u ∈ L, u <:+: w ∧ u.flatMap α = u.flatMap β)
    (hd : L.flatten.Nodup) (h : ∀ x ∈ w, x ∉ L.flatten → α x = β x) :
    w.flatMap α = w.flatMap β := by
  classical
  induction L generalizing α with
  | nil => exact List.flatMap_congr fun x hx => h x hx List.not_mem_nil
  | cons u L ih =>
    rw [List.flatten_cons, List.nodup_append] at hd
    obtain ⟨hu, hd, hdis⟩ := hd
    set α' : Mark → List Mark := fun x => if x ∈ u then β x else α x with hα'
    have h1 : ∀ {v : List Mark}, (∀ x ∈ v, x ∉ u) → v.flatMap α' = v.flatMap α := fun hv =>
      List.flatMap_congr fun x hx => if_neg (hv x hx)
    have h2 : u.flatMap α' = u.flatMap β := List.flatMap_congr fun x hx => if_pos hx
    have h3 : w.flatMap α' = w.flatMap α := by
      obtain ⟨⟨p, q, rfl⟩, h4⟩ := hL u List.mem_cons_self
      rw [List.nodup_append, List.nodup_append] at hw
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append, h2,
        ← h4, h1 fun x hx hx' => hw.1.2.2 x hx x hx' rfl,
        h1 fun x hx hx' => hw.2.2 x (List.mem_append_right _ hx') x hx rfl]
    rw [← h3]
    refine ih (fun v hv => ?_) hd fun x hx hxL => ?_
    · obtain ⟨h4, h5⟩ := hL v (List.mem_cons_of_mem _ hv)
      refine ⟨h4, (h1 fun x hx hxu => ?_).trans h5⟩
      exact hdis x hxu x (List.mem_flatten.2 ⟨v, hv, hx⟩) rfl
    · by_cases hxu : x ∈ u
      · exact if_pos hxu
      · refine (if_neg hxu).trans (h x hx ?_)
        simp [hxu, hxL]

theorem double_congr {t far : Bool} {w w' : List Mark} {x : Mark}
    (h : ∀ c, x.chord = some c → s c = σ c ∧ (Mark.over c ∈ w ↔ Mark.over c ∈ w') ∧
      (Mark.under c ∈ w ↔ Mark.under c ∈ w')) : double s t w far x = double σ t w' far x := by
  rcases x with (c | c) | ⟨⟩
  · obtain ⟨h1, h2, h3⟩ := h c rfl
    show double s t w far (Mark.over c) = double σ t w' far (Mark.over c)
    simp only [double, h1, h3]
  · obtain ⟨h1, h2, h3⟩ := h c rfl
    show double s t w far (Mark.under c) = double σ t w' far (Mark.under c)
    simp only [double, h1, h2]
  · rfl

/-- The copies of the words `A` on the edge that is unzipped and of the words `B` elsewhere. -/
def doubleAll (s : ℕ → Bool) (t : Bool) (A B : List (List Mark)) : List (List Mark) :=
  A.map (List.flatMap (double s t A.flatten false)) ++
    A.map (List.flatMap (double s t A.flatten true)) ++
      B.map (List.flatMap (double s t A.flatten false))

theorem eq_of_mem_words (hd : d.marks.Nodup) {w w' : List Mark} (hw : w ∈ d.words)
    (hw' : w' ∈ d.words) {x : Mark} (hx : x ∈ w) (hx' : x ∈ w') : w = w' := by
  by_contra hne
  have : Std.Symm (List.Disjoint (α := Mark)) := ⟨fun _ _ h => h.symm⟩
  exact (List.nodup_flatten.1 hd).2.forall hw hw' hne hx hx'

/-- Both copies of the edge are parts of the words of the unzipped diagram. -/
theorem segment_edgeWord (far : Bool) : Segment ((edgeWord v d).flatMap
    (double s (d.vertices.getD v true) (edgeWord v d) far)) (unzipNamed s v v' d) := by
  refine Segment.finish _ ⟨_, ?_, List.infix_refl _⟩
  have h : far = d.vertices.getD v true ∨ far = !(d.vertices.getD v true) := by
    cases far <;> cases d.vertices.getD v true <;> simp
  rcases h with h | h
  · exact List.mem_append_left _ (h ▸ List.mem_cons_self)
  · exact List.mem_append_left _ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)

/-- The other words are parts of the words of the unzipped diagram. -/
theorem Segment.unzipNamed (h : Segment u (edgeRest v d)) : Segment
    (u.flatMap (double s (d.vertices.getD v true) (edgeWord v d) false))
      (SKTG.unzipNamed s v v' d) := by
  refine Segment.finish _ ?_
  obtain ⟨w, hw, hu⟩ := h.bindMarks (double s (d.vertices.getD v true) (edgeWord v d) false)
  exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw), hu⟩

/-- **Moves in a small part of a diagram and the unzip.** -/
theorem leads_unzipNamed {M : List LocalMove} {A B : List (List Mark)} {θ : Mark → List Mark}
    (hd : (edgeWord v d ++ (edgeRest v d).marks).Nodup) (hA : ∀ u ∈ A, u <:+: edgeWord v d)
    (hB : ∀ u ∈ B, Segment u (edgeRest v d)) (hnA : A.flatten.Nodup) (hnB : B.flatten.Nodup)
    (hl : ∀ x ∈ A.flatten ++ B.flatten, ∃ c < N, x.chord = some c)
    (hl' : ∀ x ∈ edgeWord v d ++ (edgeRest v d).marks, ∀ c < N, x.chord = some c →
      x ∈ A.flatten ++ B.flatten)
    (hθ : ∀ x : Mark, (∀ c < N, x.chord ≠ some c) → θ x = [x])
    (hθ' : ∀ x ∈ A.flatten ++ B.flatten, ∀ y ∈ θ x, ∃ c < N, y.chord = some c)
    (hσ : ∀ c < N, s c = σ c)
    (hrun : run (4 * N) (fun k => σ (k / 4)) M (doubleAll σ (d.vertices.getD v true) A B) =
      some (doubleAll σ (d.vertices.getD v true) (A.map (List.flatMap θ))
        (B.map (List.flatMap θ)))) :
    Leads (fun k => s (k / 4)) (unzipNamed s v v' d) (unzipNamed s v v' (d.bindMarks θ)) := by
  set t := d.vertices.getD v true with ht
  set W := edgeWord v d with hW
  set R := edgeRest v d with hR
  have hAW : ∀ x ∈ A.flatten, x ∈ W := fun x hx => by
    obtain ⟨u, hu, hx⟩ := List.mem_flatten.1 hx
    exact (hA u hu).subset hx
  have hBR : ∀ x ∈ B.flatten, x ∈ R.marks := fun x hx => by
    obtain ⟨u, hu, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨w, hw, h⟩ := hB u hu
    exact mem_marks_of_mem_words hw (h.subset hx)
  have hdis : ∀ x ∈ W, x ∉ R.marks := fun x hx hx' =>
    (List.nodup_append.1 hd).2.2 x hx x hx' rfl
  -- the marks in the small part that lie on the edge
  have hloc : ∀ x : Mark, (∃ c < N, x.chord = some c) → (x ∈ W ↔ x ∈ A.flatten) :=
    fun x ⟨c, hc, e⟩ => ⟨fun hx => (List.mem_append.1 (hl' x (List.mem_append_left _ hx) c hc
      e)).resolve_right fun h => hdis x hx (hBR x h), hAW x⟩
  have d1 : ∀ far x, (∃ c < N, x.chord = some c) →
      double s t W far x = double σ t A.flatten far x := fun far x ⟨c, hc, e⟩ =>
    double_congr fun c' e' => by
      obtain rfl : c = c' := Option.some.inj (e.symm.trans e')
      exact ⟨hσ c hc, hloc _ ⟨c, hc, rfl⟩, hloc _ ⟨c, hc, rfl⟩⟩
  have hθW : ∀ y : Mark, (∀ c < N, y.chord ≠ some c) → (y ∈ W.flatMap θ ↔ y ∈ W) := by
    intro y hy
    constructor
    · intro h
      obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 h
      by_cases hxl : ∃ c < N, x.chord = some c
      · obtain ⟨c, hc, e⟩ := hθ' x (List.mem_append_left _ ((hloc x hxl).1 hx)) y hyx
        exact absurd e (hy c hc)
      · rw [hθ x fun c hc e => hxl ⟨c, hc, e⟩, List.mem_singleton] at hyx
        exact hyx ▸ hx
    · exact fun h => List.mem_flatMap.2 ⟨y, h, by rw [hθ y hy]; exact List.mem_singleton_self y⟩
  have d2 : ∀ far x, (∀ c < N, x.chord ≠ some c) →
      double s t (W.flatMap θ) far x = double s t W far x := fun far x hx =>
    double_congr fun c e => by
      have hc : ∀ c' < N, some c ≠ some c' := fun c' hc' e' => hx c' hc' (e.trans e')
      exact ⟨rfl, hθW _ hc, hθW _ hc⟩
  have hθA : ∀ y : Mark, (∃ c < N, y.chord = some c) →
      (y ∈ W.flatMap θ ↔ y ∈ (A.map (List.flatMap θ)).flatten) := by
    intro y ⟨c, hc, e⟩
    constructor
    · intro h
      obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 h
      by_cases hxl : ∃ c < N, x.chord = some c
      · obtain ⟨u, hu, hxu⟩ := List.mem_flatten.1 ((hloc x hxl).1 hx)
        exact List.mem_flatten.2 ⟨_, List.mem_map_of_mem hu, List.mem_flatMap.2 ⟨x, hxu, hyx⟩⟩
      · rw [hθ x fun c hc e => hxl ⟨c, hc, e⟩, List.mem_singleton] at hyx
        exact absurd ⟨c, hc, hyx ▸ e⟩ hxl
    · intro h
      obtain ⟨u', hu', hy⟩ := List.mem_flatten.1 h
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
      obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
      exact List.mem_flatMap.2 ⟨x, (hA u hu).subset hx, hyx⟩
  have d3 : ∀ far x, (∃ c < N, x.chord = some c) → double s t (W.flatMap θ) far x =
      double σ t (A.map (List.flatMap θ)).flatten far x := fun far x ⟨c, hc, e⟩ =>
    double_congr fun c' e' => by
      obtain rfl : c = c' := Option.some.inj (e.symm.trans e')
      exact ⟨hσ c hc, hθA _ ⟨c, hc, rfl⟩, hθA _ ⟨c, hc, rfl⟩⟩
  have d1' : ∀ far, ∀ u : List Mark, (∀ x ∈ u, ∃ c < N, x.chord = some c) →
      u.flatMap (double σ t A.flatten far) = u.flatMap (double s t W far) := fun far u hu =>
    List.flatMap_congr fun x hx => (d1 far x (hu x hx)).symm
  have hlA : ∀ u ∈ A, ∀ x ∈ u, ∃ c < N, x.chord = some c := fun u hu x hx =>
    hl x (List.mem_append_left _ (List.mem_flatten.2 ⟨u, hu, hx⟩))
  have hlB : ∀ u ∈ B, ∀ x ∈ u, ∃ c < N, x.chord = some c := fun u hu x hx =>
    hl x (List.mem_append_right _ (List.mem_flatten.2 ⟨u, hu, hx⟩))
  have hshow : Shows (4 * N) (doubleAll σ t A B) (unzipNamed s v v' d) := by
    refine ⟨fun u' hu' => ?_, fun x hx k hk hxk => ?_⟩
    · rcases List.mem_append.1 hu' with hu' | hu'
      · obtain ⟨u, hu, far, rfl⟩ : ∃ u ∈ A, ∃ far, u' = u.flatMap (double σ t A.flatten far) := by
          rcases List.mem_append.1 hu' with hu' | hu' <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
          exacts [⟨u, hu, _, rfl⟩, ⟨u, hu, _, rfl⟩]
        rw [d1' far u (hlA u hu)]
        exact (segment_edgeWord far).of_infix ((hA u hu).flatMap _)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
        rw [d1' false u (hlB u hu)]
        exact (hB u hu).unzipNamed
    · have hk' : k / 4 < N := by omega
      have hmem : ∀ far (L : List (List Mark)), ∀ y ∈ L.flatten, y.chord = some (k / 4) →
          x ∈ double s t W far y →
            ∃ u ∈ L.map (List.flatMap (double σ t A.flatten far)), x ∈ u := by
        intro far L y hy hc hxy
        obtain ⟨u, hu, hyu⟩ := List.mem_flatten.1 hy
        exact ⟨_, List.mem_map_of_mem hu, List.mem_flatMap.2 ⟨y, hyu,
          d1 far y ⟨_, hk', hc⟩ ▸ hxy⟩⟩
      rcases mem_marks_unzipNamed hx with ⟨far, y, hy, h⟩ | ⟨y, hy, h⟩
      · have hc := chord_double h hxk
        obtain ⟨u, hu, hxu⟩ := hmem far A y ((hloc y ⟨_, hk', hc⟩).1 hy) hc h
        cases far
        exacts [⟨u, List.mem_append_left _ (List.mem_append_left _ hu), hxu⟩,
          ⟨u, List.mem_append_left _ (List.mem_append_right _ hu), hxu⟩]
      · have hc := chord_double h hxk
        have hyB := (List.mem_append.1 (hl' y (List.mem_append_right _ hy) _ hk' hc)).resolve_left
          fun h => hdis y (hAW y h) hy
        obtain ⟨u, hu, hxu⟩ := hmem false B y hyB hc h
        exact ⟨u, List.mem_append_right _ hu, hxu⟩
  obtain ⟨ψ, h1, h2, h3⟩ := leads_of_run (s := fun k => s (k / 4)) hrun hshow
    fun k hk => hσ _ (by omega)
  unfold doubleAll at h2
  rw [List.map_append, List.map_append] at h2
  obtain ⟨h2, h5⟩ := List.append_inj h2 (by simp)
  obtain ⟨h2, h4⟩ := List.append_inj h2 (by simp)
  rw [List.map_map, List.map_map, List.map_inj_left] at h2 h4 h5
  have hchange : ∀ far, ∀ u : List Mark, (∀ x ∈ u, ∃ c < N, x.chord = some c) →
      (∀ x ∈ u, x ∈ A.flatten ++ B.flatten) →
      (u.flatMap (double σ t A.flatten far)).flatMap ψ =
        (u.flatMap θ).flatMap (double σ t (A.map (List.flatMap θ)).flatten far) →
      u.flatMap (fun x => (θ x).flatMap (double s t (W.flatMap θ) far)) =
        u.flatMap fun x => (double s t W far x).flatMap ψ := by
    intro far u hu hu' h
    rw [← List.flatMap_assoc, ← List.flatMap_assoc, ← d1' far u hu, h]
    refine List.flatMap_congr fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
    exact d3 far y (hθ' x (hu' x hx) y hyx)
  have hkeep : ∀ far, ∀ x : Mark, (∀ c < N, x.chord ≠ some c) →
      (θ x).flatMap (double s t (W.flatMap θ) far) = (double s t W far x).flatMap ψ := by
    intro far x hx
    rw [hθ x hx, List.flatMap_singleton, d2 far x hx]
    refine (List.flatMap_singleton' _).symm.trans (List.flatMap_congr fun y hy => (h3 y ?_).symm)
    exact fun k hk e => hx (k / 4) (by omega) (chord_double hy e)
  have h6 : ∀ far, (W.flatMap θ).flatMap (double s t (W.flatMap θ) far) =
      (W.flatMap (double s t W far)).flatMap ψ := by
    intro far
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine flatMap_eq_of_blocks (List.nodup_append.1 hd).1 (fun u hu => ⟨hA u hu,
      hchange far u (hlA u hu) (fun x hx => List.mem_append_left _
        (List.mem_flatten.2 ⟨u, hu, hx⟩)) ?_⟩) hnA fun x hx hxA => hkeep far x fun c hc e => ?_
    · cases far
      exacts [h2 u hu, h4 u hu]
    · exact hxA ((hloc x ⟨c, hc, e⟩).1 hx)
  have h7 : ∀ w ∈ R.words, (w.flatMap θ).flatMap (double s t (W.flatMap θ) false) =
      (w.flatMap (double s t W false)).flatMap ψ := by
    intro w hw
    have hRn := (List.nodup_append.1 hd).2.1
    rw [List.flatMap_assoc, List.flatMap_assoc]
    refine flatMap_eq_of_blocks ((List.nodup_flatten.1 hRn).1 w hw)
      (L := B.filter fun u => u <:+: w) (fun u hu => ?_)
      (hnB.sublist (List.Sublist.flatten List.filter_sublist))
      fun x hx hxB => hkeep false x fun c hc e => hxB ?_
    · obtain ⟨hu, h⟩ := List.mem_filter.1 hu
      exact ⟨of_decide_eq_true h, hchange false u (hlB u hu) (fun x hx => List.mem_append_right _
        (List.mem_flatten.2 ⟨u, hu, hx⟩)) (h5 u hu)⟩
    · have hxR := mem_marks_of_mem_words hw hx
      have hxB' := (List.mem_append.1 (hl' x (List.mem_append_right _ hxR) c hc e)).resolve_left
        fun h => hdis x (hAW x h) hxR
      obtain ⟨u, hu, hxu⟩ := List.mem_flatten.1 hxB'
      obtain ⟨w', hw', hi⟩ := hB u hu
      obtain rfl := eq_of_mem_words hRn hw hw' hx (hi.subset hxu)
      exact List.mem_flatten.2 ⟨u, List.mem_filter.2 ⟨hu, decide_eq_true hi⟩, hxu⟩
  have h8 : unzipNamed s v v' (d.bindMarks θ) = (unzipNamed s v v' d).bindMarks ψ := by
    unfold unzipNamed
    rw [← Closing.finish_bindMarks, edgeWord_bindMarks, edgeRest_bindMarks]
    refine congrArg (unzipClosing v v' d.ends d.vertices).finish ?_
    have e1 : (R.bindMarks θ).bindMarks (double s t (W.flatMap θ) false) =
        (R.bindMarks (double s t W false)).bindMarks ψ := by
      simp only [bindMarks_eq_reword, reword_reword]
      exact reword_congr h7 _
    show unzipPre v v' ((W.flatMap θ).flatMap (double s t (W.flatMap θ) t))
      ((W.flatMap θ).flatMap (double s t (W.flatMap θ) !t))
        ((R.bindMarks θ).bindMarks (double s t (W.flatMap θ) false)) = _
    rw [h6, h6, e1]
    rfl
  rw [h8]
  exact h1

end WFoamB.SKTG

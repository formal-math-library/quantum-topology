import Canon.Lemmas.WFoam.SKTG.Isotopy.Pass
import Canon.Lemmas.WFoam.SKTG.Plane.Insert

/-!
# Tangles slid along the edges of a plane diagram

A tangle with two ends is put into an edge or a closed component of a plane diagram. The place at
which it is put does not matter: the crossings of the edge are moved over or under the tangle, one
after the other.

## Main results

* `WFoamB.SKTG.isotopic_plug_cutEdge`, `WFoamB.SKTG.isotopic_plug_cutLoop`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {T S J J' : Diagram Bool} {i : ℕ}

theorem bindMarks_plug {φ : Mark → List Mark} (h : ∀ z ∈ S.marks,
    φ (z.map (· + J.chords.length)) = [z.map (· + J.chords.length)]) :
    (plug i J S).bindMarks φ = plug i (J.bindMarks φ) S := by
  have happ : ∀ u v : List Mark, (u ++ v).flatMap φ = u.flatMap φ ++ v.flatMap φ := fun u v =>
    List.flatMap_append
  have hS : ∀ w : List Mark, (∀ z ∈ w, z ∈ S.marks) →
      (w.map (Mark.map (· + J.chords.length))).flatMap φ = w.map (Mark.map (· + J.chords.length)) :=
    fun w hw => by
      rw [List.flatMap_map, List.map_eq_flatMap]
      exact List.flatMap_congr fun z hz => h z (hw z hz)
  have e : (juxt J S).reword (fun w => w.flatMap φ) (juxt J S).chords = juxt (J.bindMarks φ) S := by
    unfold reword juxt bindMarks
    simp only [setStrands, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
      List.map_append, List.map_map, Function.comp_def]
    congr 2
    · exact List.map_congr_left fun s hs => by
        rw [hS _ fun z hz => mem_marks.2 (Or.inl ⟨s, hs, hz⟩)]
    · exact List.map_congr_left fun w hw => hS _ fun z hz => mem_marks.2 (Or.inr ⟨w, hw, hz⟩)
  unfold plug
  rw [← e, fuse_reword _ _ happ, fuse_reword _ _ happ, ← chords_fuse (End.tangle (J.ends + i)),
    ← chords_fuse (End.tangle (J.ends + (1 - i)))]
  rfl

/-- **The two ends of a plane tangle that is put into a diagram.** Values in a group on the places
that invert along the pieces and multiply to one around the crossings and vertices of the tangle are
opposite at the two ends of the tangle. -/
theorem mul_eq_one_of_plug {s : ℕ → Bool} {A B : Mark} {u v : List Mark} {e e' : End}
    (hS : IsDiagram S) (h2 : S.ends = 2) (hi : i = 0 ∨ i = 1) (hi₀ : End.tangle i ∈ S.starts)
    (hi₁ : End.tangle (1 - i) ∈ S.stops) (h₀ : (juxt J S).starts.Nodup)
    (h₁ : (juxt J S).stops.Nodup) (hA : (e, u ++ [A], End.tangle (J.ends + i)) ∈ J.strands)
    (hB : (End.tangle (J.ends + (1 - i)), B :: v, e') ∈ J.strands)
    (hs : ∀ c < S.chords.length, s (c + J.chords.length) = sgn S c) {G : Type} [Group G]
    {f : Port → G} (hf : ∀ l ∈ links (plug i J S), f l.2 = (f l.1)⁻¹)
    (hc : ∀ r, (∃ c < S.chords.length, point r = Sum.inl (c + J.chords.length)) ∨
      (∃ v < S.vertices.length, point r = Sum.inr (Sum.inl (v + J.vertices.length))) →
        ((r :: aroundPort s r).map f).prod = 1) :
    f (Sum.inl (B, false)) * f (Sum.inl (A, true)) = 1 := by
  set x := End.tangle (J.ends + i) with hx
  set y := End.tangle (J.ends + (1 - i)) with hy
  have hxy : y ≠ x := fun e => by have := Sum.inl.inj e; omega
  have hsx : End.map (· + J.ends) (· + J.vertices.length) (· + J.caps) (End.tangle i) = x :=
    congrArg End.tangle (Nat.add_comm ..)
  have hsy : End.map (· + J.ends) (· + J.vertices.length) (· + J.caps) (End.tangle (1 - i)) = y :=
    congrArg End.tangle (Nat.add_comm ..)
  have hst : (juxt J S).starts = J.starts ++ S.starts.map
      (End.map (· + J.ends) (· + J.vertices.length) (· + J.caps)) := by
    simp [Diagram.starts, juxt, Function.comp_def]
  have hsp : (juxt J S).stops = J.stops ++ S.stops.map
      (End.map (· + J.ends) (· + J.vertices.length) (· + J.caps)) := by
    simp [Diagram.stops, juxt, Function.comp_def]
  have hfol : Follows (·⁻¹) (fun x i => f (Sum.inl (x, i))) (fun e => f (Sum.inr e))
      (fun e => f (Sum.inr e)) ([y, x].foldr fuse (juxt J S)) :=
    (forall_mem_links_iff inv_involutive).1 hf
  obtain ⟨M, hM⟩ := (follows_foldr_fuse inv_involutive (by simpa using hxy) h₀ h₁ fun ε hε => by
      rw [hst, hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
      rcases hε with rfl | rfl
      · exact ⟨List.mem_append_left _ (List.mem_map.2 ⟨_, hB, rfl⟩),
          List.mem_append_right _ (List.mem_map.2 ⟨_, hi₁, hsy⟩)⟩
      · exact ⟨List.mem_append_right _ (List.mem_map.2 ⟨_, hi₀, hsx⟩),
          List.mem_append_left _ (List.mem_map.2 ⟨_, hA, rfl⟩)⟩).1 hfol
  obtain ⟨hJ, hSf⟩ := follows_juxt.1 hM
  have hA' : f (Sum.inl (A, true)) = M x := by
    obtain ⟨m, -, -, h⟩ := (runs_append inv_involutive).1 (hJ.1 _ hA)
    simpa using h.symm
  have hB' : f (Sum.inl (B, false)) = (M y)⁻¹ := by
    simpa using (hJ.1 _ hB).1
  set z : Port → G := Sum.elim (fun p => f (Sum.inl (p.1.map (· + J.chords.length), p.2))) fun e =>
    if e = End.tangle i then M x else if e = End.tangle (1 - i) then (M y)⁻¹
      else f (Sum.inr (e.map (· + J.ends) (· + J.vertices.length) (· + J.caps))) with hz
  have hne : (End.tangle (1 - i) : End) ≠ End.tangle i := fun e => by have := Sum.inl.inj e; omega
  have zi : z (Sum.inr (End.tangle i)) = M x := if_pos rfl
  have zj : z (Sum.inr (End.tangle (1 - i))) = (M y)⁻¹ := (if_neg hne).trans (if_pos rfl)
  have zl : ∀ v l, z (Sum.inr (End.leg v l)) = f (Sum.inr (End.leg (v + J.vertices.length) l)) :=
    fun v l => by
      have h : ∀ k, End.leg v l ≠ End.tangle k := fun k => Sum.inr_ne_inl
      simp only [hz, Sum.elim_inr]
      rw [if_neg (h _), if_neg (h _)]
      rfl
  have key := hS.prod_ends_eq_one z ((forall_mem_links_iff inv_involutive).2 ?_) (fun c hc' => ?_)
    fun v hv => ?_
  · rw [hA', hB']
    rw [h2] at key
    rcases hi with rfl | rfl
    · exact mul_eq_one_comm.1 (by simpa [zi, zj, List.range_succ] using key)
    · simpa [zi, zj, List.range_succ] using key
  · have hinj := End.map_injective (fun _ _ h => Nat.add_right_cancel h : (· + J.ends).Injective)
      (fun _ _ h => Nat.add_right_cancel h : (· + J.vertices.length).Injective)
      (fun _ _ h => Nat.add_right_cancel h : (· + J.caps).Injective)
    refine (follows_congr (fun _ _ => rfl) (fun ε hε => ?_) fun ε hε => ?_).1 hSf
    · have n1 : ε ≠ End.tangle (1 - i) := fun h => HasSkeleton.not_mem_stops hS.1.1 hε (h ▸ hi₁)
      have n2 : ε.map (· + J.ends) (· + J.vertices.length) (· + J.caps) ≠ y := fun h =>
        n1 (hinj (h.trans hsy.symm))
      by_cases n3 : ε = End.tangle i
      · simp [hz, n3, hsx]
      · have n4 : ε.map (· + J.ends) (· + J.vertices.length) (· + J.caps) ≠ x := fun h =>
          n3 (hinj (h.trans hsx.symm))
        simp [hz, n1, n2, n3, n4]
    · have n1 : ε ≠ End.tangle i := fun h => HasSkeleton.not_mem_stops hS.1.1 hi₀ (h ▸ hε)
      have n2 : ε.map (· + J.ends) (· + J.vertices.length) (· + J.caps) ≠ x := fun h =>
        n1 (hinj (h.trans hsx.symm))
      by_cases n3 : ε = End.tangle (1 - i)
      · simp [hz, n3, hsy, hne]
      · have n4 : ε.map (· + J.ends) (· + J.vertices.length) (· + J.caps) ≠ y := fun h =>
          n3 (hinj (h.trans hsy.symm))
        simp [hz, n1, n2, n3, n4]
  · have := hc (Sum.inl (Mark.over (c + J.chords.length), true)) (Or.inl ⟨c, hc', rfl⟩)
    simp only [aroundPort, hs c hc'] at this
    cases h : sgn S c <;> simpa [List.iterate, turn, h, hz, Mark.map] using this
  · have := hc (Sum.inr (End.leg (v + J.vertices.length) 0)) (Or.inr ⟨v, hv, rfl⟩)
    simpa [List.iterate, turn, aroundPort, zl] using this

/-- The marks of a diagram with a tangle put into it. -/
theorem mem_marks_plug {x : Mark} : x ∈ (plug i J S).marks ↔
    x ∈ J.marks ∨ ∃ y ∈ S.marks, y.map (· + J.chords.length) = x := by
  show x ∈ (fuse _ (fuse _ (juxt J S))).marks ↔ _
  rw [mem_marks_fuse, mem_marks_fuse, (marks_juxt_perm J S).mem_iff, List.mem_append, List.mem_map]

/-- The piece put into the gap, when it crosses another piece next to a mark with the name `κ`. -/
theorem pass_eq_bindMarks {κ c : ℕ} {up k : Bool} {z : Mark} (hz : z.chord = some κ)
    (D : Diagram Bool) :
    pass κ up c (Sum.inl (z, k)) D =
      D.bindMarks fun y => if y = z then [legMark up c] else core κ [pieceMark up c] y := by
  have hzw : z ≠ Mark.wen := by rintro rfl; cases hz
  have e : D.bindMarks (fun y => if y = z then [legMark up c] else core κ [pieceMark up c] y) =
      D.dress (fun y => if y = z then [legMark up c] else core κ [pieceMark up c] y) (fun _ => [])
        D.chords := by
    unfold bindMarks dress
    simp only [List.nil_append, List.reverse_nil, List.append_nil]
    rfl
  rw [e]
  unfold pass weave
  refine dress_congr _ (fun y _ => ?_) fun ε => if_neg Sum.inr_ne_inl
  by_cases hy : y = z
  · subst hy
    cases k <;> simp [core, hzw, hz]
  · simp [hy]

/-- **A crossing is moved past the place at which a tangle is put.** In `J` the passage of the
crossing `c` is next to one end of the cut and in `J'` next to the other. -/
theorem isotopic_plug_of_nextTo {up : Bool} {c : ℕ} (hS : IsDiagram S) (h2 : S.ends = 2)
    (hi : i = 0 ∨ i = 1) (hi₀ : End.tangle i ∈ S.starts) (hi₁ : End.tangle (1 - i) ∈ S.stops)
    (hJ : (J.setEnds (J.ends + 2)).Valid) (hJ' : (J'.setEnds (J'.ends + 2)).Valid)
    (hw : Mark.wen ∉ J.marks) (hn₀ : (juxt J S).starts.Nodup) (hn₁ : (juxt J S).stops.Nodup)
    (ha : End.tangle (J.ends + i) ∈ J.stops) (hb : End.tangle (J.ends + (1 - i)) ∈ J.starts)
    (hc : c < J.chords.length) (hd : dropLegMark up c J = dropLegMark up c J')
    (hx : NextTo (legMark up c) (End.tangle (J.ends + (1 - i))) J)
    (hx' : NextTo (legMark up c) (End.tangle (J.ends + i)) J')
    (h₀ : IsDiagram (plug i J S)) (h₁ : IsDiagram (plug i J' S)) :
    Isotopic (plug i J S) (plug i J' S) := by
  set κ := J.chords.length + S.chords.length with hκ
  set a := End.tangle (J.ends + i) with haE
  set b := End.tangle (J.ends + (1 - i)) with hbE
  have hab : a ≠ b := fun e => by have := Sum.inl.inj e; omega
  set J₀ := dropLegMark up c J with hJ₀
  set F : Mark → List Mark := fun z => if z = pieceMark up c then [Mark.wen] else [z] with hF
  set g : End → List Mark := fun ε => if ε = b then [Mark.under κ] else if ε = a
    then [Mark.over κ] else []
    with hg
  set J₂ := J₀.dress F g J.chords with hJ₂
  -- the marks of `J`
  have hJm : ∀ z ∈ J.marks, ∃ k < J.chords.length, z.chord = some k := fun z hz => by
    rcases hJ.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
    exacts [absurd hz hw, ⟨k, hk, rfl⟩, ⟨k, hk, rfl⟩]
  have hSm : ∀ z ∈ S.marks, ∃ k < S.chords.length,
      (z.map (· + J.chords.length)).chord = some (k + J.chords.length) := fun z hz => by
    rcases hS.1.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
    exacts [absurd hz hS.2.2.1, ⟨k, hk, rfl⟩, ⟨k, hk, rfl⟩]
  have key : ∀ {z : Mark} {ε : End} {k : Bool} {J' : Diagram Bool}, z.chord = some κ →
      (∀ e, (g e).flatMap (fun y => if y = z then [legMark up c] else core κ [pieceMark up c] y) =
        if e = ε then [legMark up c] else []) →
      J' = J₀.dress (fun z => [z]) (fun e => if e = ε then [legMark up c] else []) J.chords →
      plug i J' S = pass κ up c (Sum.inl (z, k)) (plug i J₂ S) := by
    intro z ε k J' hz hge hJ'
    have hφ : ∀ y : Mark, ∀ k < κ, y.chord = some k →
        (if y = z then [legMark up c] else core κ [pieceMark up c] y) = [y] := fun y k hk hy => by
      have h1 : y.chord ≠ some κ := fun e => hk.ne (Option.some.inj (hy.symm.trans e))
      rw [if_neg fun e : y = z => h1 (e ▸ hz), core_of_ne (fun e => by rw [e] at hy; cases hy) h1]
    rw [pass_eq_bindMarks hz, bindMarks_plug fun y hy => ?_, hJ', hJ₂, bindMarks_dress]
    · refine congrArg (plug i · S) (dress_congr _ (fun y hy => ?_) fun e => (hge e).symm)
      by_cases hyx : y = pieceMark up c
      · have hzw : Mark.wen ≠ z := by rintro rfl; cases hz
        simp [hF, hyx, hzw, core]
      · obtain ⟨y', hy', h⟩ := (mem_marks_bindMarks _ _ _).1 hy
        have : y = y' := by
          split_ifs at h
          · exact absurd h List.not_mem_nil
          · exact List.mem_singleton.1 h
        obtain ⟨k, hk, h⟩ := hJm y (this ▸ hy')
        simp only [hF, if_neg hyx, List.flatMap_singleton]
        exact (hφ y k (by omega) h).symm
    · intro e y _
      unfold core
      split_ifs <;> simp
    · obtain ⟨k, hk, h⟩ := hSm y hy
      exact hφ _ (k + J.chords.length) (by omega) h
  -- the two diagrams arise from the one with a gap
  have hdrop : ∀ {J' : Diagram Bool} {ε : End}, (J'.setEnds (J'.ends + 2)).Valid →
      c < J'.chords.length → NextTo (legMark up c) ε J' →
      J' = (dropLegMark up c J').dress (fun z => [z])
        (fun e => if e = ε then [legMark up c] else [])
        J'.chords := fun {J' ε} hV hc hn => by
    have hm : legMark up c ∈ J'.marks := by
      have := hV.mem_marks hc
      cases up
      exacts [this.1, this.2]
    have hcount : J'.marks.count (legMark up c) = 1 := by
      have hxw : (legMark up c) ≠ Mark.wen := by cases up <;> exact nofun
      rw [← List.count_filter (p := fun x => decide (x ≠ Mark.wen)) (by simpa using hxw)]
      exact List.count_eq_one_of_mem (hV.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range))
        (List.mem_filter.2 ⟨hm, by simpa using hxw⟩)
    exact congrArg (fun d => d.setEnds J'.ends) (eq_dress_dropLegMark hV hcount hn)
  have hcore : ∀ w, core κ w (Mark.over κ) = [] ∧ core κ w (Mark.under κ) = [] := fun w =>
    ⟨(if_neg (over_ne_wen κ)).trans (if_pos rfl), (if_neg (under_ne_wen κ)).trans (if_pos rfl)⟩
  have hch : J'.chords = J.chords := (congrArg chords hd).symm
  have hX : plug i J S = pass κ up c (Sum.inl (Mark.under κ, false)) (plug i J₂ S) := by
    refine key (ε := b) rfl (fun e => ?_) (hdrop hJ hc hx)
    by_cases e1 : e = b
    · simp [hg, e1]
    by_cases e2 : e = a
    · simp [hg, e2, hab, hcore, over_ne]
    · simp [hg, e1, e2]
  have hX' : plug i J' S = pass κ up c (Sum.inl (Mark.over κ, !false)) (plug i J₂ S) := by
    refine key (ε := a) rfl (fun e => ?_) ?_
    · by_cases e2 : e = a
      · simp [hg, e2, hab]
      by_cases e1 : e = b
      · simp [hg, e1, hab.symm, hcore, (over_ne _ _).symm]
      · simp [hg, e1, e2]
    · rw [hd, ← hch]
      exact hdrop hJ' (hch ▸ hc) hx'
  have hch₂ : (plug i J₂ S).chords = J.chords ++ S.chords := by
    show (fuse _ (fuse _ (juxt J₂ S))).chords = _
    rw [chords_fuse, chords_fuse, chords_juxt]
    rfl
  have hve₂ : (plug i J₂ S).vertices = J.vertices ++ S.vertices := by
    show (fuse _ (fuse _ (juxt J₂ S))).vertices = _
    rw [vertices_fuse, vertices_fuse]
    rfl
  rw [hX] at h₀ ⊢
  rw [hX'] at h₁ ⊢
  refine isotopic_pass (N :=
    (Finset.range S.chords.length).image (fun k => Sum.inl (k + J.chords.length)) ∪
    (Finset.range S.vertices.length).image (fun v => Sum.inr (Sum.inl (v + J.vertices.length))))
      h₀ h₁
    (by rw [hch₂, List.length_append]) ?_ (by rw [hch₂, List.length_append]; omega) (fun ν hν => ?_)
    fun f hf hr => ?_
  · have hxc : ∀ z ∈ (plug i J₂ S).marks, z.chord ≠ some c := by
      intro z hz hzc
      rcases mem_marks_plug.1 hz with hz | ⟨y, hy, rfl⟩
      · rcases List.mem_append.1 ((marks_dress_perm _ _ _ _).mem_iff.1 hz) with hz | hz
        · obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
          obtain ⟨y', -, hy⟩ := (mem_marks_bindMarks _ _ _).1 hy
          simp only [hF] at hz
          split_ifs at hz hy with h1 h2 h2
          · exact absurd hy List.not_mem_nil
          · rw [List.mem_singleton.1 hz] at hzc
            cases hzc
          · exact absurd hy List.not_mem_nil
          · obtain rfl := List.mem_singleton.1 hz
            obtain rfl := List.mem_singleton.1 hy
            rcases z with (k | k) | ⟨⟩ <;> cases hzc <;> cases up
            exacts [h2 rfl, h1 rfl, h1 rfl, h2 rfl]
        · obtain ⟨ε, -, hz⟩ := List.mem_flatMap.1 hz
          have hκc : κ = c := by
            simp only [hg] at hz
            split_ifs at hz
            · rw [List.mem_singleton.1 hz] at hzc
              exact Option.some.inj hzc
            · rw [List.mem_singleton.1 hz] at hzc
              exact Option.some.inj hzc
            · exact absurd hz List.not_mem_nil
          omega
      · obtain ⟨k, hk, h⟩ := hSm y hy
        have := Option.some.inj (h.symm.trans hzc)
        omega
    exact fun h => h.elim (fun h => hxc _ h rfl) fun h => hxc _ h rfl
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hν
    rcases hν with ⟨k, hk, rfl⟩ | ⟨v, hv, rfl⟩
    · simp only [hch₂, List.length_append]
      omega
    · simp only [hve₂, List.length_append]
      omega
  · obtain ⟨sa, hsa, ea⟩ := List.mem_map.1 ha
    obtain ⟨sb, hsb, eb⟩ := List.mem_map.1 hb
    have hA : (sa.1, (g sa.1 ++
      (sa.2.1.flatMap fun z => if z = legMark up c then [] else [z]).flatMap F) ++
        [Mark.over κ], a) ∈ J₂.strands := by
      refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨sa, hsa, rfl⟩, ?_⟩
      dsimp only at ea ⊢
      simp [ea, hg, hab]
    have hB : (b, Mark.under κ ::
      ((sb.2.1.flatMap fun z => if z = legMark up c then [] else [z]).flatMap F ++
        (g sb.2.2).reverse), sb.2.2) ∈ J₂.strands := by
      refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨sb, hsb, rfl⟩, ?_⟩
      dsimp only at eb ⊢
      simp [eb, hg]
    refine mul_eq_one_of_plug hS h2 hi hi₀ hi₁ ?_ ?_ hA hB ?_ hf fun r h => hr r ?_
    · rwa [show (juxt J₂ S).starts = (juxt J S).starts by
        simp [Diagram.starts, juxt, hJ₂, dress, hJ₀, dropLegMark, bindMarks, Function.comp_def]]
    · rwa [show (juxt J₂ S).stops = (juxt J S).stops by
        simp [Diagram.stops, juxt, hJ₂, dress, hJ₀, dropLegMark, bindMarks, Function.comp_def]]
    · exact fun k _ => (sgn_of_chords_eq (T := J₂) hch₂).2 k
    · simpa [eq_comm, show J₂.chords = J.chords from rfl,
        show J₂.vertices = J.vertices from rfl] using h

/-- Every passage through a crossing is one of the moved piece or of the other one. -/
theorem exists_legMark {x : Mark} (hx : x ≠ Mark.wen) : ∃ up c, x = legMark up c := by
  rcases x with (c | c) | ⟨⟩
  exacts [⟨false, c, rfl⟩, ⟨true, c, rfl⟩, absurd rfl hx]

/-- **A tangle put into an edge may be slid along it.** -/
theorem isotopic_plug_cutEdge (hT : IsDiagram T) (hS : IsDiagram S) (h : Insertable S) {t : Strand}
    (ht : t ∈ T.strands) (m m' : ℕ) :
    let i := if S.isOut (End.tangle 0) then 1 else 0
    IsDiagram (plug i (cutEdge t m i T) S) ∧
      Isotopic (plug i (cutEdge t m i T) S) (plug i (cutEdge t m' i T) S) := by
  have hd := fun m => hT.plug_cutEdge hS h ht m
  obtain ⟨hi, hi₀, hi₁⟩ := h.exists_ends hS.1.1
  dsimp only at hi hi₀ hi₁ ⊢
  generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i at hd hi hi₀ hi₁ ⊢
  refine ⟨hd m, ?_⟩
  suffices H : ∀ m, Isotopic (plug i (cutEdge t 0 i T) S) (plug i (cutEdge t m i T) S) from
    (H m).symm.trans _ _ _ (H m')
  intro m
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    refine ih.trans _ _ _ ?_
    rcases Nat.lt_or_ge m t.2.1.length with hm | hm
    · have hx : t.2.1[m] ∈ T.marks := mem_marks.2 (Or.inl ⟨t, ht, List.getElem_mem hm⟩)
      obtain ⟨up, c, hc⟩ := exists_legMark fun e => hT.2.2.1 (e ▸ hx)
      obtain ⟨⟨hn₀, hn₁⟩, -⟩ := (cutsAt_cutEdge hT ht m i).juxt_facts hT.1 hS.1 hi₀ hi₁
      have hcl : c < T.chords.length := hT.1.chord_lt hx (hc ▸ chord_legMark up c)
      have hv := fun m => (cutsAt_cutEdge hT ht m i).valid hT.1 hi (marks_cutEdge_perm ht m i)
      refine isotopic_plug_of_nextTo (up := up) (c := c) hS h.1 hi hi₀ hi₁
        (hv m) (hv (m + 1))
        (fun hw => hT.2.2.1 ((marks_cutEdge_perm ht m i).subset hw)) hn₀ hn₁ List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self) hcl ?_
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Or.inl ⟨rfl, ?_⟩⟩
        ⟨_, List.mem_cons_self, Or.inr ⟨rfl, ?_⟩⟩ (hd m) (hd (m + 1))
      · have h1 : t.2.1.drop m = t.2.1[m] :: t.2.1.drop (m + 1) := List.drop_eq_getElem_cons hm
        have h2 := List.take_succ_eq_append_getElem hm
        unfold dropLegMark bindMarks cutEdge
        simp only [setStrands, strands_mk, List.map_cons, h1, h2, hc]
        simp
      · show (t.2.1.drop m).head? = _
        rw [List.head?_drop, List.getElem?_eq_getElem hm, hc]
      · show (t.2.1.take (m + 1)).getLast? = _
        rw [List.take_succ_eq_append_getElem hm, hc]
        simp
    · rw [cutEdge, cutEdge, List.take_of_length_le hm, List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le hm, List.drop_eq_nil_of_le (by omega)]
      exact .refl _

/-- **A tangle put into a closed component may be slid along it.** -/
theorem isotopic_plug_cutLoop (hT : IsDiagram T) (hS : IsDiagram S) (h : Insertable S) {k : ℕ}
    (hk : k < T.loops.length) (m m' : ℕ) :
    let i := if S.isOut (End.tangle 0) then 1 else 0
    IsDiagram (plug i (cutLoop k m i T) S) ∧
      Isotopic (plug i (cutLoop k m i T) S) (plug i (cutLoop k m' i T) S) := by
  have hd := fun m => hT.plug_cutLoop hS h hk m
  obtain ⟨hi, hi₀, hi₁⟩ := h.exists_ends hS.1.1
  dsimp only at hi hi₀ hi₁ ⊢
  generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i at hd hi hi₀ hi₁ ⊢
  refine ⟨hd m, ?_⟩
  suffices H : ∀ m, Isotopic (plug i (cutLoop k 0 i T) S) (plug i (cutLoop k m i T) S) from
    (H m).symm.trans _ _ _ (H m')
  intro m
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    refine ih.trans _ _ _ ?_
    have h2 : T.loops[k].rotate (m + 1) = (T.loops[k].rotate m).rotate 1 :=
      (List.rotate_rotate _ m 1).symm
    cases h1 : T.loops[k].rotate m with
    | nil =>
      rw [cutLoop, cutLoop, List.getD_eq_getElem _ _ hk, h2, h1]
      exact .refl _
    | cons x w =>
      rw [h1, List.rotate_cons_succ, List.rotate_zero] at h2
      have hx : x ∈ T.marks := mem_marks.2 (Or.inr ⟨_, List.getElem_mem hk, List.mem_rotate.1
        (h1 ▸ List.mem_cons_self)⟩)
      obtain ⟨up, c, rfl⟩ := exists_legMark fun e => hT.2.2.1 (e ▸ hx)
      have hcl : c < T.chords.length := hT.1.chord_lt hx (chord_legMark up c)
      obtain ⟨⟨hn₀, hn₁⟩, -⟩ := (cutsAt_cutLoop hT hk m i).juxt_facts hT.1 hS.1 hi₀ hi₁
      have hv := fun m => (cutsAt_cutLoop hT hk m i).valid hT.1 hi (marks_cutLoop_perm hk m i)
      refine isotopic_plug_of_nextTo (up := up) (c := c) hS h.1 hi hi₀ hi₁ (hv m) (hv (m + 1))
        (fun hw => hT.2.2.1 ((marks_cutLoop_perm hk m i).subset hw)) hn₀ hn₁ List.mem_cons_self
        List.mem_cons_self hcl ?_ ⟨_, List.mem_cons_self, Or.inl ⟨rfl, ?_⟩⟩
        ⟨_, List.mem_cons_self, Or.inr ⟨rfl, ?_⟩⟩ (hd m) (hd (m + 1))
      · unfold dropLegMark bindMarks cutLoop
        simp only [setStrands, setLoops, strands_mk, List.map_cons,
          List.getD_eq_getElem _ _ hk, h1, h2]
        simp
      · rw [List.getD_eq_getElem _ _ hk, h1]
        rfl
      · rw [List.getD_eq_getElem _ _ hk, h2]
        simp

end WFoamB.SKTG

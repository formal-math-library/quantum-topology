import Canon.Lemmas.WFoam.SKTG.Isotopy.Within

/-!
# Reidemeister moves of one of two diagrams side by side

A Reidemeister move of one of two plane diagrams, which may have been cut open away from the place
of the move, is an isotopy of the diagram made of both when edges are joined at tangle ends.

## Main definitions

* `WFoamB.SKTG.Closes`: maps of diagrams that join edges at tangle ends.

## Main results

* `WFoamB.SKTG.isotopic_juxt_left`, `WFoamB.SKTG.isotopic_juxt_right`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {s : ℕ → Bool} {N : ℕ} {f f₁ f₂ : ℕ → ℕ} {d d' J J' S S' T T' : Diagram Bool}
  {K : Diagram Bool → Diagram Bool}

/-- The map `K` of diagrams joins edges at tangle ends: it sees neither the marks nor the
vertices. -/
structure Closes (K : Diagram Bool → Diagram Bool) : Prop where
  dress : ∀ {d : Diagram Bool} {F : Mark → List Mark} {v : ℕ} {g : Leg → List Mark}
    (cs : List Bool), (v < d.vertices.length ∨ g = fun _ => []) →
      K (d.dress F (atVertex v g) cs) = (K d).dress F (atVertex v g) cs
  within : ∀ d, Within (End.cap 0) 0 d (K d)
  names : ∀ d, names (K d) = names d

/-- Nothing is joined. -/
theorem closes_id : Closes id where
  dress _ _ := rfl
  within _ := ⟨id, fun _ h => h, fun _ _ => Iff.rfl, le_rfl⟩
  names _ := rfl

/-- Edges are joined at two tangle ends. -/
theorem closes_fuse_fuse (i j n : ℕ) :
    Closes fun X => (fuse (End.tangle i) (fuse (End.tangle j) X)).setEnds n where
  dress cs _ := by
    rw [fuse_dress cs rfl, fuse_dress cs rfl]
    rfl
  within d := by
    have h := (within_fuse j d).trans (within_fuse i _)
    exact ⟨h.before, h.nextTo, h.starts, h.vertices⟩
  names d := by
    have h := (marks_fuse_perm (End.tangle i) (fuse (End.tangle j) d)).trans
      (marks_fuse_perm (End.tangle j) d)
    ext c
    exact or_congr h.mem_iff h.mem_iff

/-- `f` numbers the crossings of the diagram `d`, with names and the signs `s`, and with these
numbers `d` is the diagram `e`, which may have been cut open. -/
structure Counts (f : ℕ → ℕ) (s : ℕ → Bool) (d e : Diagram Bool) : Prop where
  relabel_eq : d.relabel f e.chords = e
  injOn : Set.InjOn f (names d)
  sgn_eq : ∀ c ∈ names d, sgn e (f c) = s c
  lt : ∀ c ∈ names d, f c < e.chords.length

/-- Numbered crossings of a valid diagram. -/
theorem Numbers.counts (h : Numbers f s d d') : Counts f s d d' :=
  ⟨h.relabel_eq, h.injOn, h.sgn_eq, fun _ => h.lt⟩

/-- A relabelled diagram is a dressed diagram. -/
theorem relabel_eq_dress (f : ℕ → ℕ) (l : List Bool) (d : Diagram Bool) :
    d.relabel f l = d.dress (fun z => [z.map f]) (atVertex 0 fun _ => []) l := by
  have h := dress_nil (F := fun z : Mark => [z.map f]) (φ := List.map (Mark.map f))
    (fun w => List.map_eq_flatMap.symm) l l d
  rw [atVertex_nil]
  exact (congrArg (fun d => d.setChords l) h).symm

/-- Two diagrams with numbered crossings side by side. -/
theorem exists_numbers_juxt (hK : Closes K) (h₁ : Counts f₁ s J J') (h₂ : Counts f₂ s S S')
    (hJS : ∀ c ∈ names J, c ∉ names S) (hv : (K (juxt J' S')).Valid) :
    ∃ f, Numbers f s (K (sideBySide J S)) (K (juxt J' S')) := by
  classical
  set f : ℕ → ℕ := fun c => if c ∈ names J then f₁ c else f₂ c + J'.chords.length with hf
  have hfJ : ∀ c ∈ names J, f c = f₁ c := fun c hc => if_pos hc
  have hfS : ∀ c ∈ names S, f c = f₂ c + J'.chords.length := fun c hc =>
    if_neg fun h => hJS c h hc
  have hmap : ∀ {d : Diagram Bool} {g : ℕ → ℕ}, (∀ c ∈ names d, f c = g c) → ∀ z ∈ d.marks,
      z.map g = z.map f := fun h z hz => by
    rcases mark_cases hz with ⟨c, hc, rfl | rfl⟩ | rfl
    · exact congrArg Mark.over (h c hc).symm
    · exact congrArg Mark.under (h c hc).symm
    · rfl
  have e : juxt J' S' = (sideBySide J S).relabel f (J'.chords ++ S'.chords) := by
    have eJ := (relabel_eq_dress f₁ J'.chords J).symm.trans h₁.relabel_eq
    have eS := congrArg (fun d => d.mapMarks (Mark.map (· + J'.chords.length)))
      ((relabel_eq_dress f₂ S'.chords S).symm.trans h₂.relabel_eq)
    simp only [mapMarks_dress] at eS
    have key := sideBySide_dress (J := J) (S := S) (F := fun z => [z.map f])
      (F₂ := fun z => [z.map f₂].map (Mark.map (· + J'.chords.length)))
      (g₂ := fun e => (atVertex 0 (fun _ => []) e).map (Mark.map (· + J'.chords.length)))
      (g := atVertex 0 fun _ => []) (fun z hz => congrArg (fun z => [z]) (hmap hfJ z hz))
      (fun z hz => ?_) (fun _ _ => rfl) (fun e _ => ?_) J'.chords S'.chords
    · rw [eJ, eS] at key
      rw [juxt_eq_sideBySide, key, relabel_eq_dress]
      rfl
    · rw [List.map_singleton, ← hmap hfS z hz]
      exact congrArg (fun z => [z]) (Mark.map_map_eq _ _ z)
    · simp only [atVertex_nil, List.map_nil]
  have e' : K (juxt J' S') = (K (sideBySide J S)).relabel f (J'.chords ++ S'.chords) := by
    rw [e, relabel_eq_dress, relabel_eq_dress, hK.dress _ (Or.inr rfl)]
  have hch : (K (juxt J' S')).chords = J'.chords ++ S'.chords := by
    rw [e', Diagram.relabel, chords_reword]
  have hn : names (K (sideBySide J S)) = names J ∪ names S := by rw [hK.names, names_sideBySide]
  refine ⟨f, hv, by rw [hch, e'], fun a ha b hb hab => ?_, fun c hc => ?_⟩
  · rw [hn] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [hfJ a ha, hfJ b hb] at hab
      exact h₁.injOn ha hb hab
    · rw [hfJ a ha, hfS b hb] at hab
      have := h₁.lt a ha
      omega
    · rw [hfS a ha, hfJ b hb] at hab
      have := h₁.lt b hb
      omega
    · rw [hfS a ha, hfS b hb] at hab
      exact h₂.injOn ha hb (by omega)
  · rw [hn] at hc
    unfold sgn
    rw [hch, List.getD_eq_getElem?_getD]
    rcases hc with hc | hc
    · rw [hfJ c hc, List.getElem?_append_left (h₁.lt c hc), ← List.getD_eq_getElem?_getD]
      exact h₁.sgn_eq c hc
    · rw [hfS c hc, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
        ← List.getD_eq_getElem?_getD]
      exact h₂.sgn_eq c hc

/-- The diagram `J`, which may have been cut open, with its crossings named from `n` on. -/
theorem counts_shift (hJ : ∀ c ∈ names J, c < J.chords.length) (n : ℕ)
    (hs : ∀ c < J.chords.length, s (c + n) = sgn J c) :
    Counts (· - n) s (J.mapMarks (Mark.map (· + n))) J ∧
      ∀ c ∈ names (J.mapMarks (Mark.map (· + n))), n ≤ c ∧ c < J.chords.length + n := by
  have hn : ∀ c ∈ names (J.mapMarks (Mark.map (· + n))), ∃ k ∈ names J, c = k + n := by
    have h : ∀ z ∈ (J.mapMarks (Mark.map (· + n))).marks, ∀ c, z.chord = some c →
        ∃ k ∈ names J, c = k + n := fun z hz c hc => by
      rw [marks_mapMarks] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      rcases mark_cases hy with ⟨k, hk, rfl | rfl⟩ | rfl <;> cases hc <;> exact ⟨k, hk, rfl⟩
    exact fun c hc => hc.elim (fun h' => h _ h' c rfl) fun h' => h _ h' c rfl
  refine ⟨⟨?_, fun a ha b hb hab => ?_, fun c hc => ?_, fun c hc => ?_⟩, fun c hc => ?_⟩
  · rw [mapMarks_eq_reword, Diagram.relabel, reword_reword]
    refine Eq.trans (reword_congr (ψ := id) (fun w _ => ?_) _) (by simp [reword])
    rw [List.map_map]
    refine List.map_id'' (fun z => ?_) w
    rcases z with (k | k) | ⟨⟩
    · exact congrArg Mark.over (Nat.add_sub_cancel k n)
    · exact congrArg Mark.under (Nat.add_sub_cancel k n)
    · rfl
  · obtain ⟨a, -, rfl⟩ := hn a ha
    obtain ⟨b, -, rfl⟩ := hn b hb
    simpa using hab
  · obtain ⟨k, hk, rfl⟩ := hn c hc
    rw [hs k (hJ k hk)]
    simp
  · obtain ⟨k, hk, rfl⟩ := hn c hc
    simpa using hJ k hk
  · obtain ⟨k, hk, rfl⟩ := hn c hc
    have := hJ k hk
    omega

/-- A diagram dressed with nothing. -/
theorem dress_self (d : Diagram Bool) : d.dress (fun z => [z]) (fun _ => []) d.chords = d := by
  simp [dress]

/-- What is put at the legs of the vertices. -/
theorem atVertex_leg (v w : ℕ) (g : Leg → List Mark) (l : Leg) :
    atVertex v g (End.leg w l) = if w = v then g l else [] :=
  rfl

/-- The marks of a diagram do not belong to crossings with other names. -/
theorem chord_notMem {z : Mark} (hz : z ∈ J.marks) (h : ∀ c ∈ names J, c ∉ names S) :
    ∀ c ∈ names S, z.chord ≠ some c := fun c hc hzc => by
  refine h c ?_ hc
  rcases mark_cases hz with ⟨k, hk, rfl | rfl⟩ | rfl <;> cases hzc <;> exact hk

/-- Marks put into the second of two diagrams side by side. -/
theorem dress_right (hK : Closes K) {F : Mark → List Mark} {v : ℕ} {g : Leg → List Mark}
    (hF : ∀ z ∈ J.marks, F z = [z]) (hJ : ∀ v l, End.leg v l ∈ J.strandEnds → v < J.vertices.length)
    (hv : v < S.vertices.length ∨ g = fun _ => []) :
    K (sideBySide J (S.dress F (atVertex v g) [])) =
      (K (sideBySide J S)).dress F (atVertex (v + J.vertices.length) g) [] := by
  rw [← hK.dress]
  · refine congrArg K (Eq.trans ?_ (sideBySide_dress (F₁ := fun z => [z]) (F₂ := F)
      (g₁ := fun _ => []) (g₂ := atVertex v g) (fun z hz => (hF z hz).symm) (fun _ _ => rfl)
      (fun e he => ?_) (fun e _ => ?_) J.chords []))
    · rw [dress_self]
    · rcases e with i | ⟨w, l⟩ | c
      · rfl
      · have := hJ w l he
        exact (if_neg (by omega)).symm
      · rfl
    · rcases e with i | ⟨w, l⟩ | c
      · rfl
      · exact if_congr Nat.add_right_cancel_iff.symm rfl rfl
      · rfl
  · refine hv.imp_left fun h => ?_
    simp only [sideBySide, vertices_mk, List.length_append]
    omega

/-- Marks put into the first of two diagrams side by side. -/
theorem dress_left (hK : Closes K) {F : Mark → List Mark} {v : ℕ} {g : Leg → List Mark}
    (hF : ∀ z ∈ S.marks, F z = [z]) (hv : v < J.vertices.length ∨ g = fun _ => []) :
    K (sideBySide (J.dress F (atVertex v g) []) S) =
      (K (sideBySide J S)).dress F (atVertex v g) [] := by
  rw [← hK.dress]
  · refine congrArg K (Eq.trans ?_ (sideBySide_dress (F₁ := F) (F₂ := fun z => [z])
      (g₁ := atVertex v g) (g₂ := fun _ => []) (fun _ _ => rfl) (fun z hz => (hF z hz).symm)
      (fun _ _ => rfl) (fun e _ => ?_) [] S.chords))
    · rw [dress_self]
    · rcases e with i | ⟨w, l⟩ | c
      · rfl
      · rcases hv with hv | rfl
        · exact (if_neg (by dsimp only; omega)).symm
        · exact (ite_self _).symm
      · rfl
  · refine hv.imp_left fun h => ?_
    simp only [sideBySide, vertices_mk, List.length_append]
    omega

/-- **A move of the second of two diagrams side by side** is an isotopy, also after edges have been
joined. -/
theorem isotopic_juxt_right (hK : Closes K) (hJ : ∀ c ∈ names J, c < J.chords.length)
    (hJv : ∀ v l, End.leg v l ∈ J.strandEnds → v < J.vertices.length) (hS : S.Valid)
    (h : Extends (J.chords.length + S.chords.length) S S') (hD : IsDiagram (K (juxt J S)))
    (hD' : IsDiagram (K (juxt J S'))) : Isotopic (K (juxt J S)) (K (juxt J S')) := by
  set n := S.chords.length with hn
  obtain ⟨s, F, v, l, g, f, hs, hloc, hf⟩ :=
    h (fun k => if k < n then sgn S k else sgn J (k - n)) fun c hc => if_pos hc
  obtain ⟨hJ₁, hN₁⟩ := counts_shift hJ n (s := s) fun c hc => by
    rw [hs _ (by omega), if_neg (by omega), Nat.add_sub_cancel]
  have hS₁ : Numbers id s S S := (numbers_self hS).congr rfl fun c hc => by
    have := lt_of_mem_names hS hc
    rw [hs c (by omega), if_pos this]
  set J₁ := J.mapMarks (Mark.map (· + n)) with hJ₁'
  have hJe : J₁.strandEnds = J.strandEnds := by
    rw [hJ₁', mapMarks_eq_reword]
    exact strandEnds_reword _ _ J
  have hdis : ∀ c ∈ names J₁, c ∉ names S := fun c hc hc' => by
    have := lt_of_mem_names hS hc'
    have := (hN₁ c hc).1
    omega
  have hdis' : ∀ c ∈ names J₁, c ∉ names (S.dress F (atVertex v g) []) := fun c hc hc' => by
    rcases hloc.mem_names c hc' with h' | h'
    · exact hdis c hc h'
    · have := (hN₁ c hc).2
      omega
  have hst : ∀ v l, End.leg v l ∈ J₁.starts → v < J₁.vertices.length := fun v l h => by
    refine hJv v l (hJe ▸ ?_)
    obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    exact List.mem_flatMap.2 ⟨t, ht, by simp [e]⟩
  have w := (within_right hst S).trans (hK.within _)
  have hl := hloc.leads (fun h => by cases h) w fun c hc => by
    rw [hK.names, names_sideBySide] at hc
    rcases hc with hc | hc
    · have := (hN₁ c hc).2
      omega
    · have := lt_of_mem_names hS hc
      omega
  obtain ⟨f₁, hf₁⟩ := exists_numbers_juxt hK hJ₁ hS₁.counts hdis hD.1
  obtain ⟨f₂, hf₂⟩ := exists_numbers_juxt hK hJ₁ hf.counts hdis' hD'.1
  rw [dress_right hK (fun z hz => hloc.apply_eq z (chord_notMem hz hdis)) (hJe ▸ hJv)
    hloc.vertex] at hf₂
  exact (hl.isotopic hf₁ hD hf₂).2

/-! ### The cuts -/

/-- An edge cut open at its start or at its stop. -/
theorem within_cutEdge {t : Strand} (ht : t ∈ T.strands) {m : ℕ} {e : End}
    (h : m = 0 ∧ e = t.1 ∨ m = t.2.1.length ∧ e = t.2.2) (i : ℕ) :
    Within e 0 T (cutEdge t m i T) where
  before := by
    rintro x y ⟨w, hw, hxy⟩
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      by_cases hut : u = t
      · subst hut
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨u.2.1.drop 0, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
            by rwa [List.drop_zero]⟩
        · exact ⟨u.2.1.take u.2.1.length, List.mem_append_left _ List.mem_cons_self,
            by rwa [List.take_length]⟩
      · exact ⟨u.2.1, List.mem_append_left _ (List.mem_map.2 ⟨u, List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hut).2 hu)), rfl⟩), hxy⟩
    · exact ⟨w, List.mem_append_right _ hw, hxy⟩
  nextTo := by
    rintro x v l hne ⟨u, hu, hx⟩
    by_cases hut : u = t
    · subst hut
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Or.inr ?_⟩
        exact hx.resolve_left fun h => hne h.1.symm
      · refine ⟨_, List.mem_cons_self, Or.inl ?_⟩
        rw [List.take_length]
        exact hx.resolve_right fun h => hne h.1.symm
    · exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hut).2 hu)),
        hx⟩
  starts {v} _ l := by
    have h1 := (List.perm_cons_erase ht).map fun t : Strand => t.1
    have hne : End.leg v l ≠ End.tangle (T.ends + (1 - i)) := fun h => by cases h
    unfold starts cutEdge
    rw [h1.mem_iff]
    simp only [setStrands, strands_mk, List.map_cons, List.mem_cons, Nat.add_zero, hne, false_or]
  vertices := le_rfl

/-- A closed component cut open at the start of its word. -/
theorem within_cutLoop {k : ℕ} (hk : k < T.loops.length) (i : ℕ) :
    Within (End.cap 0) 0 T (cutLoop k 0 i T) where
  before := by
    rintro x y ⟨w, hw, hxy⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact ⟨w, List.mem_append_left _ (List.mem_cons_of_mem _ hw), hxy⟩
    · rcases List.mem_cons.1 ((List.getElem_cons_eraseIdx_perm hk).mem_iff.2 hw) with rfl | hw
      · refine ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
        rwa [List.getD_eq_getElem _ _ hk, List.rotate_zero]
      · exact ⟨w, List.mem_append_right _ hw, hxy⟩
  nextTo := fun _ ⟨u, hu, hx⟩ => ⟨u, List.mem_cons_of_mem _ hu, hx⟩
  starts {v} _ l := by
    have hne : End.leg v l ≠ End.tangle (T.ends + (1 - i)) := fun h => by cases h
    unfold starts cutLoop
    simp only [setStrands, setLoops, strands_mk, List.map_cons, List.mem_cons, Nat.add_zero, hne,
      false_or]
  vertices := le_rfl

/-- Cutting an edge open keeps the names of the crossings. -/
theorem names_cutEdge {t : Strand} (ht : t ∈ T.strands) (m i : ℕ) :
    names (cutEdge t m i T) = names T := by
  have h := marks_cutEdge_perm ht m i
  ext c
  exact or_congr h.mem_iff h.mem_iff

/-- Cutting a closed component open keeps the names of the crossings. -/
theorem names_cutLoop {k : ℕ} (hk : k < T.loops.length) (m i : ℕ) :
    names (cutLoop k m i T) = names T := by
  have h := marks_cutLoop_perm hk m i
  ext c
  exact or_congr h.mem_iff h.mem_iff

/-- The edge `t` in a dressed diagram. -/
def dressStrand (F : Mark → List Mark) (g : End → List Mark) (t : Strand) : Strand :=
  (t.1, g t.1 ++ t.2.1.flatMap F ++ (g t.2.2).reverse, t.2.2)

/-- The edge at an end of a dressed diagram. -/
theorem strandAt_dress {F : Mark → List Mark} {g : End → List Mark} {cs : List Bool} {ε : End} :
    (T.dress F g cs).strandAt ε = (T.strandAt ε).map (dressStrand F g) := by
  unfold strandAt
  rw [strands_dress, List.find?_map]
  rfl

/-- Cutting an edge open commutes with dressing the diagram. -/
theorem exists_cutEdge_dress {F : Mark → List Mark} {g : End → List Mark}
    (hg : ∀ i, g (End.tangle i) = []) (cs : List Bool) {ε : End} {t : Strand}
    (ht : T.strandAt ε = some t) (m i : ℕ) :
    ∃ m', cutEdge (dressStrand F g t) m' i (T.dress F g cs) = (cutEdge t m i T).dress F g cs := by
  have he : (T.strands.erase t).map (dressStrand F g) =
      (T.strands.map (dressStrand F g)).erase (dressStrand F g t) :=
    map_erase_of_find? (dressStrand F g) (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) T.strands
      t ht
  have hw : (dressStrand F g t).2.1 = (g t.1 ++ (t.2.1.take m).flatMap F) ++
      ((t.2.1.drop m).flatMap F ++ (g t.2.2).reverse) := by
    conv_lhs => rw [dressStrand, ← List.take_append_drop m t.2.1, List.flatMap_append]
    simp
  refine ⟨(g t.1 ++ (t.2.1.take m).flatMap F).length, ?_⟩
  unfold cutEdge
  rw [hw, List.take_left, List.drop_left]
  unfold dress
  simp only [setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
    List.map_cons, hg, List.reverse_nil, List.append_nil, List.nil_append]
  exact congrArg (fun L => mk _ _ _ (_ :: _ :: L) _ _) he.symm

/-- Cutting a closed component open commutes with dressing the diagram. -/
theorem cutLoop_dress {F : Mark → List Mark} {g : End → List Mark}
    (hg : ∀ i, g (End.tangle i) = []) (cs : List Bool) (k i : ℕ) :
    cutLoop k 0 i (T.dress F g cs) = (cutLoop k 0 i T).dress F g cs := by
  have e : (T.loops.map fun w => w.flatMap F).getD k [] = (T.loops.getD k []).flatMap F := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T.loops[k]? <;> rfl
  unfold cutLoop dress
  simp only [setStrands, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
    List.map_cons, List.rotate_zero, hg, List.reverse_nil, List.append_nil, List.nil_append, e,
    List.eraseIdx_map]

/-- A diagram whose crossings keep their numbers. -/
theorem relabel_id (d : Diagram Bool) : d.relabel id d.chords = d := by
  refine Eq.trans (reword_congr (ψ := id) (fun w _ => ?_) _) (by simp [reword])
  exact List.map_id'' (fun z => by rcases z with (c | c) | ⟨⟩ <;> rfl) w

/-- **A move of the first of two diagrams side by side**, which may have been cut open away from the
place of the move, is an isotopy, also after edges have been joined. -/
theorem isotopic_juxt_left (hK : Closes K) (hT : T.Valid) (hS : S.Valid) {F : Mark → List Mark}
    {v : ℕ} {l : Leg} {g : Leg → List Mark} {e : End}
    (hloc : Local s (T.chords.length + S.chords.length) T F v l g)
    (hs : ∀ c < T.chords.length + S.chords.length,
      s c = if c < T.chords.length then sgn T c else sgn S (c - T.chords.length))
    (he : End.leg v l ≠ e) (w : Within e 0 T J) (hn : names J = names T) (hch : J.chords = T.chords)
    (hn' : names (J.dress F (atVertex v g) []) = names (T.dress F (atVertex v g) []))
    (hv : J.vertices = T.vertices) (hJ' : Counts f s (J.dress F (atVertex v g) []) J')
    (hD : IsDiagram (K (juxt J S))) (hD' : IsDiagram (K (juxt J' S))) :
    Isotopic (K (juxt J S)) (K (juxt J' S)) := by
  have hlt : ∀ c ∈ names J, c < T.chords.length := fun c hc => lt_of_mem_names hT (hn ▸ hc)
  obtain ⟨hS₁, hN₁⟩ := counts_shift (J := S) (fun c => lt_of_mem_names hS) T.chords.length (s := s)
    fun c hc => by rw [hs _ (by omega), if_neg (by omega), Nat.add_sub_cancel]
  have hJ : Counts id s J J := ⟨relabel_id J, fun _ _ _ _ h => h, fun c hc => by
    have := hlt c hc
    rw [hs c (by omega), if_pos this]
    unfold sgn
    rw [hch]
    rfl, fun c hc => hch ▸ hlt c hc⟩
  set S₁ := S.mapMarks (Mark.map (· + T.chords.length))
  have hdis : ∀ c ∈ names J, c ∉ names S₁ := fun c hc hc' => by
    have := hlt c hc
    have := (hN₁ c hc').1
    omega
  have hdis' : ∀ c ∈ names (J.dress F (atVertex v g) []), c ∉ names S₁ := fun c hc hc' => by
    rw [hn'] at hc
    rcases hloc.mem_names c hc with h' | h'
    · exact hdis c (hn ▸ h') hc'
    · have := (hN₁ c hc').2
      omega
  have hl := hloc.leads he (w.trans ((within_left J S₁).trans (hK.within _))) fun c hc => by
    rw [hK.names, names_sideBySide] at hc
    rcases hc with hc | hc
    · have := hlt c hc
      omega
    · have := (hN₁ c hc).2
      omega
  obtain ⟨f₁, hf₁⟩ := exists_numbers_juxt hK hJ hS₁ hdis hD.1
  obtain ⟨f₂, hf₂⟩ := exists_numbers_juxt hK hJ' hS₁ hdis' hD'.1
  rw [dress_left hK (fun z hz => hloc.apply_eq z (hn ▸ chord_notMem hz fun c hc hc' =>
    hdis c hc' hc)) (hv ▸ hloc.vertex)] at hf₂
  exact (hl.isotopic hf₁ hD hf₂).2

end WFoamB.SKTG

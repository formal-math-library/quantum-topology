import Canon.Lemmas.WFoam.SKTG.Isotopy.Scripts

/-!
# The first three Reidemeister moves and the unzip

Diagrams that differ by one of the first three Reidemeister moves have isotopic unzips.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel Function

variable {f f' g : ℕ → ℕ} {s σ : ℕ → Bool} {d e e' : Diagram Bool} {v v' N : ℕ}

/-- The crossings of a diagram may be given any names. -/
theorem numbers_map (hg : Injective g) (he : e.Valid) (hs : ∀ c ∈ names e, s (g c) = sgn e c) :
    Numbers (invFun g) s (e.mapMarks (Mark.map g)) e := by
  have hn : ∀ k ∈ names (e.mapMarks (Mark.map g)), ∃ c ∈ names e, g c = k := by
    have key : ∀ z ∈ (e.mapMarks (Mark.map g)).marks, ∀ k, z.chord = some k →
        ∃ c ∈ names e, g c = k := by
      intro z hz k hk
      rw [marks_mapMarks] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      rcases mark_cases hy with ⟨c, hc, rfl | rfl⟩ | rfl <;> cases hk <;> exact ⟨c, hc, rfl⟩
    exact fun k hk => hk.elim (fun h => key _ h k rfl) fun h => key _ h k rfl
  refine ⟨he, ?_, fun a ha b hb hab => ?_, fun k hk => ?_⟩
  · refine Eq.trans ?_ (relabel_eq_self he fun _ _ => rfl)
    rw [mapMarks_eq_reword, Diagram.relabel, Diagram.relabel, reword_reword]
    refine reword_congr (fun w _ => ?_) _
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rw [Function.comp_apply, Mark.map_map_eq]
    exact congrArg (fun h => x.map h) (funext (leftInverse_invFun hg))
  · obtain ⟨a, -, rfl⟩ := hn a ha
    obtain ⟨b, -, rfl⟩ := hn b hb
    rw [leftInverse_invFun hg, leftInverse_invFun hg] at hab
    rw [hab]
  · obtain ⟨c, hc, rfl⟩ := hn k hk
    rw [leftInverse_invFun hg, hs c hc]

/-- A part of a word lies on the edge that is unzipped or elsewhere. -/
theorem Segment.edge_or_rest {u : List Mark} (h : Segment u d) (v : ℕ) :
    u <:+: edgeWord v d ∨ Segment u (edgeRest v d) := by
  obtain ⟨w, hw, hu⟩ := h
  unfold edgeWord edgeRest
  cases hs : d.strandFrom (End.leg v 0) with
  | none => exact Or.inr ⟨w, hw, hu⟩
  | some t =>
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
      by_cases hzt : z = t
      · exact Or.inl (hzt ▸ hu)
      · exact Or.inr ⟨_, List.mem_append_left _
          (List.mem_map_of_mem ((List.mem_erase_of_ne hzt).2 hz)), hu⟩
    · exact Or.inr ⟨w, List.mem_append_right _ hw, hu⟩

/-- The marks of a diagram are those of the edge and those of the rest. -/
theorem marks_perm_edge_rest (v : ℕ) (d : Diagram Bool) :
    d.marks.Perm (edgeWord v d ++ (edgeRest v d).marks) := by
  unfold edgeWord edgeRest
  cases hs : d.strandFrom (End.leg v 0) with
  | none => exact List.Perm.refl _
  | some t => exact marksOf_perm (List.perm_cons_erase (List.mem_of_find?_eq_some hs)) d.loops

theorem exists_marked {U : List (List Mark)} (hU : ∀ u ∈ U, Segment u d) (v : ℕ) :
    ∃ L : List (Bool × List Mark), L.map Prod.snd = U ∧
      ∀ p ∈ L, if p.1 then p.2 <:+: edgeWord v d else Segment p.2 (edgeRest v d) := by
  induction U with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons u U ih =>
    obtain ⟨L, h1, h2⟩ := ih fun w hw => hU w (List.mem_cons_of_mem _ hw)
    rcases (hU u List.mem_cons_self).edge_or_rest v with h | h
    · exact ⟨(true, u) :: L, by simp [h1], by simpa [h] using h2⟩
    · exact ⟨(false, u) :: L, by simp [h1], by simpa [h] using h2⟩

theorem marked_perm (L : List (Bool × List Mark)) :
    ((marked true L).flatten ++ (marked false L).flatten).Perm (L.map Prod.snd).flatten := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons p L ih =>
    obtain ⟨i, u⟩ := p
    cases i
    · refine List.Perm.trans ?_ (ih.append_left u)
      exact List.perm_append_comm_assoc _ _ _
    · exact (List.Perm.of_eq (List.append_assoc ..)).trans (ih.append_left u)

theorem marked_map (i : Bool) (θ : Mark → List Mark) (L : List (Bool × List Mark)) :
    marked i (L.map fun p => (p.1, p.2.flatMap θ)) = (marked i L).map (List.flatMap θ) := by
  unfold marked
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

/-- **A move in a small part of a diagram and the unzip**, for plane diagrams: `U` are the words in
this part, and their copies are given by saying which of them lie on the edge. -/
theorem isotopic_unzipFrom_of_run {θ : Mark → List Mark} {U : List (List Mark)}
    (he : IsDiagram e) (he' : IsDiagram e') (hu : UnzipAt v v' e) (hu' : UnzipAt v v' e')
    (hP : IsDiagram (unzipFrom v e)) (hf : Numbers f s d e) (hf' : Numbers f' s (d.bindMarks θ) e')
    (hU : ∀ u ∈ U, Segment u d) (hn : U.flatten.Nodup)
    (hl : ∀ x ∈ U.flatten, ∃ c < N, x.chord = some c)
    (hl' : ∀ x ∈ d.marks, ∀ c < N, x.chord = some c → x ∈ U.flatten)
    (hθ : ∀ x : Mark, (∀ c < N, x.chord ≠ some c) → θ x = [x])
    (hθ' : ∀ x ∈ U.flatten, ∀ y ∈ θ x, ∃ c < N, y.chord = some c) (hσ : ∀ c < N, s c = σ c)
    (hrun : ∀ L : List (Bool × List Mark), L.map Prod.snd = U →
      (∀ p ∈ L, p.1 = true → p.2 <:+: edgeWord v d) →
        ∃ M, run (4 * N) (fun k => σ (k / 4)) M (doubleMarked σ (d.vertices.getD v true) L) =
          some (doubleMarked σ (d.vertices.getD v true) (L.map fun p => (p.1, p.2.flatMap θ)))) :
    IsDiagram (unzipFrom v e') ∧ Isotopic (unzipFrom v e) (unzipFrom v e') := by
  obtain ⟨f₁, h₁⟩ := numbers_unzipNamed hf he hu
  obtain ⟨f₂, h₂⟩ := numbers_unzipNamed hf' he' hu'
  refine Leads.isotopic ?_ h₁ hP h₂
  obtain ⟨L, rfl, hL⟩ := exists_marked hU v
  obtain ⟨M, hrun⟩ := hrun L rfl fun p hp h => by simpa [h] using hL p hp
  have hp := marked_perm L
  have hnd := (hp.nodup_iff.2 hn)
  have hm : ∀ i, ∀ u ∈ marked i L, (i, u) ∈ L := fun i u hu => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    rwa [← eq_of_beq h2]
  have hd := (marks_perm_edge_rest v d).nodup_iff.1 (hf.nodup he.2.2.1)
  refine leads_unzipNamed hd (fun u hu => by simpa using hL _ (hm true u hu))
    (fun u hu => by simpa using hL _ (hm false u hu)) (List.nodup_append.1 hnd).1
    (List.nodup_append.1 hnd).2.1 (fun x hx => hl x (hp.subset hx))
    (fun x hx c hc e => hp.symm.subset (hl' x ((marks_perm_edge_rest v d).symm.subset hx) c hc e))
    hθ (fun x hx => hθ' x (hp.subset hx)) hσ (M := M) ?_
  rw [doubleMarked, doubleMarked, marked_map, marked_map] at hrun
  exact hrun

/-- New names of the crossings: `a`, `b` and `c` are named `0`, `1` and `2`. -/
def nameFun (a b c x : ℕ) : ℕ :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else x + 3

theorem nameFun_injective (a b c : ℕ) : Injective (nameFun a b c) := fun x y h => by
  unfold nameFun at h
  split_ifs at h <;> omega

/-- The signs of the crossings of `e` under their new names; those of `0`, `1` and `2` are given. -/
def nameSign (e : Diagram Bool) (σ : ℕ → Bool) (k : ℕ) : Bool :=
  if k < 3 then σ k else sgn e (k - 3)

theorem nameSign_nameFun {a b c : ℕ} (ha : σ 0 = sgn e a) (hb : b ≠ a → σ 1 = sgn e b)
    (hc : c ≠ a → c ≠ b → σ 2 = sgn e c) (x : ℕ) : nameSign e σ (nameFun a b c x) = sgn e x := by
  unfold nameFun nameSign
  by_cases h1 : x = a
  · rw [if_pos h1, if_pos (by omega), ha, h1]
  by_cases h2 : x = b
  · rw [if_neg h1, if_pos h2, if_pos (by omega), hb (h2 ▸ h1), h2]
  by_cases h3 : x = c
  · rw [if_neg h1, if_neg h2, if_pos h3, if_pos (by omega), hc (h3 ▸ h1) (h3 ▸ h2), h3]
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg (by omega), Nat.add_sub_cancel]

theorem swapFun_map_of_injective (hg : Injective g) (x y z : Mark) :
    (swapFun x y z).map g = swapFun (x.map g) (y.map g) (z.map g) := by
  have hi : Injective (Mark.map g) := fun a b h => by
    rcases a with (i | i) | ⟨⟩ <;> rcases b with (j | j) | ⟨⟩
    · exact congrArg Mark.over (hg (over_inj h))
    · exact absurd h (over_ne _ _)
    · exact absurd h (over_ne_wen _)
    · exact absurd h.symm (over_ne _ _)
    · exact congrArg Mark.under (hg (under_inj h))
    · exact absurd h (under_ne_wen _)
    · exact absurd h.symm (over_ne_wen _)
    · exact absurd h.symm (under_ne_wen _)
    · rfl
  unfold swapFun
  simp only [hi.eq_iff]
  split_ifs <;> rfl

/-- The marks of the crossings named `0`, `1` and `2`. -/
theorem mark_of_nameFun {a b c k : ℕ} {x : Mark}
    (hx : x ∈ (e.mapMarks (Mark.map (nameFun a b c))).marks) (hk : k < 3) (hxk : x.chord = some k) :
    (k = 0 ∨ (k = 1 ∧ b ≠ a) ∨ (k = 2 ∧ c ≠ a ∧ c ≠ b)) ∧ (x = Mark.over k ∨ x = Mark.under k) := by
  rw [marks_mapMarks] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have key : ∀ i, nameFun a b c i = k → k = 0 ∨ (k = 1 ∧ b ≠ a) ∨ (k = 2 ∧ c ≠ a ∧ c ≠ b) := by
    rintro i rfl
    unfold nameFun at hk ⊢
    split_ifs at hk ⊢ with h1 h2 h3
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, h2 ▸ h1⟩)
    · exact Or.inr (Or.inr ⟨rfl, h3 ▸ h1, h3 ▸ h2⟩)
    · omega
  rcases mark_cases hy with ⟨i, -, rfl | rfl⟩ | rfl
  · have h := Option.some.inj hxk
    exact ⟨key i h, Or.inl (congrArg Mark.over h)⟩
  · have h := Option.some.inj hxk
    exact ⟨key i h, Or.inr (congrArg Mark.under h)⟩
  · cases hxk

theorem Segment.mapMarks {u : List Mark} (h : Segment u e) (φ : Mark → Mark) :
    Segment (u.map φ) (e.mapMarks φ) := by
  have := h.bindMarks fun x => [φ x]
  rwa [← ChordRel.mapMarks_eq_bindMarks, ← List.map_eq_flatMap] at this

/-- The spun first move and the unzip; a kink on the edge must be the one that the moves of
`WFoamB.SKTG.kinkMoves` turn over. -/
theorem isotopic_unzipFrom_of_kink (he : IsDiagram e) {c : ℕ} {t₁ : Bool}
    (h : JoinedBy t₁ (Mark.over c) (Mark.under c) e)
    (he' : IsDiagram (e.swapMarks (Mark.over c) (Mark.under c))) (hu : UnzipAt v v' e)
    (hP : IsDiagram (unzipFrom v e))
    (ht : Mark.over c ∈ edgeWord v e → t₁ = (sgn e c == e.vertices.getD v true)) :
    IsDiagram (unzipFrom v (e.swapMarks (Mark.over c) (Mark.under c))) ∧
      Isotopic (unzipFrom v e) (unzipFrom v (e.swapMarks (Mark.over c) (Mark.under c))) := by
  set g := nameFun c c c with hg
  have hi : Injective g := nameFun_injective c c c
  have h0 : g c = 0 := if_pos rfl
  set σ := signs (sgn e c) (sgn e c) (!sgn e c) with hσ
  have hs : ∀ x, nameSign e σ (g x) = sgn e x :=
    nameSign_nameFun rfl (fun h => absurd rfl h) fun h => absurd rfl h
  have hf := numbers_map (s := nameSign e σ) hi he.1 fun c _ => hs c
  have hf' := numbers_map (s := nameSign e σ) hi he'.1 fun c _ => hs c
  have hd' : (e.swapMarks (Mark.over c) (Mark.under c)).mapMarks (Mark.map g) =
      (e.mapMarks (Mark.map g)).bindMarks
        fun z => [swapFun (Mark.over 0) (Mark.under 0) z] := by
    rw [swapMarks_eq, ← ChordRel.mapMarks_eq_bindMarks, mapMarks_mapMarks, mapMarks_mapMarks]
    congr 1
    funext z
    refine (swapFun_map_of_injective hi _ _ z).trans ?_
    rw [show (Mark.over c).map g = Mark.over 0 from congrArg Mark.over h0,
      show (Mark.under c).map g = Mark.under 0 from congrArg Mark.under h0]
    rfl
  rw [hd'] at hf'
  have hseg : Segment (duo t₁ (Mark.over 0) (Mark.under 0)) (e.mapMarks (Mark.map g)) := by
    have h1 : Segment (duo t₁ (Mark.over c) (Mark.under c)) e := by cases t₁ <;> exact h
    have h2 := h1.mapMarks (Mark.map g)
    rw [← h0]
    cases t₁ <;> exact h2
  have hU : ∀ k < 3, (k = 0 ∨ (k = 1 ∧ c ≠ c) ∨ (k = 2 ∧ c ≠ c ∧ c ≠ c)) → k = 0 := by
    intro k _ h
    simpa using h
  refine isotopic_unzipFrom_of_run (N := 3) he he' hu (unzipAt_reword hu _ _) hP hf hf'
    (U := [duo t₁ (Mark.over 0) (Mark.under 0)]) (by simpa using hseg) ?_ ?_ (fun x hx k hk e => ?_)
    (fun x hx => ?_) ?_ (σ := σ) (fun k hk => if_pos hk) fun L hL hL' => ?_
  · cases t₁ <;> decide
  · cases t₁ <;> decide
  · obtain ⟨h1, h2⟩ := mark_of_nameFun hx hk e
    obtain rfl := hU k hk h1
    rcases h2 with rfl | rfl <;> cases t₁ <;> decide
  · exact congrArg (fun x => [x]) (swapFun_of_ne (fun e => hx 0 (by omega) (e ▸ rfl))
      fun e => hx 0 (by omega) (e ▸ rfl))
  · cases t₁ <;> decide
  · obtain ⟨⟨i, u⟩, rfl, hu'⟩ := List.map_eq_singleton_iff.1 hL
    obtain rfl : u = duo t₁ (Mark.over 0) (Mark.under 0) := hu'
    have hmap : (duo t₁ (Mark.over 0) (Mark.under 0)).flatMap
        (fun z => [swapFun (Mark.over 0) (Mark.under 0) z]) =
          duo t₁ (Mark.under 0) (Mark.over 0) := by
      cases t₁ <;> decide
    rw [List.map_singleton, hmap]
    cases i
    · exact ⟨_, kink_away_run (sgn e c) _ t₁⟩
    · have hm : Mark.over c ∈ edgeWord v e := by
        have h1 : Mark.over 0 ∈ edgeWord v (e.mapMarks (Mark.map g)) :=
          (hL' _ List.mem_cons_self rfl).subset (by cases t₁ <;> decide)
        rw [ChordRel.mapMarks_eq_bindMarks, edgeWord_bindMarks, ← List.map_eq_flatMap] at h1
        obtain ⟨y, hy, e1⟩ := List.mem_map.1 h1
        rcases mark_cases (mem_marks_of_mem_edgeWord hy) with ⟨k, -, rfl | rfl⟩ | rfl
        · rwa [hi ((over_inj e1).trans h0.symm)] at hy
        · exact absurd e1.symm (over_ne _ _)
        · exact absurd e1.symm (over_ne_wen _)
      rw [ht hm]
      exact ⟨_, kink_run (sgn e c) _⟩

theorem swapMarks_swapMarks (x y : Mark) (d : Diagram Bool) :
    (d.swapMarks x y).swapMarks x y = d := by
  rw [swapMarks_eq, swapMarks_eq, mapMarks_mapMarks, ChordRel.mapMarks_eq_bindMarks]
  refine Eq.trans ?_ (bindMarks_singleton d)
  congr 1
  funext z
  simp only [Function.comp_apply, swapFun]
  split_ifs <;> simp_all

/-- **The spun first move and the unzip.** -/
theorem isotopic_unzipFrom_of_moveR1s (he : IsDiagram e) (he' : IsDiagram e') (h : MoveR1s e e')
    (hu : UnzipAt v v' e) (hP : IsDiagram (unzipFrom v e)) (hP' : IsDiagram (unzipFrom v e')) :
    Isotopic (unzipFrom v e) (unzipFrom v e') := by
  obtain ⟨c, -, hadj, rfl⟩ := h
  obtain ⟨t₁, h⟩ : ∃ t₁, JoinedBy t₁ (Mark.over c) (Mark.under c) e :=
    hadj.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  by_cases ht : Mark.over c ∈ edgeWord v e → t₁ = (sgn e c == e.vertices.getD v true)
  · exact (isotopic_unzipFrom_of_kink he h he' hu hP ht).2
  · have h1 : JoinedBy (!t₁) (Mark.over c) (Mark.under c)
        (e.swapMarks (Mark.over c) (Mark.under c)) := by
      have h2 : Segment (duo t₁ (Mark.over c) (Mark.under c)) e := by cases t₁ <;> exact h
      have h3 := h2.mapMarks (swapFun (Mark.over c) (Mark.under c))
      cases t₁ <;> simp [duo, swapFun, (over_ne c c).symm] at h3 <;> exact h3
    have h2 := isotopic_unzipFrom_of_kink he' h1 (by rwa [swapMarks_swapMarks])
      (unzipAt_reword hu _ _) hP' fun _ => ?_
    · rw [swapMarks_swapMarks] at h2
      exact h2.2.symm
    · have h3 := (Classical.not_imp.1 ht).2
      show (!t₁) = (sgn e c == e.vertices.getD v true)
      revert h3
      cases t₁ <;> cases (sgn e c == e.vertices.getD v true) <;> decide

/-- **The second move and the unzip.** -/
theorem isotopic_unzipFrom_of_moveR2 (he : IsDiagram e) (he' : IsDiagram e') (h : MoveR2 e e')
    (hu : UnzipAt v v' e) (hu' : UnzipAt v v' e') (hP : IsDiagram (unzipFrom v e)) :
    Isotopic (unzipFrom v e) (unzipFrom v e') := by
  obtain ⟨a, ha, b, hb, hab, h₁, h₂, rfl⟩ := h
  obtain ⟨t₁, h₁⟩ : ∃ t₁, Segment (duo t₁ (Mark.over a) (Mark.over b)) e :=
    h₁.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨t₂, h₂⟩ : ∃ t₂, Segment (duo t₂ (Mark.under a) (Mark.under b)) e :=
    h₂.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hne : b ≠ a := fun e' => hab (e' ▸ rfl)
  set g := nameFun a b a with hg
  have hi : Injective g := nameFun_injective a b a
  have g0 : g a = 0 := if_pos rfl
  have g1 : g b = 1 := (if_neg hne).trans (if_pos rfl)
  set σ := signs (sgn e a) (!sgn e a) (sgn e a) with hσ
  have hb' : σ 1 = sgn e b := by
    show (!sgn e a) = sgn e b
    revert hab
    cases sgn e a <;> cases sgn e b <;> decide
  have hs : ∀ x, nameSign e σ (g x) = sgn e x :=
    nameSign_nameFun rfl (fun _ => hb') fun h => absurd rfl h
  have hf := numbers_map (s := nameSign e σ) hi he.1 fun c _ => hs c
  have hmem : ∀ c ∈ crossings e, g c ∈ names (e.mapMarks (Mark.map g)) := fun c hc => by
    rw [names, Set.mem_ofPred_eq, marks_mapMarks]
    exact Or.inl (List.mem_map_of_mem (he.1.mem_marks (List.mem_range.1 hc)).1)
  obtain ⟨f', hf'⟩ := hf.without (cs := [0, 1]) (by
    simpa [← g0, ← g1] using ⟨hmem a ha, hmem b hb⟩)
  have hcs : [0, 1].map (invFun g) = [a, b] := by
    rw [← g0, ← g1]
    simp [leftInverse_invFun hi _]
  rw [hcs, without_eq_bindMarks] at hf'
  have hseg : ∀ u ∈ [duo t₁ (Mark.over 0) (Mark.over 1), duo t₂ (Mark.under 0) (Mark.under 1)],
      Segment u (e.mapMarks (Mark.map g)) := by
    have k₁ := h₁.mapMarks (Mark.map g)
    have k₂ := h₂.mapMarks (Mark.map g)
    rw [← g0, ← g1]
    intro u hu
    rcases List.mem_pair.1 hu with rfl | rfl
    · cases t₁ <;> exact k₁
    · cases t₂ <;> exact k₂
  refine (isotopic_unzipFrom_of_run (N := 3) he he' hu hu' hP hf hf' hseg ?_ ?_
    (fun x hx k hk e => ?_) (fun x hx => ?_) ?_ (σ := σ) (fun k hk => if_pos hk)
    fun L hL hL' => ?_).2
  · cases t₁ <;> cases t₂ <;> decide
  · cases t₁ <;> cases t₂ <;> decide
  · obtain ⟨h1, h2⟩ := mark_of_nameFun hx hk e
    have h3 : k = 0 ∨ k = 1 := by
      rcases h1 with h | h | h
      exacts [Or.inl h, Or.inr h.1, absurd rfl h.2.1]
    rcases h3 with rfl | rfl <;> rcases h2 with rfl | rfl <;> cases t₁ <;> cases t₂ <;> decide
  · refine if_pos fun c hc => hx c ?_
    rcases List.mem_pair.1 hc with rfl | rfl <;> decide
  · cases t₁ <;> cases t₂ <;> decide
  · obtain ⟨⟨e₁, _⟩, _, rfl, rfl, hL₂⟩ := List.map_eq_cons_iff.1 hL
    obtain ⟨⟨e₂, _⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hL₂
    have k₁ : (duo t₁ (Mark.over 0) (Mark.over 1)).flatMap
        (fun x => if ∀ c ∈ ([0, 1] : List ℕ), x.chord ≠ some c then [x] else []) = [] := by
      cases t₁ <;> decide
    have k₂ : (duo t₂ (Mark.under 0) (Mark.under 1)).flatMap
        (fun x => if ∀ c ∈ ([0, 1] : List ℕ), x.chord ≠ some c then [x] else []) = [] := by
      cases t₂ <;> decide
    rw [List.map_cons, List.map_singleton, k₁, k₂]
    exact ⟨_, cancel_run (sgn e a) _ t₁ t₂ e₁ e₂⟩

/-- **The third move and the unzip.** -/
theorem isotopic_unzipFrom_of_moveR3 (he : IsDiagram e) (he' : IsDiagram e') (h : MoveR3 e e')
    (hu : UnzipAt v v' e) (hP : IsDiagram (unzipFrom v e)) :
    Isotopic (unzipFrom v e) (unzipFrom v e') := by
  obtain ⟨a, -, b, -, c, -, hac, h₁, h₂, h₃, hs₁, hs₂, rfl⟩ := h
  have hseg : ∀ {x y : Mark}, Adjacent x y e → Segment (duo (Before x y e) x y) e := by
    intro x y h
    by_cases hb : Before x y e
    · rw [decide_eq_true hb]
      exact hb
    · rw [decide_eq_false hb]
      exact h.resolve_left hb
  have hne : ∀ {x : Mark}, ¬ Adjacent x x e := fun {x} h => by
    obtain ⟨w, hw, hx⟩ : Before x x e := h.elim id id
    have h1 := (List.nodup_flatten.1 ((numbers_self he.1).nodup he.2.2.1)).1 w hw
    simpa using h1.sublist hx.sublist
  have hab : b ≠ a := by
    rintro rfl
    exact hne h₁
  have hbc : c ≠ b := by
    rintro rfl
    exact hne h₃
  have k₁ := hseg h₁
  have k₂ := hseg h₂
  have k₃ := hseg h₃
  have hs₁' : (sgn e a == sgn e b) =
      (decide (Before (Mark.under a) (Mark.over c) e) ==
        decide (Before (Mark.under b) (Mark.under c) e)) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, decide_eq_decide]
    exact hs₁
  have hs₂' : (sgn e b == sgn e c) =
      (decide (Before (Mark.over a) (Mark.over b) e) ==
        decide (Before (Mark.under a) (Mark.over c) e)) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, decide_eq_decide]
    exact hs₂
  generalize decide (Before (Mark.over a) (Mark.over b) e) = t₁ at *
  generalize decide (Before (Mark.under a) (Mark.over c) e) = t₂ at *
  generalize decide (Before (Mark.under b) (Mark.under c) e) = t₃ at *
  set g := nameFun a b c with hg
  have hi : Injective g := nameFun_injective a b c
  have g0 : g a = 0 := if_pos rfl
  have g1 : g b = 1 := (if_neg hab).trans (if_pos rfl)
  have g2 : g c = 2 := (if_neg hac.symm).trans ((if_neg hbc).trans (if_pos rfl))
  set σ := signs (sgn e a) (sgn e b) (sgn e c) with hσ
  have hs : ∀ x, nameSign e σ (g x) = sgn e x :=
    nameSign_nameFun rfl (fun _ => rfl) fun _ _ => rfl
  have hf := numbers_map (s := nameSign e σ) hi he.1 fun c _ => hs c
  have hf' := numbers_map (s := nameSign e σ) hi he'.1 fun c _ => hs c
  have hd' : (((e.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
      (Mark.over c)).swapMarks (Mark.under b) (Mark.under c)).mapMarks (Mark.map g) =
      (e.mapMarks (Mark.map g)).bindMarks fun z => [swapFun (Mark.under 1) (Mark.under 2)
        (swapFun (Mark.under 0) (Mark.over 2) (swapFun (Mark.over 0) (Mark.over 1) z))] := by
    simp only [swapMarks_eq, mapMarks_mapMarks]
    rw [← ChordRel.mapMarks_eq_bindMarks, mapMarks_mapMarks]
    congr 1
    funext z
    simp only [Function.comp_apply, swapFun_map_of_injective hi]
    rw [← g0, ← g1, ← g2]
    rfl
  rw [hd'] at hf'
  have hseg : ∀ u ∈ [duo t₁ (Mark.over 0) (Mark.over 1), duo t₂ (Mark.under 0) (Mark.over 2),
      duo t₃ (Mark.under 1) (Mark.under 2)], Segment u (e.mapMarks (Mark.map g)) := by
    have k₁ := k₁.mapMarks (Mark.map g)
    have k₂ := k₂.mapMarks (Mark.map g)
    have k₃ := k₃.mapMarks (Mark.map g)
    rw [← g0, ← g1, ← g2]
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · cases t₁ <;> exact k₁
    · cases t₂ <;> exact k₂
    · cases t₃ <;> exact k₃
  refine (isotopic_unzipFrom_of_run (N := 3) he he' hu ?_ hP hf hf' hseg ?_ ?_
    (fun x hx k hk e => ?_) (fun x hx => ?_) ?_ (σ := σ) (fun k hk => if_pos hk)
    fun L hL hL' => ?_).2
  · simp only [swapMarks_eq, mapMarks_mapMarks]
    exact unzipAt_reword hu _ _
  · cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  · cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  · obtain ⟨h1, h2⟩ := mark_of_nameFun hx hk e
    have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h3 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl <;> cases t₁ <;> cases t₂ <;>
      cases t₃ <;> decide
  · have h0 : ∀ k < 3, x ≠ Mark.over k ∧ x ≠ Mark.under k := fun k hk =>
      ⟨fun e => hx k hk (e ▸ rfl), fun e => hx k hk (e ▸ rfl)⟩
    rw [swapFun_of_ne (h0 0 (by omega)).1 (h0 1 (by omega)).1,
      swapFun_of_ne (h0 0 (by omega)).2 (h0 2 (by omega)).1,
      swapFun_of_ne (h0 1 (by omega)).2 (h0 2 (by omega)).2]
  · cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  · obtain ⟨⟨e₁, _⟩, _, rfl, rfl, hL₂⟩ := List.map_eq_cons_iff.1 hL
    obtain ⟨⟨e₂, _⟩, _, rfl, rfl, hL₃⟩ := List.map_eq_cons_iff.1 hL₂
    obtain ⟨⟨e₃, _⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hL₃
    have m₁ : (duo t₁ (Mark.over 0) (Mark.over 1)).flatMap
        (fun z => [swapFun (Mark.under 1) (Mark.under 2) (swapFun (Mark.under 0) (Mark.over 2)
          (swapFun (Mark.over 0) (Mark.over 1) z))]) = duo t₁ (Mark.over 1) (Mark.over 0) := by
      cases t₁ <;> decide
    have m₂ : (duo t₂ (Mark.under 0) (Mark.over 2)).flatMap
        (fun z => [swapFun (Mark.under 1) (Mark.under 2) (swapFun (Mark.under 0) (Mark.over 2)
          (swapFun (Mark.over 0) (Mark.over 1) z))]) = duo t₂ (Mark.over 2) (Mark.under 0) := by
      cases t₂ <;> decide
    have m₃ : (duo t₃ (Mark.under 1) (Mark.under 2)).flatMap
        (fun z => [swapFun (Mark.under 1) (Mark.under 2) (swapFun (Mark.under 0) (Mark.over 2)
          (swapFun (Mark.over 0) (Mark.over 1) z))]) = duo t₃ (Mark.under 2) (Mark.under 1) := by
      cases t₃ <;> decide
    rw [List.map_cons, List.map_cons, List.map_singleton, m₁, m₂, m₃]
    exact ⟨_, triangle_run (sgn e a) (sgn e b) (sgn e c) _ t₁ t₂ t₃ e₁ e₂ e₃ hs₁' hs₂'⟩

end WFoamB.SKTG

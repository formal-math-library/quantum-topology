import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves
import Canon.Lemmas.WFoam.SKTG.Plane.Corner

/-!
# New crossings between plane diagrams with named crossings

The second Reidemeister move, read backwards, makes two new crossings. The result is a plane diagram
when the two pieces that cross run along one face. Here they are neighbours of a third piece, which
joins two crossings.

## Main results

* `WFoamB.SKTG.leads_addPair`: the creation of two crossings in a face.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {f : ℕ → ℕ} {s : ℕ → Bool} {d d' e : Diagram Bool} {x y : Mark}

/-- The word `u` is a part of the word of an edge or of a closed component, as the diagram lists it.
The word of a closed component is not read cyclically here: a part that runs past the place where
the list begins does not count, and `Relisted` changes this place. -/
def Segment (u : List Mark) (d : Diagram Bool) : Prop :=
  ∃ w ∈ d.words, u <:+: w

theorem Segment.bindMarks {u : List Mark} (h : Segment u d) (ψ : Mark → List Mark) :
    Segment (u.flatMap ψ) (d.bindMarks ψ) := by
  obtain ⟨w, hw, a, b, rfl⟩ := h
  refine ⟨(a ++ u ++ b).flatMap ψ, ?_, a.flatMap ψ, b.flatMap ψ, ?_⟩
  · rw [bindMarks_eq_reword, words_reword]
    exact List.mem_map_of_mem hw
  · simp

theorem segment_of_mem (h : x ∈ d.marks) : Segment [x] d := by
  obtain ⟨w, hw, hx⟩ := List.mem_flatten.1 h
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  exact ⟨_, hw, a, b, by simp⟩

theorem Segment.of_infix {u v : List Mark} (h : Segment u d) (hv : v <:+: u) : Segment v d := by
  obtain ⟨w, hw, hu⟩ := h
  exact ⟨w, hw, hv.trans hu⟩

/-- The word that a mark becomes when the pieces on the side `j` of the mark `y` and on the side `k`
of the mark `z` cross at the crossings `a` and `b`, of which `a` is next to these marks. -/
def pairMark (y z : Mark) (j k up : Bool) (a b : ℕ) (x : Mark) : List Mark :=
  if x = y then beside j x (pieceMark up a) (pieceMark up b)
  else if x = z then beside k x (pieceMark (!up) a) (pieceMark (!up) b) else [x]

theorem mem_names_iff_pieceMark {o : Bool} {c : ℕ} :
    c ∈ names d ↔ pieceMark o c ∈ d.marks ∨ pieceMark (!o) c ∈ d.marks := by
  cases o
  · exact or_comm
  · exact Iff.rfl

theorem relisted_bindMarks (h : Relisted d d') (ψ : Mark → List Mark) :
    Relisted (d.bindMarks ψ) (d'.bindMarks ψ) := by
  rw [bindMarks_eq_reword, bindMarks_eq_reword, h.2.2.2.1]
  exact relisted_reword h

theorem names_pairMark {y z : Mark} {j k up : Bool} {a b c : ℕ}
    (h : c ∈ names (d.bindMarks (pairMark y z j k up a b))) : c = a ∨ c = b ∨ c ∈ names d := by
  have key : ∀ x ∈ (d.bindMarks (pairMark y z j k up a b)).marks, x.chord = some c →
      c = a ∨ c = b ∨ c ∈ names d := by
    intro x hx hc
    have hl : ∀ {o i}, (pieceMark o i).chord = some c → c = i := fun {o i} h => by
      cases o <;> exact (Option.some.inj h).symm
    rw [marks_bindMarks] at hx
    obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.1 hx
    have hbs : ∀ {i : Bool} {v p q : Mark}, x ∈ beside i v p q → x = v ∨ x = p ∨ x = q := by
      intro i v p q h
      unfold beside at h
      split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> tauto
    unfold pairMark at hxv
    split_ifs at hxv with k1 k2
    · rcases hbs hxv with rfl | rfl | rfl
      exacts [Or.inr (Or.inr (mem_names hv hc)), Or.inl (hl hc), Or.inr (Or.inl (hl hc))]
    · rcases hbs hxv with rfl | rfl | rfl
      exacts [Or.inr (Or.inr (mem_names hv hc)), Or.inl (hl hc), Or.inr (Or.inl (hl hc))]
    · obtain rfl : x = v := by simpa using hxv
      exact Or.inr (Or.inr (mem_names hv hc))
  exact h.elim (fun h => key _ h rfl) fun h => key _ h rfl

/-- Removing the new crossings gives the diagram back. -/
theorem without_pairMark {y z : Mark} {j k up : Bool} {a b : ℕ} (ha : a ∉ names d)
    (hb : b ∉ names d) : without [a, b] (d.bindMarks (pairMark y z j k up a b)) = d := by
  rw [without, bindMarks_eq_reword, reword_reword, chords_reword, reword_eq,
    mapWords_eq_self fun w hw => ?_]
  · rfl
  rw [List.filter_flatMap]
  refine (List.flatMap_congr fun x hx => ?_).trans (List.flatMap_singleton' w)
  have hm := mem_marks_of_mem_words hw hx
  have h : ∀ c, c ∉ names d → x.chord ≠ some c := fun c hc e =>
    hc (mem_names hm e)
  unfold pairMark beside
  split_ifs <;> simp [chord_pieceMark, h a ha, h b hb]

theorem joined_beside {ψ : Mark → List Mark} {i : Bool} {u v : Mark} (hx : x ∈ d.marks)
    (h : ψ x = beside i x u v) : JoinedBy i u v (d.bindMarks ψ) := by
  have h1 := (segment_of_mem hx).bindMarks ψ
  rw [List.flatMap_singleton, h] at h1
  cases i
  · exact h1.of_infix ⟨[], [x], rfl⟩
  · exact h1.of_infix ⟨[x], [], rfl⟩

/-- **Two new crossings in a face.** A piece runs from the crossing `q` to the crossing `z`. The
other pieces at `q` and at `z` on one side of it are made to cross at `a` and `b`. -/
theorem leads_addPair {q z a b : ℕ} {o o' i up j k : Bool} (hqz : q ≠ z)
    (h : Joins i (pieceMark o q) (pieceMark o' z) d) (ha : a ∉ names d) (hb : b ∉ names d)
    (hab : a ≠ b)
    (hj : j = ((i == s q) == o)) (hk : k = ((i == s z) == o')) (hsa : s a = ((j == k) == up))
    (hsb : s b = !s a) :
    Leads s d (d.bindMarks (pairMark (pieceMark (!o) q) (pieceMark (!o') z) j k up a b)) := by
  obtain ⟨d₁, h1, h2⟩ := exists_before (L := [(i, pieceMark o q, pieceMark o' z)])
    (by simpa using h)
    (by simpa using fun e => hqz (pieceMark_eq_iff.1 e).2)
  have hJ : JoinedBy i (pieceMark o q) (pieceMark o' z) d₁ := h2 _ List.mem_cons_self
  have hn : names d₁ = names d := by
    ext c
    simp only [names, Set.mem_ofPred_eq, (marks_perm_of_relisted h1).mem_iff]
  rw [← hn] at ha hb
  refine (leads_of_relisted h1).trans (Leads.trans (fun f e hf he => ?_)
    (leads_of_relisted (ChordRel.relisted_symm (relisted_bindMarks h1 _))))
  set n := e.chords.length with hn
  have hm : pieceMark o q ∈ d₁.marks ∧ pieceMark o' z ∈ d₁.marks := by
    cases i
    exacts [(mem_of_before hJ).symm, mem_of_before hJ]
  have hq : q ∈ names d₁ := mem_names_iff_pieceMark.2 (Or.inl hm.1)
  have hz : z ∈ names d₁ := mem_names_iff_pieceMark.2 (Or.inl hm.2)
  have hfqz : f q ≠ f z := fun e => hqz (hf.injOn hq hz e)
  have hJ' : JoinedBy i (pieceMark o (f q)) (pieceMark o' (f z)) e := by
    rw [← map_pieceMark, ← map_pieceMark]
    cases i
    exacts [hf.before hJ, hf.before hJ]
  have he' := isDiagram_addPair he (hf.lt hq) (hf.lt hz) hfqz hJ' up
  rw [hf.sgn_eq q hq, hf.sgn_eq z hz, ← hj, ← hk] at he'
  set ψ := pairMark (pieceMark (!o) q) (pieceMark (!o') z) j k up a b with hψ
  set ψ' := pairMark (pieceMark (!o) (f q)) (pieceMark (!o') (f z)) j k up n (n + 1) with hψ'
  set cs := e.chords ++ [(j == k) == up, (j == k) != up] with hcs
  change IsDiagram ((e.bindMarks ψ').setChords cs) at he'
  set e' := (e.bindMarks ψ').setChords cs with hee
  have hboth : ∀ {c}, c ∈ names d₁ → ∀ b, pieceMark b c ∈ d₁.marks := by
    intro c hc b
    obtain ⟨k, k1, k2, hk⟩ := hf.exists_name (hf.lt hc)
    obtain rfl := hf.injOn (Or.inl k1) hc hk
    cases b <;> assumption
  set f' : ℕ → ℕ := fun c => if c = a then n else if c = b then n + 1 else f c with hf'
  have f1 : f' a = n := if_pos rfl
  have f2 : f' b = n + 1 := by rw [hf']; simp [hab.symm]
  have f3 : ∀ c ∈ names d₁, f' c = f c := fun c hc => by
    have e1 : c ≠ a := fun e => ha (e ▸ hc)
    have e2 : c ≠ b := fun e => hb (e ▸ hc)
    simp [hf', e1, e2]
  have hs1 : sgn e' n = ((j == k) == up) :=
    (List.getD_append_right _ _ _ _ le_rfl).trans (by rw [Nat.sub_self]; rfl)
  have hs2 : sgn e' (n + 1) = ((j == k) != up) :=
    (List.getD_append_right _ _ _ _ (Nat.le_succ n)).trans (by
      rw [show n.succ - e.chords.length = 1 by omega]; rfl)
  have hs3 : ∀ c < n, sgn e' c = sgn e c := fun c hc => List.getD_append _ _ _ _ hc
  have hnum : Numbers f' s (d₁.bindMarks ψ) e' := by
    refine ⟨he'.1, ?_, ?_, ?_⟩
    · have key : ∀ l, (d₁.bindMarks ψ).relabel f' l = (d₁.relabel f l).bindMarks ψ' := by
        refine bindMarks_relabel fun x hx => ?_
        have i1 : ∀ {o c}, pieceMark o c ∈ d₁.marks →
            (x.map f = pieceMark o (f c) ↔ x = pieceMark o c) :=
          fun {o c} h => ⟨fun e => hf.map_inj hx h (e.trans (map_pieceMark f o c).symm),
            fun e => by rw [e, map_pieceMark]⟩
        have i2 : x.map f' = x.map f := by
          rcases mark_cases hx with ⟨c, hc, rfl | rfl⟩ | rfl
          exacts [congrArg Mark.over (f3 c hc), congrArg Mark.under (f3 c hc), rfl]
        simp only [hψ, hψ', pairMark, i1 (hboth hq _), i1 (hboth hz _)]
        have i3 : ∀ i (u v w : Mark), (beside i u v w).map (Mark.map f') =
            beside i (u.map f') (v.map f') (w.map f') := fun i u v w => by cases i <;> rfl
        split_ifs
        · rw [i3, i2, map_pieceMark, map_pieceMark, f1, f2]
        · rw [i3, i2, map_pieceMark, map_pieceMark, f1, f2]
        · rw [List.map_singleton, i2]
      rw [key]
      conv_rhs => rw [hee, ← hf.relabel_eq]
      rfl
    · have hlt : ∀ {c}, c ∈ names d₁ → f c < n := fun hc => hf.lt hc
      intro u hu v hv huv
      rcases names_pairMark hu with rfl | rfl | hu' <;>
        rcases names_pairMark hv with rfl | rfl | hv'
      · rfl
      · rw [f1, f2] at huv; omega
      · rw [f1, f3 _ hv'] at huv; have := hlt hv'; omega
      · rw [f1, f2] at huv; omega
      · rfl
      · rw [f2, f3 _ hv'] at huv; have := hlt hv'; omega
      · rw [f1, f3 _ hu'] at huv; have := hlt hu'; omega
      · rw [f2, f3 _ hu'] at huv; have := hlt hu'; omega
      · rw [f3 _ hu', f3 _ hv'] at huv
        exact hf.injOn hu' hv' huv
    · intro c hc
      rcases names_pairMark hc with rfl | rfl | hc
      · rw [f1, hs1, hsa]
      · rw [f2, hs2, hsb, hsa]
        cases j <;> cases k <;> cases up <;> rfl
      · rw [f3 _ hc, hs3 _ (hf.lt hc), hf.sgn_eq c hc]
  refine ⟨f', e', hnum, he', ?_⟩
  have hme : ∀ {c}, c ∈ names d₁ → ∀ b, pieceMark b (f c) ∈ e.marks := fun hc b => by
    rw [hf.marks_eq, ← map_pieceMark]
    exact List.mem_map_of_mem (hboth hc b)
  have h1 : JoinedBy j (pieceMark up n) (pieceMark up (n + 1)) e' :=
    joined_beside (hme hq (!o)) (if_pos rfl)
  have h2 : JoinedBy k (pieceMark (!up) n) (pieceMark (!up) (n + 1)) e' :=
    joined_beside (hme hz (!o'))
      ((if_neg fun e => hfqz (pieceMark_eq_iff.1 e).2.symm).trans (if_pos rfl))
  have hJs : ∀ {t x y}, JoinedBy t x y e' → Joins t x y e' := fun {t x y} h => by
    cases t
    exacts [Or.inl h, Or.inl h]
  have hnum' : Numbers id (sgn e') (without [n, n + 1] e') e := by
    have hlt : ∀ {c}, c ∈ names e → c < n := fun hc =>
      hc.elim (fun h => he.1.chord_lt h rfl) fun h => he.1.chord_lt h rfl
    refine ⟨he.1, ?_, fun _ _ _ _ h => h, fun c hc => ?_⟩
    · have h3 := without_pairMark (y := pieceMark (!o) (f q)) (z := pieceMark (!o') (f z)) (j := j)
        (k := k)
        (up := up) (a := n) (b := n + 1) (fun h => lt_irrefl _ (hlt h))
        fun h => absurd (hlt h) (by omega)
      exact (congrArg (fun e'' => e''.relabel id e.chords) h3).trans
        (relabel_eq_self he.1 fun _ _ => rfl)
    · rw [mem_names_without] at hc
      rcases names_pairMark hc.1 with rfl | rfl | hc'
      · exact absurd List.mem_cons_self hc.2
      · exact absurd (by simp) hc.2
      · exact (hs3 _ (hlt hc')).symm
  refine ((leads_moveR2 (a := n) (b := n + 1) (t₁ := if up then j else k)
    (t₂ := if up then k else j) ?_ ?_ ?_).isotopic (numbers_self he'.1) he' hnum').2.symm
  · cases up
    exacts [hJs h2, hJs h1]
  · cases up
    exacts [hJs h1, hJs h2]
  · rw [hs1, hs2]
    cases j <;> cases k <;> cases up <;> decide

end WFoamB.SKTG

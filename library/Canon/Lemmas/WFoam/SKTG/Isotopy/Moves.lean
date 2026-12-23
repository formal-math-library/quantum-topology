import Canon.Lemmas.WFoam.ArrowOperationSame
import Canon.Lemmas.WFoam.SKTG.Isotopy.Named
import Canon.Lemmas.WFoam.SKTG.Plane.Slide
import Canon.Lemmas.WFoam.SKTG.Plane.Triangle

/-!
# Reidemeister moves between diagrams with named crossings
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {f : ℕ → ℕ} {s : ℕ → Bool} {d d' e : Diagram Bool} {x y : Mark}

/-- The fourth move keeps the plane diagrams. -/
theorem IsDiagram.slide (h : IsDiagram d) (hm : Slide d d') : IsDiagram d' := by
  obtain ⟨up, v, hv, l, c, hc, hn, rfl⟩ := hm
  exact (h.isPlain.isDiagram_slide_iff (List.mem_range.1 hv) (List.mem_range.1 hc)
    (by rwa [legMark_def])).2 h

/-- `x` comes immediately before `y` on an edge or on a closed component, around its starting
point if need be. -/
def Meets (x y : Mark) (d : Diagram Bool) : Prop :=
  Before x y d ∨ ∃ w ∈ d.loops, w.getLast? = some x ∧ w.head? = some y

theorem infix_dropLast {a b x : Mark} {w : List Mark} (h : [a, b] <:+: w)
    (hx : w.getLast? = some x) (hb : b ≠ x) : [a, b] <:+: w.dropLast := by
  obtain ⟨u, v, rfl⟩ := h
  rcases List.eq_nil_or_concat v with rfl | ⟨v, z, rfl⟩
  · simp at hx
    exact absurd hx hb
  · refine ⟨u, v, ?_⟩
    rw [List.concat_eq_append, ← List.append_assoc, List.dropLast_concat]

/-- The closed components can be read from starting points that separate none of some disjoint
pairs of consecutive marks. -/
theorem exists_relisted_before {L : List (Mark × Mark)} (hL : ∀ p ∈ L, Meets p.1 p.2 d)
    (hne : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2) :
    ∃ d', Relisted d d' ∧ ∀ p ∈ L, Before p.1 p.2 d' := by
  classical
  set φ : List Mark → List Mark := fun w =>
    if ∃ p ∈ L, w.getLast? = some p.1 ∧ w.head? = some p.2 then w.getLast?.toList ++ w.dropLast
    else w with hφ
  have hrot : ∀ w, φ w ~r w := fun w => by
    simp only [hφ]
    split_ifs with h
    · rcases List.eq_nil_or_concat w with rfl | ⟨t, z, rfl⟩
      · simp
      · rw [List.concat_eq_append, List.dropLast_concat, List.getLast?_append]
        exact List.isRotated_append
    · exact List.IsRotated.refl _
  refine ⟨d.setLoops (d.loops.map φ), (ChordRel.relisted_iff _ _).2 ⟨rfl, rfl, rfl, rfl,
    List.Perm.refl _, ?_⟩, fun p hp => ?_⟩
  · show (d.loops.map φ).map _ = _
    rw [List.map_map]
    exact List.map_congr_left fun w _ => Cycle.coe_eq_coe.2 (hrot w)
  · have key : ∀ w ∈ d.loops, [p.1, p.2] <:+: w → [p.1, p.2] <:+: φ w := fun w hw h => by
      simp only [hφ]
      split_ifs with hq
      · obtain ⟨q, hq, h1, h2⟩ := hq
        exact (infix_dropLast h h1 (hne q hq p hp).symm).trans (List.suffix_append _ _).isInfix
      · exact h
    rcases hL p hp with ⟨w, hw, h⟩ | ⟨w, hw, h1, h2⟩
    · rcases List.mem_append.1 hw with hw | hw
      · exact ⟨w, List.mem_append_left _ hw, h⟩
      · exact ⟨φ w, List.mem_append_right _ (List.mem_map_of_mem hw), key w hw h⟩
    · refine ⟨φ w, List.mem_append_right _ (List.mem_map_of_mem hw), ?_⟩
      simp only [hφ]
      rw [if_pos ⟨p, hp, h1, h2⟩]
      rcases List.eq_nil_or_concat w with rfl | ⟨t, z, rfl⟩
      · simp at h1
      · rw [List.concat_eq_append] at *
        rw [List.dropLast_concat, h1]
        rcases t with - | ⟨b, t⟩
        · simp at h1 h2
          exact absurd (h1.symm.trans h2) (hne p hp p hp)
        · simp at h2
          subst h2
          exact ⟨[], t, by simp⟩

/-- Replacing the marks by words keeps relisting. -/
theorem relisted_reword {φ : Mark → List Mark} {l : List Bool} (h : Relisted d d') :
    Relisted (d.reword (fun w => w.flatMap φ) l) (d'.reword (fun w => w.flatMap φ) l) := by
  rw [ChordRel.relisted_iff] at h ⊢
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  refine ⟨h1, h2, h3, rfl, h5.map _, ?_⟩
  show (d'.loops.map fun w => w.flatMap φ).map _ = (d.loops.map fun w => w.flatMap φ).map _
  have key : ∀ L L' : List (List Mark), L'.map (fun w : List Mark => (w : Cycle Mark)) =
      L.map (fun w : List Mark => (w : Cycle Mark)) →
      (L'.map fun w => w.flatMap φ).map (fun w : List Mark => (w : Cycle Mark)) =
        (L.map fun w => w.flatMap φ).map fun w : List Mark => (w : Cycle Mark) := by
    intro L
    induction L with
    | nil => intro L' h; simp_all
    | cons w L ih =>
      rintro (- | ⟨w', L'⟩) h
      · simp at h
      · simp only [List.map_cons, List.cons.injEq] at h ⊢
        refine ⟨Cycle.coe_eq_coe.2 ?_, ih L' h.2⟩
        obtain ⟨n, rfl⟩ := Cycle.coe_eq_coe.1 h.1
        rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
        conv_lhs => rw [← List.take_append_drop (n % w'.length) w', List.flatMap_append]
        exact List.isRotated_append
  exact key _ _ h6

theorem relisted_relabel (h : Relisted d d') (f : ℕ → ℕ) (l : List Bool) :
    Relisted (d.relabel f l) (d'.relabel f l) := by
  have e : ∀ d : Diagram Bool, d.relabel f l = d.reword (fun w => w.flatMap fun x => [x.map f]) l :=
    fun d => reword_congr (fun w _ => List.map_eq_flatMap) l
  rw [e, e]
  exact relisted_reword h

theorem relisted_mapMarks (h : Relisted d d') (ρ : Mark → Mark) :
    Relisted (d.mapMarks ρ) (d'.mapMarks ρ) := by
  have e : ∀ d : Diagram Bool,
      d.mapMarks ρ = d.reword (fun w => w.flatMap fun x => [ρ x]) d.chords :=
    fun d => (mapMarks_eq_reword _ _).trans (reword_congr (fun w _ => List.map_eq_flatMap) _)
  rw [e, e, h.2.2.2.1]
  exact relisted_reword h

theorem marks_perm_of_relisted (h : Relisted d d') : d'.marks.Perm d.marks :=
  (ChordRel.same_of_relisted h).marks_perm

/-- The order in which the edges are listed and the starting points of the closed components do not
matter. -/
theorem leads_of_relisted (h : Relisted d d') : Leads s d d' := by
  intro f e hf he
  have h1 : Relisted e (d'.relabel f e.chords) := by
    conv_lhs => rw [← hf.relabel_eq]
    exact relisted_relabel h f _
  have hn : names d' = names d := by
    ext c
    simp only [names, Set.mem_ofPred_eq, (marks_perm_of_relisted h).mem_iff]
  have h2 := he.relisted h1
  exact ⟨f, _, ⟨h2.1, rfl, hn ▸ hf.injOn, hn ▸ hf.sgn_eq⟩, h2, .rel _ _ ⟨he, h2, Or.inl h1⟩⟩

/-- The exchange of two marks. -/
def swapFun (x y z : Mark) : Mark :=
  if z = x then y else if z = y then x else z

theorem swapMarks_eq (x y : Mark) (d : Diagram Bool) : d.swapMarks x y = d.mapMarks (swapFun x y) :=
  rfl

namespace Numbers

theorem before (h : Numbers f s d e) (hb : Before x y d) : Before (x.map f) (y.map f) e := by
  obtain ⟨w, hw, hi⟩ := hb
  refine ⟨w.map (Mark.map f), ?_, hi.map _⟩
  rw [← h.relabel_eq, Diagram.relabel, words_reword]
  exact List.mem_map_of_mem hw

theorem nodup (h : Numbers f s d e) (hw : Mark.wen ∉ e.marks) : d.marks.Nodup := by
  refine List.Nodup.of_map (Mark.map f) ?_
  rw [← h.marks_eq]
  have h1 := h.valid.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  rwa [show e.marks.filter (fun x => decide (x ≠ Mark.wen)) = e.marks from
    List.filter_eq_self.2 fun z hz => by simpa using fun e' : z = Mark.wen => hw (e' ▸ hz)] at h1

/-- Marks of the diagram are exchanged under their names as under their numbers. -/
theorem swapFun_map (h : Numbers f s d e) {z : Mark} (hx : x ∈ d.marks) (hy : y ∈ d.marks)
    (hz : z ∈ d.marks) : swapFun x y z ∈ d.marks ∧
      (swapFun x y z).map f = swapFun (x.map f) (y.map f) (z.map f) := by
  unfold swapFun
  have e1 : z.map f = x.map f ↔ z = x := ⟨h.map_inj hz hx, fun e => by rw [e]⟩
  have e2 : z.map f = y.map f ↔ z = y := ⟨h.map_inj hz hy, fun e => by rw [e]⟩
  simp only [e1, e2]
  split_ifs <;> simp_all

/-- A change of the marks of a diagram with named crossings, read on the numbered diagram. -/
theorem mapMarks (h : Numbers f s d e) {ρ ρ' : Mark → Mark}
    (hρ : ∀ x ∈ d.marks, ρ x ∈ d.marks ∧ (ρ x).map f = ρ' (x.map f))
    (hv : (e.mapMarks ρ').Valid) : Numbers f s (d.mapMarks ρ) (e.mapMarks ρ') := by
  have hn : names (d.mapMarks ρ) ⊆ names d := by
    have : ∀ x ∈ (d.mapMarks ρ).marks, x ∈ d.marks := fun x hx => by
      rw [marks_mapMarks] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (hρ y hy).1
    exact fun c hc => hc.imp (this _) (this _)
  refine ⟨hv, ?_, h.injOn.mono hn, fun c hc => h.sgn_eq c (hn hc)⟩
  have key : ∀ l, (d.mapMarks ρ).relabel f l = (d.relabel f l).mapMarks ρ' := fun l => by
    rw [mapMarks_eq_reword, mapMarks_eq_reword, Diagram.relabel, Diagram.relabel, reword_reword,
      reword_reword, chords_reword]
    refine reword_congr (fun w hw => ?_) _
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x hx => (hρ x (mem_marks_of_mem_words hw hx)).2
  exact (key _).trans (congrArg (fun e => e.mapMarks ρ') h.relabel_eq)

end Numbers

/-- The marks of two consecutive marks. -/
theorem mem_of_before (h : Before x y d) : x ∈ d.marks ∧ y ∈ d.marks := by
  obtain ⟨w, hw, hi⟩ := h
  exact ⟨mem_marks_of_mem_words hw (hi.subset (by simp)),
    mem_marks_of_mem_words hw (hi.subset (by simp))⟩

theorem before_asymm (hd : d.marks.Nodup) (h : Before x y d) : ¬ Before y x d := by
  rintro ⟨w', hw', h'⟩
  obtain ⟨w, hw, h⟩ := h
  have hn : ∀ w ∈ d.words, w.Nodup := (List.nodup_flatten.1 hd).1
  have hdis : w = w' := by
    by_contra hne
    obtain ⟨-, h2⟩ := List.nodup_flatten.1 hd
    have : Std.Symm (List.Disjoint (α := Mark)) := ⟨fun _ _ h => h.symm⟩
    exact h2.forall hw hw' hne (h.subset List.mem_cons_self) (h'.subset (by simp))
  subst hdis
  obtain ⟨u, v, rfl⟩ := h
  obtain ⟨u', v', e⟩ := h'
  have hn := hn _ hw
  have i1 : (u ++ [x, y] ++ v).idxOf x = u.length := by
    simp [List.nodup_append] at hn
    rw [List.append_assoc, List.idxOf_append_of_notMem fun hx => (hn.2.2 x hx).1 rfl]
    simp
  have i2 : (u ++ [x, y] ++ v).idxOf y = u.length + 1 := by
    simp [List.nodup_append] at hn
    rw [List.append_assoc, List.idxOf_append_of_notMem fun hx => (hn.2.2 y hx).2.1 rfl]
    have : x ≠ y := hn.2.1.1.1
    simp [this]
  rw [← e] at i1 i2 hn
  have i3 : (u' ++ [y, x] ++ v').idxOf y = u'.length := by
    simp [List.nodup_append] at hn
    rw [List.append_assoc, List.idxOf_append_of_notMem fun hx => (hn.2.2 y hx).1 rfl]
    simp
  have i4 : (u' ++ [y, x] ++ v').idxOf x = u'.length + 1 := by
    simp [List.nodup_append] at hn
    rw [List.append_assoc, List.idxOf_append_of_notMem fun hx => (hn.2.2 x hx).2.1 rfl]
    have : y ≠ x := hn.2.1.1.1
    simp [this]
  omega

/-- Marks that meet, in one direction or the other. -/
def Joins (t : Bool) (x y : Mark) (d : Diagram Bool) : Prop :=
  if t then Meets x y d else Meets y x d

/-- The closed components can be read from starting points that do not separate the pairs of
consecutive marks at which a move takes place. -/
theorem exists_before {L : List (Bool × Mark × Mark)} (hL : ∀ p ∈ L, Joins p.1 p.2.1 p.2.2 d)
    (hne : (L.flatMap fun p => [p.2.1, p.2.2]).Nodup) :
    ∃ d', Relisted d d' ∧ ∀ p ∈ L, if p.1 then Before p.2.1 p.2.2 d'
      else Before p.2.2 p.2.1 d' := by
  have key := exists_relisted_before
    (L := L.map fun p => if p.1 then (p.2.1, p.2.2) else (p.2.2, p.2.1)) (d := d) (fun p hp => ?_)
    fun p hp q hq => ?_
  · obtain ⟨d', h1, h2⟩ := key
    refine ⟨d', h1, fun p hp => ?_⟩
    have := h2 _ (List.mem_map_of_mem hp)
    split_ifs at this ⊢ <;> exact this
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := hL q hq
    unfold Joins at this
    split_ifs at this ⊢ <;> exact this
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨n1, n2⟩ := List.nodup_flatMap.1 hne
    by_cases hpq : p = q
    · subst hpq
      have : p.2.1 ≠ p.2.2 := by simpa using n1 p hp'
      split_ifs
      · exact this
      · exact this.symm
    · have : Std.Symm (Function.onFun (List.Disjoint (α := Mark))
        fun p : Bool × Mark × Mark => [p.2.1, p.2.2]) := ⟨fun _ _ h => List.Disjoint.symm h⟩
      have hd := n2.forall hp' hq' hpq
      refine fun e => hd (a := (if p.1 then (p.2.1, p.2.2) else (p.2.2, p.2.1)).1) ?_ (e ▸ ?_) <;>
        split_ifs <;> simp

/-- A move that changes the marks may be made from other starting points of the closed
components. -/
theorem leads_mapMarks {ρ : Mark → Mark} (h : Relisted d d') (h' : Leads s d' (d'.mapMarks ρ)) :
    Leads s d (d.mapMarks ρ) :=
  ((leads_of_relisted h).trans h').trans
    (leads_of_relisted (ChordRel.relisted_symm (relisted_mapMarks h ρ)))

/-- **The spun first move.** -/
theorem leads_moveR1s {c : ℕ} {t : Bool} (h : Joins t (Mark.over c) (Mark.under c) d) :
    Leads s d (d.swapMarks (Mark.over c) (Mark.under c)) := by
  obtain ⟨d', h1, h2⟩ := exists_before (L := [(t, Mark.over c, Mark.under c)]) (by simpa using h)
    (by simpa using over_ne c c)
  have h2 : Adjacent (Mark.over c) (Mark.under c) d' := by
    have := h2 _ List.mem_cons_self
    cases t
    · exact Or.inr this
    · exact Or.inl this
  refine leads_mapMarks h1 fun f e hf he => ?_
  have hm : Mark.over c ∈ d'.marks ∧ Mark.under c ∈ d'.marks :=
    h2.elim (fun h => mem_of_before h) fun h => (mem_of_before h).symm
  have hr : MoveR1s e (e.swapMarks (Mark.over (f c)) (Mark.under (f c))) :=
    ⟨f c, List.mem_range.2 (hf.lt (Or.inl hm.1)), h2.imp hf.before hf.before, rfl⟩
  have he' := he.moveR1s hr
  exact ⟨f, _, hf.mapMarks (fun x hx => hf.swapFun_map hm.1 hm.2 hx) he'.1, he',
    .rel _ _ ⟨he, he', Or.inr (Or.inr (Or.inl hr))⟩⟩

theorem before_iff_of_ite {t : Bool} (hd : d.marks.Nodup)
    (h : if t then Before x y d else Before y x d) : Before x y d ↔ t = true := by
  cases t
  · exact iff_of_false (before_asymm hd h) (by simp)
  · exact iff_of_true h rfl

/-- **The third move.** The top piece passes over the middle one at `a` and over the bottom one at
`b`, the middle one over the bottom one at `c`; `t₁`, `t₂`, `t₃` say whether the top piece meets `a`
before `b`, the middle one `a` before `c` and the bottom one `b` before `c`. -/
theorem leads_moveR3 {a b c : ℕ} {t₁ t₂ t₃ : Bool} (hac : a ≠ c) (hab : a ≠ b) (hbc : b ≠ c)
    (h₁ : Joins t₁ (Mark.over a) (Mark.over b) d) (h₂ : Joins t₂ (Mark.under a) (Mark.over c) d)
    (h₃ : Joins t₃ (Mark.under b) (Mark.under c) d) (hs₁ : (s a == s b) = (t₂ == t₃))
    (hs₂ : (s b == s c) = (t₁ == t₂)) :
    Leads s d (((d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
      (Mark.over c)).swapMarks (Mark.under b) (Mark.under c)) := by
  obtain ⟨d', h1, h2⟩ := exists_before (d := d) (L := [(t₁, Mark.over a, Mark.over b),
    (t₂, Mark.under a, Mark.over c), (t₃, Mark.under b, Mark.under c)]) (by simp [h₁, h₂, h₃])
    (by simp [over_ne, (over_ne _ _).symm, fun i j => (⟨over_inj, congrArg _⟩ :
      Mark.over i = Mark.over j ↔ i = j), fun i j => (⟨under_inj, congrArg _⟩ :
      Mark.under i = Mark.under j ↔ i = j), hac, hab, hbc])
  have k₁ := h2 (t₁, Mark.over a, Mark.over b) (by simp)
  have k₂ := h2 (t₂, Mark.under a, Mark.over c) (by simp)
  have k₃ := h2 (t₃, Mark.under b, Mark.under c) (by simp)
  dsimp only at k₁ k₂ k₃
  have hadj : ∀ {t : Bool} {x y : Mark}, (if t then Before x y d' else Before y x d') →
      Adjacent x y d' := fun {t x y} h => by
    cases t
    · exact Or.inr h
    · exact Or.inl h
  have hmem : ∀ {x y : Mark}, Adjacent x y d' → x ∈ d'.marks ∧ y ∈ d'.marks := fun h =>
    h.elim mem_of_before fun h => (mem_of_before h).symm
  obtain ⟨m1, m2⟩ := hmem (hadj k₁)
  obtain ⟨m3, m4⟩ := hmem (hadj k₂)
  obtain ⟨m5, m6⟩ := hmem (hadj k₃)
  simp only [swapMarks_eq, mapMarks_mapMarks]
  refine leads_mapMarks h1 fun f e hf he => ?_
  have hnd := hf.nodup he.2.2.1
  have hbe : ∀ {t : Bool} {x y : Mark}, (if t then Before x y d' else Before y x d') →
      (Before (x.map f) (y.map f) e ↔ t = true) := fun {t x y} h => by
    have hnd' : e.marks.Nodup := by
      rw [hf.marks_eq]
      exact (List.nodup_map_iff_inj_on hnd).2 fun x hx y hy => hf.map_inj hx hy
    refine before_iff_of_ite hnd' ?_
    split_ifs at h ⊢ <;> exact hf.before h
  have hr : MoveR3 e (((e.swapMarks (Mark.over (f a)) (Mark.over (f b))).swapMarks
      (Mark.under (f a)) (Mark.over (f c))).swapMarks (Mark.under (f b)) (Mark.under (f c))) := by
    refine ⟨f a, List.mem_range.2 (hf.lt (Or.inl m1)), f b, List.mem_range.2 (hf.lt (Or.inl m2)),
      f c, List.mem_range.2 (hf.lt (Or.inl m4)),
      fun h => hac (hf.injOn (Or.inl m1) (Or.inl m4) h), (hadj k₁).imp hf.before hf.before,
      (hadj k₂).imp hf.before hf.before, (hadj k₃).imp hf.before hf.before, ?_, ?_, rfl⟩
    · rw [hf.sgn_eq a (Or.inl m1), hf.sgn_eq b (Or.inl m2)]
      have e1 := hbe k₂
      have e2 := hbe k₃
      change Before (Mark.under (f a)) (Mark.over (f c)) e ↔ _ at e1
      change Before (Mark.under (f b)) (Mark.under (f c)) e ↔ _ at e2
      rw [e1, e2]
      revert hs₁
      cases s a <;> cases s b <;> cases t₂ <;> cases t₃ <;> decide
    · rw [hf.sgn_eq b (Or.inl m2), hf.sgn_eq c (Or.inl m4)]
      have e1 := hbe k₁
      have e2 := hbe k₂
      change Before (Mark.over (f a)) (Mark.over (f b)) e ↔ _ at e1
      change Before (Mark.under (f a)) (Mark.over (f c)) e ↔ _ at e2
      rw [e1, e2]
      revert hs₂
      cases s b <;> cases s c <;> cases t₁ <;> cases t₂ <;> decide
  have he' := he.moveR3 hr
  simp only [swapMarks_eq, mapMarks_mapMarks] at hr he'
  refine ⟨f, _, hf.mapMarks (fun x hx => ?_) he'.1, he',
    .rel _ _ ⟨he, he', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))⟩⟩
  obtain ⟨n1, e1⟩ := hf.swapFun_map m1 m2 hx
  obtain ⟨n2, e2⟩ := hf.swapFun_map m3 m4 n1
  obtain ⟨n3, e3⟩ := hf.swapFun_map m5 m6 n2
  refine ⟨n3, ?_⟩
  simp only [Function.comp_apply]
  rw [e3, e2, e1]
  rfl

/-- The diagram without the passages through the crossings in a list. -/
def without (cs : List ℕ) (d : Diagram Bool) : Diagram Bool :=
  d.reword (fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) d.chords

theorem marks_without (cs : List ℕ) (d : Diagram Bool) :
    (without cs d).marks = d.marks.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c) :=
  marks_filterWords _ d

theorem mem_names_without {cs : List ℕ} {c : ℕ} :
    c ∈ names (without cs d) ↔ c ∈ names d ∧ c ∉ cs := by
  have h1 : ∀ x : Mark, x.chord = some c → ((∀ k ∈ cs, x.chord ≠ some k) ↔ c ∉ cs) := fun x hx =>
    ⟨fun h hc => h c hc hx, fun h k hk e => h (by rw [hx] at e; cases e; exact hk)⟩
  simp only [names, Set.mem_ofPred_eq, marks_without, List.mem_filter, decide_eq_true_eq,
    h1 (Mark.over c) rfl, h1 (Mark.under c) rfl]
  tauto

theorem relisted_without (h : Relisted d d') (cs : List ℕ) :
    Relisted (without cs d) (without cs d') := by
  have hf : ∀ (q : Mark → Bool) (w : List Mark),
      w.filter q = w.flatMap fun x => if q x then [x] else [] := fun q w => by
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.flatMap_cons, ← ih, List.filter_cons]; split_ifs <;> rfl
  have e : ∀ d : Diagram Bool, without cs d = d.reword (fun w => w.flatMap fun x =>
      if decide (∀ c ∈ cs, x.chord ≠ some c) then [x] else []) d.chords := fun d =>
    reword_congr (fun w _ => hf (fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) w) d.chords
  rw [e, e, h.2.2.2.1]
  exact relisted_reword h

/-- Removing crossings, read on the numbered diagram. -/
theorem Numbers.without {cs : List ℕ} (h : Numbers f s d e) (hcs : ∀ c ∈ cs, c ∈ names d) :
    ∃ f', Numbers f' s (without cs d) (e.removeChords (cs.map f)) := by
  set S := (Finset.range e.chords.length).filter fun c => c ∉ cs.map f with hS
  have hmem : ∀ c ∈ names d, (f c ∈ S ↔ c ∉ cs) := fun c hc => by
    rw [hS, Finset.mem_filter, Finset.mem_range, and_iff_right (h.lt hc), List.mem_map, not_iff_not]
    exact ⟨fun ⟨k, hk, e'⟩ => h.injOn (hcs k hk) hc e' ▸ hk, fun hk => ⟨c, hk, rfl⟩⟩
  refine ⟨rank S ∘ f, ?_⟩
  rw [removeChords_eq_kept h.valid, ← hS]
  refine ⟨h.valid.kept S, ?_, ?_, ?_⟩
  · rw [SKTG.without, Diagram.relabel, reword_reword]
    have key : ∀ l, d.reword (fun w => (w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)).map
        (Mark.map (rank S ∘ f))) l = (d.relabel f l).reword (Mark.keep S) l := fun l => by
      rw [Diagram.relabel, reword_reword]
      refine reword_congr (fun w hw => ?_) l
      unfold Mark.keep
      rw [List.filter_map, List.map_map]
      have e1 : ∀ x ∈ w, decide (∀ c ∈ cs, x.chord ≠ some c) = (Mark.within S ∘ Mark.map f) x := by
        intro x hx
        rcases mark_cases (mem_marks_of_mem_words hw hx) with ⟨c, hc, rfl | rfl⟩ | rfl
        · refine decide_eq_decide.2 (Iff.trans ?_ (hmem c hc).symm)
          exact ⟨fun h hc' => h c hc' rfl, fun h k hk e => by cases e; exact h hk⟩
        · refine decide_eq_decide.2 (Iff.trans ?_ (hmem c hc).symm)
          exact ⟨fun h hc' => h c hc' rfl, fun h k hk e => by cases e; exact h hk⟩
        · exact decide_eq_true fun c _ e => by cases e
      rw [List.filter_congr e1]
      refine List.map_congr_left fun x _ => ?_
      rw [Function.comp_apply, Mark.map_map_eq]
    rw [key, chords_kept]
    conv_rhs => rw [← h.relabel_eq, Diagram.kept, Diagram.relabel, reword_reword, chords_reword]
    rw [Diagram.relabel, reword_reword]
  · intro a ha b hb hab
    rw [mem_names_without] at ha hb
    exact h.injOn ha.1 hb.1 (rank_injOn S ((hmem a ha.1).2 ha.2) ((hmem b hb.1).2 hb.2) hab)
  · intro c hc
    rw [mem_names_without] at hc
    rw [← h.sgn_eq c hc.1]
    have h1 := getElem?_keptAttrs ((hmem c hc.1).2 hc.2) (h.lt hc.1)
    unfold sgn
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, chords_kept]
    exact congrArg (fun o => Option.getD o true) h1

/-- **The second move.** Two crossings of opposite signs whose passages over are consecutive and
whose passages under are consecutive are removed. -/
theorem leads_moveR2 {a b : ℕ} {t₁ t₂ : Bool} (h₁ : Joins t₁ (Mark.over a) (Mark.over b) d)
    (h₂ : Joins t₂ (Mark.under a) (Mark.under b) d) (hs : s a ≠ s b) :
    Leads s d (without [a, b] d) := by
  have hab : a ≠ b := fun e => hs (congrArg s e)
  obtain ⟨d', h1, h2⟩ := exists_before (d := d) (L := [(t₁, Mark.over a, Mark.over b),
    (t₂, Mark.under a, Mark.under b)]) (by simp [h₁, h₂])
    (by simp [over_ne, fun i j => (⟨over_inj, congrArg _⟩ :
      Mark.over i = Mark.over j ↔ i = j), fun i j => (⟨under_inj, congrArg _⟩ :
      Mark.under i = Mark.under j ↔ i = j), hab])
  have hadj : ∀ {t : Bool} {x y : Mark}, (if t then Before x y d' else Before y x d') →
      Adjacent x y d' := fun {t x y} h => by
    cases t
    · exact Or.inr h
    · exact Or.inl h
  have k₁ := hadj (h2 (t₁, Mark.over a, Mark.over b) (by simp))
  have k₂ := hadj (h2 (t₂, Mark.under a, Mark.under b) (by simp))
  obtain ⟨m1, m2⟩ : Mark.over a ∈ d'.marks ∧ Mark.over b ∈ d'.marks :=
    k₁.elim mem_of_before fun h => (mem_of_before h).symm
  refine (leads_of_relisted h1).trans (Leads.trans (d' := without [a, b] d') (fun f e hf he => ?_)
    (leads_of_relisted (ChordRel.relisted_symm (relisted_without h1 _))))
  have hr : MoveR2 e (e.removeChords [f a, f b]) :=
    ⟨f a, List.mem_range.2 (hf.lt (Or.inl m1)), f b, List.mem_range.2 (hf.lt (Or.inl m2)),
      by rwa [hf.sgn_eq a (Or.inl m1), hf.sgn_eq b (Or.inl m2)], k₁.imp hf.before hf.before,
      k₂.imp hf.before hf.before, rfl⟩
  have he' := he.moveR2 hr
  obtain ⟨f', hf'⟩ := hf.without (cs := [a, b]) (by simp [names, m1, m2])
  exact ⟨f', _, hf', he', .rel _ _ ⟨he, he', Or.inr (Or.inr (Or.inr (Or.inl hr)))⟩⟩

/-- What a mark becomes when the piece that crosses a leg at `c` crosses the two other legs instead,
at `c₁` and `c₂`, the former first when `q` holds. -/
def slidMark (up : Bool) (c c₁ c₂ : ℕ) (q : Bool) (z : Mark) : List Mark :=
  if z = legMark up c then [] else if z = pieceMark up c then pair up q c₁ c₂ else [z]

/-- The diagram in which the piece that crosses the leg `l` of the vertex `v` at `c` crosses the two
other legs instead, at `c₁` and `c₂`, the former first when `q` holds. -/
def slid (up : Bool) (v : ℕ) (l : Leg) (c c₁ c₂ : ℕ) (q : Bool) (d : Diagram Bool) : Diagram Bool :=
  insertAt (End.leg v (l + 2)) (legMark up c₂) (insertAt (End.leg v (l + 1)) (legMark up c₁)
    (d.bindMarks (slidMark up c c₁ c₂ q)))

theorem insertAt_relabel (ε : End) (x : Mark) (d : Diagram Bool) (f : ℕ → ℕ) (l : List Bool) :
    (insertAt ε x d).relabel f l = insertAt ε (x.map f) (d.relabel f l) := by
  unfold insertAt Diagram.relabel reword
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

theorem bindMarks_relabel {φ φ' : Mark → List Mark} {f f' : ℕ → ℕ}
    (h : ∀ z ∈ d.marks, (φ z).map (Mark.map f') = φ' (z.map f)) (l : List Bool) :
    (d.bindMarks φ).relabel f' l = (d.relabel f l).bindMarks φ' := by
  rw [bindMarks_eq_reword, bindMarks_eq_reword, Diagram.relabel, Diagram.relabel, reword_reword,
    reword_reword, chords_reword]
  refine reword_congr (fun w hw => ?_) l
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun z hz => h z (mem_marks_of_mem_words hw hz)

theorem insertAt_setChords (ε : End) (x : Mark) (d : Diagram Bool) (l : List Bool) :
    insertAt ε x (d.setChords l) = (insertAt ε x d).setChords l :=
  rfl

theorem slid_setChords {up : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} {q : Bool} (d : Diagram Bool)
    (l' : List Bool) :
    slid up v l c c₁ c₂ q (d.setChords l') = (slid up v l c c₁ c₂ q d).setChords l' := by
  have h : ∀ φ, (d.setChords l').bindMarks φ = (d.bindMarks φ).setChords l' := fun φ => rfl
  rw [slid, slid, h, insertAt_setChords, insertAt_setChords]

theorem eq_or_mem_of_mem_insertAt {ε : End} (h : y ∈ (insertAt ε x d).marks) :
    y = x ∨ y ∈ d.marks := by
  rcases mem_marks.1 h with ⟨t, ht, hy⟩ | h
  · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
    have h1 : ∀ h : y ∈ t.2.1, y ∈ d.marks := fun h => mem_marks.2 (Or.inl ⟨t, ht', h⟩)
    split_ifs at hy
    · exact (List.mem_cons.1 hy).imp_right h1
    · exact (List.mem_append.1 hy).elim (fun h => Or.inr (h1 h)) fun h => Or.inl (by simpa using h)
    · exact Or.inr (h1 hy)
  · exact Or.inr (mem_marks.2 (Or.inr h))

theorem names_slid {up : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ k : ℕ} {q : Bool}
    (h : k ∈ names (slid up v l c c₁ c₂ q d)) : k = c₁ ∨ k = c₂ ∨ k ∈ names d ∧ k ≠ c := by
  have key : ∀ z : Mark, z.chord = some k → z ∈ (slid up v l c c₁ c₂ q d).marks →
      k = c₁ ∨ k = c₂ ∨ k ∈ names d ∧ k ≠ c := by
    intro z hz hm
    have hl : ∀ i, (legMark up i).chord = some i ∧ (pieceMark up i).chord = some i := fun i => by
      cases up <;> exact ⟨rfl, rfl⟩
    have hi : ∀ {i}, some i = some k → k = i := fun h => (Option.some.inj h).symm
    rcases eq_or_mem_of_mem_insertAt hm with rfl | hm
    · exact Or.inr (Or.inl (hi ((hl _).1.symm.trans hz)))
    rcases eq_or_mem_of_mem_insertAt hm with rfl | hm
    · exact Or.inl (hi ((hl _).1.symm.trans hz))
    rw [marks_bindMarks] at hm
    obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hm
    unfold slidMark pair at hzy
    split_ifs at hzy with k1 k2 k3
    · simp at hzy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzy
      rcases hzy with rfl | rfl
      · exact Or.inl (hi ((hl _).2.symm.trans hz))
      · exact Or.inr (Or.inl (hi ((hl _).2.symm.trans hz)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzy
      rcases hzy with rfl | rfl
      · exact Or.inr (Or.inl (hi ((hl _).2.symm.trans hz)))
      · exact Or.inl (hi ((hl _).2.symm.trans hz))
    · obtain rfl : z = y := by simpa using hzy
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · exact mem_names hy hz
      · rintro rfl
        rcases z with (i | i) | ⟨⟩ <;> cases hz <;> cases up <;>
          first | exact k1 rfl | exact k2 rfl
  exact h.elim (key _ rfl) (key _ rfl)

/-- The fourth move, read on the numbered diagram. -/
theorem Numbers.slide {up : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} {q : Bool} {away : Leg → Bool}
    (hf : Numbers f s d e) (hc : c ∈ names d) (h₁ : c₁ ∉ names d) (h₂ : c₂ ∉ names d)
    (h₁₂ : c₁ ≠ c₂) (haway : ∀ k, away k = (d.strandFrom (End.leg v k)).isSome)
    (hs₁ : s c₁ = if away l != away (l + 1) then s c else !s c)
    (hs₂ : s c₂ = if away l != away (l + 2) then s c else !s c)
    (hq : q = ((s c == away l) == up)) (hv : (slide up v l (f c) e).Valid) :
    ∃ f', Numbers f' s (slid up v l c c₁ c₂ q d) (SKTG.slide up v l (f c) e) := by
  set n := e.chords.length with hn
  have hboth : ∀ x : Mark, x.chord = some c → x ∈ d.marks := by
    obtain ⟨k, k1, k2, hk⟩ := hf.exists_name (hf.lt hc)
    obtain rfl := hf.injOn (Or.inl k1) hc hk
    rintro ((i | i) | ⟨⟩) hx <;> cases hx <;> assumption
  have hc₁ : c ≠ c₁ := fun e => h₁ (e ▸ hc)
  have hc₂ : c ≠ c₂ := fun e => h₂ (e ▸ hc)
  set f' : ℕ → ℕ := fun k => if k = c₁ then f c else if k = c₂ then n else f k with hf'
  have f1 : f' c₁ = f c := if_pos rfl
  have f2 : f' c₂ = n := by rw [hf']; simp [h₁₂.symm]
  have f3 : ∀ k ∈ names d, f' k = f k := fun k hk => by
    have e1 : k ≠ c₁ := fun e => h₁ (e ▸ hk)
    have e2 : k ≠ c₂ := fun e => h₂ (e ▸ hk)
    simp [hf', e1, e2]
  have hst : ∀ k, (e.strandFrom (End.leg v k)).isSome = away k := fun k => by
    rw [haway, ← hf.relabel_eq]
    show ((d.strands.map _).find? _).isSome = _
    rw [List.find?_map, Option.isSome_map]
    rfl
  have hs := hf.sgn_eq c hc
  have hcs : (SKTG.slide up v l (f c) e).chords = e.chords.set (f c) (s c₁) ++ [s c₂] := by
    unfold SKTG.slide
    simp only [hst, hs]
    rw [hs₁, hs₂]
    rfl
  refine ⟨f', hv, ?_, ?_, ?_⟩
  · have key : ∀ l', (slid up v l c c₁ c₂ q d).relabel f' l' =
        slid up v l (f c) (f c) n q (d.relabel f l') := fun l' => by
      unfold slid
      rw [insertAt_relabel, insertAt_relabel, map_legMark, map_legMark, f1, f2]
      congr 2
      refine bindMarks_relabel (fun z hz => ?_) l'
      unfold slidMark pair
      rw [← map_legMark f, ← map_pieceMark f]
      have i1 : z.map f = (legMark up c).map f ↔ z = legMark up c :=
        ⟨hf.map_inj hz (hboth _ (by cases up <;> rfl)), fun e => by rw [e]⟩
      have i2 : z.map f = (pieceMark up c).map f ↔ z = pieceMark up c :=
        ⟨hf.map_inj hz (hboth _ (by cases up <;> rfl)), fun e => by rw [e]⟩
      simp only [i1, i2]
      split_ifs with k1 k2 k3
      · rfl
      · simp [map_pieceMark, f1, f2]
      · simp [map_pieceMark, f1, f2]
      · rw [List.map_singleton]
        rcases mark_cases hz with ⟨k, hk, rfl | rfl⟩ | rfl
        · exact congrArg (fun i => [Mark.over i]) (f3 k hk)
        · exact congrArg (fun i => [Mark.under i]) (f3 k hk)
        · rfl
    have hsl : SKTG.slide up v l (f c) e =
        (slid up v l (f c) (f c) n q e).setChords (SKTG.slide up v l (f c) e).chords := by
      have hqe : q = ((sgn e (f c) == (e.strandFrom (End.leg v l)).isSome) == up) := by
        rw [hst, hs, hq]
      rw [hcs, slid, hqe]
      unfold SKTG.slide slidMark pair
      simp only [← legMark_def, ← pieceMark_def, hst, hs, ← hn]
      rw [hs₁, hs₂]
    have hl : ∀ l₀ l', d.relabel f l' = (d.relabel f l₀).setChords l' := fun _ _ => rfl
    rw [key, hl e.chords, slid_setChords, hf.relabel_eq]
    exact hsl.symm
  · have hn' : ∀ k ∈ names d, k ≠ c → f' k = f k ∧ f k ≠ f c ∧ f k < n := fun k hk hkc =>
      ⟨f3 k hk, fun e => hkc (hf.injOn hk hc e), hf.lt hk⟩
    have hcn := hf.lt hc
    intro i hi j hj hij
    rcases names_slid hi with rfl | rfl | ⟨hi', hic⟩ <;>
      rcases names_slid hj with rfl | rfl | ⟨hj', hjc⟩
    · rfl
    · rw [f1, f2] at hij; omega
    · obtain ⟨e1, e2, e3⟩ := hn' _ hj' hjc
      rw [f1, e1] at hij
      exact absurd hij.symm e2
    · rw [f1, f2] at hij; omega
    · rfl
    · obtain ⟨e1, e2, e3⟩ := hn' _ hj' hjc
      rw [f2, e1] at hij; omega
    · obtain ⟨e1, e2, e3⟩ := hn' _ hi' hic
      rw [f1, e1] at hij
      exact absurd hij e2
    · obtain ⟨e1, e2, e3⟩ := hn' _ hi' hic
      rw [f2, e1] at hij; omega
    · rw [f3 _ hi', f3 _ hj'] at hij
      exact hf.injOn hi' hj' hij
  · have hcn := hf.lt hc
    intro k hk
    unfold sgn
    rw [hcs, List.getD_eq_getElem?_getD]
    rcases names_slid hk with rfl | rfl | ⟨hk, hkc⟩
    · rw [f1, List.getElem?_append_left (by simpa using hcn), List.getElem?_set_self hcn]
      rfl
    · rw [f2, List.getElem?_append_right (by simp [hn])]
      simp [hn]
    · have hkc' : f c ≠ f k := fun e => hkc (hf.injOn hk hc e.symm)
      rw [f3 k hk, List.getElem?_append_left (by simpa using hf.lt hk), List.getElem?_set_ne hkc',
        ← List.getD_eq_getElem?_getD]
      exact hf.sgn_eq k hk

/-- The fourth move at a mark of a diagram with named crossings is one of the numbered diagram. -/
theorem Numbers.exists_slide {up : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} {q : Bool}
    {away : Leg → Bool} (hf : Numbers f s d e) (he : IsDiagram e) (hv : v < d.vertices.length)
    (hnext : NextTo (legMark up c) (End.leg v l) d) (h₁ : c₁ ∉ names d) (h₂ : c₂ ∉ names d)
    (h₁₂ : c₁ ≠ c₂) (haway : ∀ k, away k = (d.strandFrom (End.leg v k)).isSome)
    (hs₁ : s c₁ = if away l != away (l + 1) then s c else !s c)
    (hs₂ : s c₂ = if away l != away (l + 2) then s c else !s c)
    (hq : q = ((s c == away l) == up)) : ∃ f', f c < e.chords.length ∧
      NextTo (legMark up (f c)) (End.leg v l) e ∧ Slide e (SKTG.slide up v l (f c) e) ∧
        Numbers f' s (slid up v l c c₁ c₂ q d) (SKTG.slide up v l (f c) e) := by
  have hc : c ∈ names d := by
    obtain ⟨t, ht, h⟩ := hnext
    have hm : legMark up c ∈ d.marks := by
      refine mem_marks_of_mem_words (List.mem_append_left _ (List.mem_map_of_mem ht)) ?_
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact List.mem_of_mem_head? h
      · exact List.mem_of_getLast? h
    cases up
    · exact Or.inl hm
    · exact Or.inr hm
  have hnext' : NextTo (legMark up (f c)) (End.leg v l) e := by
    obtain ⟨t, ht, h⟩ := hnext
    rw [← hf.relabel_eq]
    refine ⟨(t.1, t.2.1.map (Mark.map f), t.2.2), List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩
    rw [List.head?_map, List.getLast?_map, ← map_legMark f up c]
    exact h.imp (fun h => ⟨h.1, by rw [h.2]; rfl⟩) fun h => ⟨h.1, by rw [h.2]; rfl⟩
  have hr : Slide e (SKTG.slide up v l (f c) e) := by
    refine ⟨up, v, List.mem_range.2 ?_, l, f c, List.mem_range.2 (hf.lt hc), ?_, rfl⟩
    · rw [← hf.relabel_eq]
      exact hv
    · rwa [← legMark_def]
  obtain ⟨f', hf'⟩ := hf.slide hc h₁ h₂ h₁₂ haway hs₁ hs₂ hq (he.slide hr).1
  exact ⟨f', hf.lt hc, hnext', hr, hf'⟩

/-- **The fourth move.** -/
theorem leads_slide {up : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} {q : Bool} {away : Leg → Bool}
    (hv : v < d.vertices.length) (hnext : NextTo (legMark up c) (End.leg v l) d)
    (h₁ : c₁ ∉ names d) (h₂ : c₂ ∉ names d) (h₁₂ : c₁ ≠ c₂)
    (haway : ∀ k, away k = (d.strandFrom (End.leg v k)).isSome)
    (hs₁ : s c₁ = if away l != away (l + 1) then s c else !s c)
    (hs₂ : s c₂ = if away l != away (l + 2) then s c else !s c)
    (hq : q = ((s c == away l) == up)) : Leads s d (slid up v l c c₁ c₂ q d) := by
  intro f e hf he
  obtain ⟨f', -, -, hr, hf'⟩ := hf.exists_slide he hv hnext h₁ h₂ h₁₂ haway hs₁ hs₂ hq
  have he' := he.slide hr
  exact ⟨f', _, hf', he', .rel _ _ ⟨he, he', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))⟩⟩

end WFoamB.SKTG

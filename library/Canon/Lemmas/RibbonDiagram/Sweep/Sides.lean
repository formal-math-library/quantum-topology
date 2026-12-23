import Canon.Lemmas.RibbonDiagram.Sweep.Pairing

/-!
# The regions on the two sides of an arc

Along an arc of a picture the region on its left and the region on its right do not change:
they are the regions next to its open strands and the regions seen by its darts.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- The regions `u` on the left and `v` on the right of the open strand `st` are, under the
names `nm` of the regions, the sides `sd` of the arc of the strand. -/
def SideOK (nm : ℕ → ℕ) (sd : ℕ → ℕ × ℕ) (st : LinkStrand C) (u v : ℕ) : Prop :=
  (nm (sd st.1).1, nm (sd st.1).2) = if st.2.2 then (nm u, nm v) else (nm v, nm u)

/-- The regions `R` of the intervals cut out by the row `l` of open strands are, under the names
`nm` of the regions, the sides `sd` of the arcs of the strands; there is one more interval than
strands. -/
def SideRow (nm : ℕ → ℕ) (sd : ℕ → ℕ × ℕ) : List (LinkStrand C) → List ℕ → Prop
  | [], R => R.length = 1
  | st :: l, u :: v :: R => SideOK nm sd st u v ∧ SideRow nm sd l (v :: R)
  | _ :: _, _ => False

/-- A row of strands whose regions are the sides of its arcs, cut behind some strands. -/
theorem sideCheck_append {nm : ℕ → ℕ} {sd : ℕ → ℕ × ℕ} {pre l : List (LinkStrand C)}
    {rpre : List ℕ} {u : ℕ} {R : List ℕ} (h : rpre.length = pre.length) :
    SideRow nm sd (pre ++ l) (rpre ++ u :: R) ↔
      SideRow nm sd pre (rpre ++ [u]) ∧ SideRow nm sd l (u :: R) := by
  induction pre generalizing rpre with
  | nil =>
    obtain rfl : rpre = [] := List.length_eq_zero_iff.mp h
    simp [SideRow]
  | cons st pre ih =>
    match rpre, h with
    | w :: [], h =>
      obtain rfl : pre = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
      simp [SideRow]
    | w :: w' :: rpre, h =>
      have h' : (w' :: rpre).length = pre.length := by simpa using h
      have := ih (rpre := w' :: rpre) h'
      simp only [List.cons_append] at this ⊢
      simp only [SideRow, this, and_assoc]

/-- The regions next to the strand number `j` of a row are the sides of its arc. -/
theorem SideRow.getD {nm : ℕ → ℕ} {sd : ℕ → ℕ × ℕ} {l : List (LinkStrand C)} {R : List ℕ}
    (h : SideRow nm sd l R) {j : ℕ} (hj : j < l.length) :
    SideOK nm sd l[j] (R.getD j 0) (R.getD (j + 1) 0) := by
  induction l generalizing R j with
  | nil => simp at hj
  | cons st l ih =>
    match R, h with
    | u :: v :: R, h =>
      cases j with
      | zero => simpa using h.1
      | succ j => simpa using ih h.2 (by simpa using hj)

/-- A row whose regions are the sides of its arcs stays so when names and sides change in a way
that keeps this for each of its strands. -/
theorem SideRow.mono {nm nm' : ℕ → ℕ} {sd sd' : ℕ → ℕ × ℕ} {l : List (LinkStrand C)}
    {R : List ℕ} (h : SideRow nm sd l R)
    (hst : ∀ st ∈ l, ∀ u v, SideOK nm sd st u v → SideOK nm' sd' st u v) :
    SideRow nm' sd' l R := by
  induction l generalizing R with
  | nil => exact h
  | cons st l ih =>
    match R, h with
    | u :: v :: R, h =>
      exact ⟨hst st List.mem_cons_self u v h.1,
        ih h.2 fun st' hst' => hst st' (List.mem_cons_of_mem _ hst')⟩

/-- The first region of a row may be replaced by a region of the same name. -/
theorem SideRow.head_congr {nm : ℕ → ℕ} {sd : ℕ → ℕ × ℕ} {l : List (LinkStrand C)}
    {u u' : ℕ} {R : List ℕ} (h : SideRow nm sd l (u :: R)) (huu : nm u = nm u') :
    SideRow nm sd l (u' :: R) := by
  match l, R, h with
  | [], R, h => simpa [SideRow] using h
  | st :: l, v :: R, h =>
    refine ⟨?_, h.2⟩
    have h1 := h.1
    unfold SideOK at h1 ⊢
    rw [← huu]
    exact h1

/-- The sides of a strand are kept when the names of the regions are changed by a function of
the names and the sides of its arc are not touched. -/
theorem SideOK.of_comp {nm nm' : ℕ → ℕ} {sd sd' : ℕ → ℕ × ℕ} {st : LinkStrand C} {u v : ℕ}
    (h : SideOK nm sd st u v) (ψ : ℕ → ℕ) (hψ : ∀ c, nm' c = ψ (nm c))
    (hsd : sd' st.1 = sd st.1) : SideOK nm' sd' st u v := by
  unfold SideOK at h ⊢
  rw [hsd, hψ, hψ, hψ u, hψ v]
  have h1 := congrArg (Prod.map ψ ψ) h
  rcases hb : st.2.2 with _ | _ <;> simpa [hb] using h1

/-- A list with at least `p + k` entries is made of `p` entries, then `k` entries, then the
rest. -/
theorem exists_append_of_add_le {α : Type*} (L : List α) {p k : ℕ}
    (h : p + k ≤ L.length) :
    ∃ pre mid post, L = pre ++ (mid ++ post) ∧ pre.length = p ∧ mid.length = k :=
  ⟨L.take p, (L.drop p).take k, (L.drop p).drop k, by simp, by simp; omega, by simp; omega⟩

/-- Equal names of arcs give equal sides after new arcs have been numbered, when the names of
the arcs are not changed. -/
theorem side_name_of_new {nm : ℕ → ℕ} {sd sd' : ℕ → ℕ × ℕ} {name : ℕ → ℕ} {f : ℕ}
    (hlt : ∀ a < f, name a < f) (hge : ∀ a, f ≤ a → name a = a)
    (hsd : ∀ a < f, sd' a = sd a)
    (hold : ∀ a b, a < f → b < f → name a = name b →
      nm (sd a).1 = nm (sd b).1 ∧ nm (sd a).2 = nm (sd b).2)
    {a b : ℕ} (hab : name a = name b) :
    nm (sd' a).1 = nm (sd' b).1 ∧ nm (sd' a).2 = nm (sd' b).2 := by
  rcases lt_or_ge a f with ha | ha
  · rcases lt_or_ge b f with hb | hb
    · rw [hsd a ha, hsd b hb]
      exact hold a b ha hb hab
    · have := hlt a ha
      rw [hab, hge b hb] at this
      omega
  · rcases lt_or_ge b f with hb | hb
    · have := hlt b hb
      rw [← hab, hge a ha] at this
      omega
    · rw [hge a ha, hge b hb] at hab
      subst hab
      exact ⟨rfl, rfl⟩

/-- The regions after a cup. -/
theorem regionStep_cup_of_row (V : C) (x : List (LinkStrand C) × LinkState C) (r : RegionState)
    {rpre post : List ℕ} {y : ℕ} (hrow : r.row = rpre ++ y :: post) :
    ((SweepEvent.cup rpre.length V).regionStep x r).row = rpre ++ y :: r.fresh :: y :: post ∧
      ((SweepEvent.cup rpre.length V).regionStep x r).name = r.name ∧
      ((SweepEvent.cup rpre.length V).regionStep x r).side =
        Function.update r.side x.2.fresh (y, r.fresh) := by
  simp [regionStep, hrow]

/-- The regions after a crossing. -/
theorem regionStep_cross_of_row (o : Bool) (pre : List (LinkStrand C)) (a b : LinkStrand C)
    (rest : List (LinkStrand C)) (s : LinkState C) (r : RegionState)
    {rpre post : List ℕ} {y m z : ℕ} (hrow : r.row = rpre ++ y :: m :: z :: post)
    (hlen : rpre.length = pre.length) :
    ((cross pre.length o).regionStep (pre ++ a :: b :: rest, s) r).row =
        rpre ++ y :: r.fresh :: z :: post ∧
      ((cross pre.length o).regionStep (pre ++ a :: b :: rest, s) r).name = r.name ∧
      ((cross pre.length o).regionStep (pre ++ a :: b :: rest, s) r).side =
        Function.update
          (Function.update r.side s.fresh (if a.2.2 then (r.fresh, z) else (z, r.fresh)))
          (s.fresh + 1) (if b.2.2 then (y, r.fresh) else (r.fresh, y)) := by
  simp [regionStep, hrow, ← hlen]

/-- The regions after a curl. -/
theorem regionStep_curl_of_row (o : Bool) (pre : List (LinkStrand C)) (a : LinkStrand C)
    (rest : List (LinkStrand C)) (s : LinkState C) (r : RegionState)
    {rpre post : List ℕ} {y z : ℕ} (hrow : r.row = rpre ++ y :: z :: post)
    (hlen : rpre.length = pre.length) :
    ((curl pre.length o).regionStep (pre ++ a :: rest, s) r).row = r.row ∧
      ((curl pre.length o).regionStep (pre ++ a :: rest, s) r).name = r.name ∧
      ((curl pre.length o).regionStep (pre ++ a :: rest, s) r).side =
        Function.update
          (Function.update r.side s.fresh (if a.2.2 then (z, r.fresh) else (r.fresh, z)))
          (s.fresh + 1) (if a.2.2 then (y, z) else (z, y)) := by
  simp [regionStep, hrow, ← hlen]

/-- The regions after a cap: the region on the right of the cap is known from now on by the
name of the region on its left. -/
theorem regionStep_cap_of_row (x : List (LinkStrand C) × LinkState C) (r : RegionState)
    {rpre post : List ℕ} {y m z : ℕ} (hrow : r.row = rpre ++ y :: m :: z :: post) :
    ((SweepEvent.cap rpre.length : SweepEvent C).regionStep x r).row = rpre ++ y :: post ∧
      ((SweepEvent.cap rpre.length : SweepEvent C).regionStep x r).side = r.side ∧
      ∀ c, ((SweepEvent.cap rpre.length : SweepEvent C).regionStep x r).name c =
        if r.name c = r.name z then r.name y else r.name c := by
  simp only [regionStep, hrow, List.drop_left, List.take_left]
  split_ifs with hyz
  · refine ⟨rfl, rfl, fun c => ?_⟩
    by_cases hc : r.name c = r.name z
    · simp [hc, hyz]
    · simp [hc]
  · exact ⟨rfl, rfl, fun c => rfl⟩

/-- The picture after a cap: the arc of the right strand is known from now on by the name of
the arc of the left strand. -/
theorem draw_cap_of_append (pre : List (LinkStrand C)) (a b : LinkStrand C)
    (rest : List (LinkStrand C)) (s : LinkState C) :
    ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: rest, s)).1 = pre ++ rest ∧
      ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: rest, s)).2.fresh = s.fresh ∧
      ∀ c, ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: rest, s)).2.name c =
        if s.name c = s.name b.1 then s.name a.1 else s.name c := by
  rw [draw_cap_append]
  split_ifs with hab
  · refine ⟨rfl, rfl, fun c => ?_⟩
    show s.name c = _
    by_cases hc : s.name c = s.name b.1
    · simp [hc, hab]
    · simp [hc]
  · exact ⟨rfl, rfl, fun c => rfl⟩

/-- The regions next to the open strands are the sides of their arcs, and arcs joined by caps
have the same sides. -/
theorem Reach.sideCheck_and {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) :
    SideRow r.name r.side x.1 r.row ∧
      ∀ a b, a < x.2.fresh → b < x.2.fresh → x.2.name a = x.2.name b →
        r.name (r.side a).1 = r.name (r.side b).1 ∧
          r.name (r.side a).2 = r.name (r.side b).2 := by
  induction h with
  | init => exact ⟨rfl, fun a b ha => absurd ha (Nat.not_lt_zero a)⟩
  | @step x r e h' hfit ih =>
    have hlen := h'.length_row
    have hp := h'.paired
    have hnlt : ∀ a < x.2.fresh, x.2.name a < x.2.fresh := fun a ha => h'.name_lt ha
    have hslt : ∀ st ∈ x.1, st.1 < x.2.fresh := fun st hst => h'.strand_lt hst
    obtain ⟨l, s⟩ := x
    simp only at hlen hnlt hslt ih
    cases e with
    | cup p V =>
      have hfit' : p ≤ l.length := hfit
      obtain ⟨pre, mid, rest, rfl, rfl, hmid⟩ := exists_append_of_add_le l (p := p) (k := 0)
        (by omega)
      obtain rfl : mid = [] := List.length_eq_zero_iff.mp hmid
      obtain ⟨rpre, rmid, post, hrow, hrpre, hrmid⟩ :=
        exists_append_of_add_le r.row (p := pre.length) (k := 1) (by simp at hlen; omega)
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hrmid
      simp only [List.nil_append, List.cons_append] at hrow hslt ih
      obtain ⟨h1, h2, h3⟩ := hrpre ▸ regionStep_cup_of_row V (pre ++ rest, s) r hrow
      rw [List.nil_append, draw_cup_append, h1, h2, h3]
      have hsd : ∀ a < s.fresh, Function.update r.side s.fresh (y, r.fresh) a = r.side a :=
        fun a ha => Function.update_of_ne (Nat.ne_of_lt ha) _ _
      have hmono : ∀ st ∈ pre ++ rest, ∀ u v, SideOK r.name r.side st u v →
          SideOK r.name (Function.update r.side s.fresh (y, r.fresh)) st u v :=
        fun st hst u v hh => hh.of_comp (fun c => c) (fun _ => rfl) (hsd _ (hslt st hst))
      have ih1 := ih.1
      rw [hrow, sideCheck_append hrpre] at ih1
      refine ⟨(sideCheck_append hrpre).mpr ⟨ih1.1.mono fun st hst =>
        hmono st (List.mem_append_left _ hst), ?_, ?_, ih1.2.mono fun st hst =>
        hmono st (List.mem_append_right _ hst)⟩, fun a b _ _ hab => ?_⟩
      · simp [SideOK, LinkState.fresh]
      · simp [SideOK, LinkState.fresh]
      · exact side_name_of_new hnlt hp.1 hsd ih.2 hab
    | cross p o =>
      have hfit' : p + 1 < l.length := hfit
      obtain ⟨pre, mid, rest, rfl, rfl, hmid⟩ := exists_append_of_add_le l (p := p) (k := 2)
        (by omega)
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hmid
      obtain ⟨rpre, rmid, post, hrow, hrpre, hrmid⟩ :=
        exists_append_of_add_le r.row (p := pre.length) (k := 3) (by simp at hlen; omega)
      obtain ⟨y, m, z, rfl⟩ := List.length_eq_three.mp hrmid
      simp only [List.nil_append, List.cons_append] at hrow hslt ih ⊢
      obtain ⟨h1, h2, h3⟩ := regionStep_cross_of_row o pre a b rest s r hrow hrpre
      rw [draw_cross_append, h1, h2, h3]
      have hsd : ∀ c < s.fresh, Function.update
          (Function.update r.side s.fresh (if a.2.2 then (r.fresh, z) else (z, r.fresh)))
          (s.fresh + 1) (if b.2.2 then (y, r.fresh) else (r.fresh, y)) c = r.side c :=
        fun c hc => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hmono : ∀ st ∈ pre ++ a :: b :: rest, ∀ u v, SideOK r.name r.side st u v →
          SideOK r.name (Function.update
            (Function.update r.side s.fresh (if a.2.2 then (r.fresh, z) else (z, r.fresh)))
            (s.fresh + 1) (if b.2.2 then (y, r.fresh) else (r.fresh, y))) st u v :=
        fun st hst u v hh => hh.of_comp (fun c => c) (fun _ => rfl) (hsd _ (hslt st hst))
      have ih1 := ih.1
      rw [hrow, sideCheck_append hrpre] at ih1
      obtain ⟨ihpre, -, -, ihrest⟩ := ih1
      refine ⟨(sideCheck_append hrpre).mpr ⟨ihpre.mono fun st hst =>
        hmono st (List.mem_append_left _ hst), ?_, ?_, ihrest.mono fun st hst =>
        hmono st (List.mem_append_right _ (by simp [hst]))⟩, fun a' b' _ _ hab => ?_⟩
      · rcases hb : b.2.2 with _ | _ <;> simp [SideOK, LinkState.cross, hb]
      · rcases ha : a.2.2 with _ | _ <;> simp [SideOK, LinkState.cross, ha]
      · exact side_name_of_new hnlt hp.1 hsd ih.2 hab
    | curl p o =>
      have hfit' : p < l.length := hfit
      obtain ⟨pre, mid, rest, rfl, rfl, hmid⟩ := exists_append_of_add_le l (p := p) (k := 1)
        (by omega)
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hmid
      obtain ⟨rpre, rmid, post, hrow, hrpre, hrmid⟩ :=
        exists_append_of_add_le r.row (p := pre.length) (k := 2) (by simp at hlen; omega)
      obtain ⟨y, z, rfl⟩ := List.length_eq_two.mp hrmid
      simp only [List.nil_append, List.cons_append] at hrow hslt ih ⊢
      obtain ⟨h1, h2, h3⟩ := regionStep_curl_of_row o pre a rest s r hrow hrpre
      rw [draw_curl_append, h1, h2, h3]
      have hsd : ∀ c < s.fresh, Function.update
          (Function.update r.side s.fresh (if a.2.2 then (z, r.fresh) else (r.fresh, z)))
          (s.fresh + 1) (if a.2.2 then (y, z) else (z, y)) c = r.side c :=
        fun c hc => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hmono : ∀ st ∈ pre ++ a :: rest, ∀ u v, SideOK r.name r.side st u v →
          SideOK r.name (Function.update
            (Function.update r.side s.fresh (if a.2.2 then (z, r.fresh) else (r.fresh, z)))
            (s.fresh + 1) (if a.2.2 then (y, z) else (z, y))) st u v :=
        fun st hst u v hh => hh.of_comp (fun c => c) (fun _ => rfl) (hsd _ (hslt st hst))
      have ih1 := ih.1
      rw [hrow, sideCheck_append hrpre] at ih1
      obtain ⟨ihpre, -, ihrest⟩ := ih1
      rw [hrow]
      refine ⟨(sideCheck_append hrpre).mpr ⟨ihpre.mono fun st hst =>
        hmono st (List.mem_append_left _ hst), ?_, ihrest.mono fun st hst =>
        hmono st (List.mem_append_right _ (by simp [hst]))⟩, fun a' b' _ _ hab => ?_⟩
      · rcases ha : a.2.2 with _ | _ <;> simp [SideOK, LinkState.curl, ha]
      · exact side_name_of_new hnlt hp.1 hsd ih.2 hab
    | cap p =>
      obtain ⟨a₀, b₀, ha₀, hb₀, hdown, hup⟩ := hfit
      have hpl : p + 1 < l.length := (List.getElem?_eq_some_iff.mp hb₀).1
      obtain ⟨pre, mid, rest, rfl, rfl, hmid⟩ := exists_append_of_add_le l (p := p) (k := 2)
        (by omega)
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hmid
      obtain ⟨rpre, rmid, post, hrow, hrpre, hrmid⟩ :=
        exists_append_of_add_le r.row (p := pre.length) (k := 3) (by simp at hlen; omega)
      obtain ⟨y, m, z, rfl⟩ := List.length_eq_three.mp hrmid
      simp only [List.nil_append, List.cons_append] at hrow hslt ih ha₀ hb₀ ⊢
      obtain rfl : a = a₀ := by simpa using ha₀
      obtain rfl : b = b₀ := by simpa using hb₀
      obtain ⟨h1, h2, h3⟩ := hrpre ▸ regionStep_cap_of_row (C := C)
        (pre ++ a :: b :: rest, s) r hrow
      obtain ⟨d1, d2, d3⟩ := draw_cap_of_append pre a b rest s
      rw [d1, d2, h1, h2]
      generalize ((SweepEvent.cap pre.length : SweepEvent C).regionStep
        (pre ++ a :: b :: rest, s) r).name = nm' at h3 ⊢
      generalize ((SweepEvent.cap pre.length).draw (pre ++ a :: b :: rest, s)).2.name = name'
        at d3 ⊢
      have ih1 := ih.1
      rw [hrow, sideCheck_append hrpre] at ih1
      obtain ⟨ihpre, iha, ihb, ihrest⟩ := ih1
      have hyz : nm' y = nm' z := by
        rw [h3, h3]
        simp
      have hmono : ∀ (st : LinkStrand C) (u v : ℕ), SideOK r.name r.side st u v →
          SideOK nm' r.side st u v :=
        fun st u v hh => hh.of_comp (fun c => if c = r.name z then r.name y else c) h3 rfl
      refine ⟨(sideCheck_append hrpre).mpr ⟨ihpre.mono fun st _ => hmono st,
        ((ihrest.mono fun st _ => hmono st).head_congr hyz.symm)⟩, fun a' b' ha' hb' hab => ?_⟩
      have hA := hmono a y m iha
      have hB := hmono b m z ihb
      unfold SideOK at hA hB
      rw [hdown] at hA
      rw [hup] at hB
      simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at hA hB
      have hal : a.1 < s.fresh := hslt a (by simp)
      have hbl : b.1 < s.fresh := hslt b (by simp)
      have key : ∀ c d, c < s.fresh → d < s.fresh → s.name c = s.name d →
          nm' (r.side c).1 = nm' (r.side d).1 ∧ nm' (r.side c).2 = nm' (r.side d).2 := by
        intro c d hc hd hcd
        obtain ⟨e1, e2⟩ := ih.2 c d hc hd hcd
        rw [h3, h3, h3, h3, e1, e2]
        exact ⟨rfl, rfl⟩
      have hba : nm' (r.side b.1).1 = nm' (r.side a.1).1 ∧
          nm' (r.side b.1).2 = nm' (r.side a.1).2 :=
        ⟨hB.1.trans hA.1.symm, hB.2.trans (hyz.symm.trans hA.2.symm)⟩
      rw [d3, d3] at hab
      by_cases hca : s.name a' = s.name b.1
      · by_cases hcb : s.name b' = s.name b.1
        · exact key a' b' ha' hb' (hca.trans hcb.symm)
        · rw [if_pos hca, if_neg hcb] at hab
          obtain ⟨e1, e2⟩ := key a' b.1 ha' hbl hca
          obtain ⟨e3, e4⟩ := key a.1 b' hal hb' hab
          exact ⟨e1.trans (hba.1.trans e3), e2.trans (hba.2.trans e4)⟩
      · by_cases hcb : s.name b' = s.name b.1
        · rw [if_neg hca, if_pos hcb] at hab
          obtain ⟨e1, e2⟩ := key a' a.1 ha' hal hab
          obtain ⟨e3, e4⟩ := key b.1 b' hbl hb' hcb.symm
          exact ⟨e1.trans (hba.1.symm.trans e3), e2.trans (hba.2.symm.trans e4)⟩
        · rw [if_neg hca, if_neg hcb] at hab
          exact key a' b' ha' hb' hab

/-- The regions next to an open strand are the sides of its arc. -/
theorem Reach.side_row {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {j : ℕ} (hj : j < x.1.length) :
    (r.name (r.side (x.1[j]).1).1, r.name (r.side (x.1[j]).1).2) =
      if (x.1[j]).2.2 then (r.name (r.row.getD j 0), r.name (r.row.getD (j + 1) 0))
      else (r.name (r.row.getD (j + 1) 0), r.name (r.row.getD j 0)) :=
  h.sideCheck_and.1.getD hj

/-- Arcs joined by caps have the same sides. -/
theorem Reach.side_name {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {a b : ℕ} (ha : a < x.2.fresh) (hb : b < x.2.fresh)
    (hab : x.2.name a = x.2.name b) :
    r.name (r.side a).1 = r.name (r.side b).1 ∧ r.name (r.side a).2 = r.name (r.side b).2 :=
  h.sideCheck_and.2 a b ha hb hab

end RibbonDiagramB

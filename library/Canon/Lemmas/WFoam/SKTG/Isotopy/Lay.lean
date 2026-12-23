import Canon.Lemmas.WFoam.SKTG.Isotopy.Weave

/-!
# A piece moved across crossings and vertices

A piece that crosses other pieces of a plane diagram, all over or all under, is moved across a
crossing, across a vertex, or off a piece that it crosses twice in a row.

## Main definitions

* `WFoamB.SKTG.lay`: the diagram with the piece.

## Main results

* `WFoamB.SKTG.leads_lay_vertex`, `WFoamB.SKTG.leads_lay_crossing`,
  `WFoamB.SKTG.leads_lay_cancel`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {s : ℕ → Bool} {κ : ℕ} {D : Diagram Bool} {up b : Bool} {nm : Port → ℕ}
  {W u t : List Port} {p q : Port}

/-- The mark next to the place `q`, when the piece crosses the piece at `q` coming from its other
end. -/
def near (up : Bool) (nm : Port → ℕ) (W : List Port) (D : Diagram Bool) (q : Port) : List Mark :=
  if across D q ∈ W then [legMark up (nm (across D q))] else []

/-- The marks on the piece itself. -/
def track (up b : Bool) (nm : Port → ℕ) (W : List Port) : List Mark :=
  (if b then W else W.reverse).map fun p => pieceMark up (nm p)

/-- The diagram `D` whose gap is filled by a piece that crosses the pieces of `D` at the places `W`,
over them when `up` holds and under them otherwise. It has the place on its right, and its
crossings come in the order `W`, when `b` holds; otherwise it has the place on its left and its
crossings come in the opposite order. The crossing at the place `p` has the name `nm p`. The marks
of `D` with the name `κ` are left out. -/
def lay (κ : ℕ) (up b : Bool) (nm : Port → ℕ) (W : List Port) (D : Diagram Bool) :
    Diagram Bool :=
  weave κ (near up nm W D) (track up b nm W) D

/-- The names `nm` of the crossings of the piece are new, and they have the right signs. -/
structure IsNaming (s : ℕ → Bool) (up b : Bool) (nm : Port → ℕ) (D : Diagram Bool) : Prop
    extends IsOpen D where
  wen : Mark.wen ∈ D.marks
  injective : Function.Injective nm
  notMem : ∀ p, nm p ∉ names D
  sign : ∀ p, s (nm p) = ((leaves D p == up) == b)

theorem mem_track {x : Mark} (h : x ∈ track up b nm W) : ∃ p ∈ W, x = pieceMark up (nm p) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  refine ⟨p, ?_, rfl⟩
  split_ifs at hp
  · exact hp
  · exact List.mem_reverse.1 hp

theorem mem_near {x : Mark} (h : x ∈ near up nm W D q) : ∃ p ∈ W, x = legMark up (nm p) := by
  unfold near at h
  split_ifs at h with h1
  · exact ⟨_, h1, List.mem_singleton.1 h⟩
  · exact absurd h List.not_mem_nil

/-- A name that the piece does not use is not the name of a crossing. -/
theorem IsNaming.notMem_names (h : IsNaming s up b nm D) {I : Port → List Mark} {w : List Mark}
    (hI : ∀ q, ∀ x ∈ I q, ∃ p ∈ W, x = legMark up (nm p))
    (hw : ∀ x ∈ w, ∃ p ∈ W, x = pieceMark up (nm p)) (hp : p ∉ W) :
    nm p ∉ names (weave κ I w D) := by
  have key : ∀ x ∈ (weave κ I w D).marks, x.chord ≠ some (nm p) := by
    intro x hx e
    rcases mem_weave hx with ⟨hx, hxw, -⟩ | hx | ⟨q, hx⟩
    · exact h.notMem p (mem_names hx e)
    · obtain ⟨r, hr, rfl⟩ := hw x hx
      rw [chord_pieceMark] at e
      exact hp (h.injective (Option.some.inj e) ▸ hr)
    · obtain ⟨r, hr, rfl⟩ := hI q x hx
      rw [chord_legMark] at e
      exact hp (h.injective (Option.some.inj e) ▸ hr)
  exact fun hn => hn.elim (fun h => key _ h rfl) fun h => key _ h rfl

theorem leg_add_ne (l : Leg) : l + 1 ≠ l ∧ l + 2 ≠ l ∧ l + 1 ≠ l + 2 := by
  revert l
  decide

/-- The marks next to the places once the crossing at the place `p` is next to `p`. -/
theorem gather_near (h : IsOpen D) (hp : p ∈ W) (hp' : across D p ∉ W) :
    gather D p (near up nm W D) = fun q => if q = p then [legMark up (nm p)]
      else if across D q ∈ W ∧ across D q ≠ p then [legMark up (nm (across D q))] else [] := by
  funext q
  unfold gather near
  by_cases h1 : q = p
  · subst h1
    simp [hp', h.across_across, hp]
  by_cases h2 : q = across D p
  · subst h2
    simp [h1, h.across_across]
  · have h3 : across D q ≠ p := fun e => h2 (by rw [← e, h.across_across])
    simp [h1, h2, h3]

theorem inr_leg_inj {v : ℕ} {k l : Leg} :
    (Sum.inr (End.leg v k) : Port) = Sum.inr (End.leg v l) ↔ k = l :=
  Sum.inr_injective.eq_iff.trans (leg_ne v k l)

theorem slidMark_legMark {c c₁ c₂ k : ℕ} {q : Bool} (h : k ≠ c) :
    slidMark up c c₁ c₂ q (legMark up k) = [legMark up k] := by
  rw [slidMark, if_neg (mt legMark_inj.1 h), if_neg (legMark_ne_pieceMark _ _ _)]

theorem slidMark_pieceMark {c c₁ c₂ k : ℕ} {q : Bool} (h : k ≠ c) :
    slidMark up c c₁ c₂ q (pieceMark up k) = [pieceMark up k] := by
  rw [slidMark, if_neg (legMark_ne_pieceMark _ _ _).symm, if_neg (mt pieceMark_inj.1 h)]

theorem slid_weave (h : IsOpen D) {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} {q : Bool} {I : Port → List Mark}
    {w : List Mark} (hI : ∀ r, pieceMark up c ∉ I r) (hc : c ∉ names D) :
    slid up v l c c₁ c₂ q (weave κ I w D) = weave κ (fun r =>
      (if r = Sum.inr (End.leg v (l + 2)) then [legMark up c₂] else
        if r = Sum.inr (End.leg v (l + 1)) then [legMark up c₁] else []) ++
        (I r).flatMap (slidMark up c c₁ c₂ q)) (w.flatMap (slidMark up c c₁ c₂ q)) D := by
  rw [slid, bindMarks_weave (fun r z hz => ?_) fun z hz hzw _ => ?_, insertAt_weave h,
    insertAt_weave h]
  · congr 1
    funext r
    have hne : (Sum.inr (End.leg v (l + 2)) : Port) ≠ Sum.inr (End.leg v (l + 1)) :=
      fun e => (leg_add_ne l).2.2 (inr_leg_inj.1 e).symm
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    all_goals simp
  · unfold slidMark
    have hz' : z ≠ pieceMark up c := fun e => hI r (e ▸ hz)
    rw [if_neg hz']
    split_ifs <;> simp
  · unfold slidMark
    rw [if_neg, if_neg]
    · exact fun e => hc (mem_names hz (e ▸ chord_pieceMark up c))
    · exact fun e => hc (mem_names hz (e ▸ chord_legMark up c))

/-- **The piece is moved across a vertex.** -/
theorem leads_lay_vertex (h : IsNaming s up b nm D) {v : ℕ} {l : Leg} (hv : v < D.vertices.length)
    (hl : ∀ k, End.leg v k ∈ D.strandEnds) (hp : p = Sum.inr (End.leg v l))
    (hW : (u ++ p :: t).Nodup) (h₀ : across D p ∉ u ++ p :: t)
    (h₁ : across D (Sum.inr (End.leg v (l + 1))) ∉ u ++ p :: t)
    (h₂ : across D (Sum.inr (End.leg v (l + 2))) ∉ u ++ p :: t) :
    Leads s (lay κ up b nm (u ++ p :: t) D)
      (lay κ up b nm (u ++ across D (Sum.inr (End.leg v (l + 1))) ::
        across D (Sum.inr (End.leg v (l + 2))) :: t) D) := by
  have hO := h.toIsOpen
  have hpl : ∀ k, IsPlace D (Sum.inr (End.leg v k)) := fun k =>
    isPlace_iff.2 (Or.inl ⟨_, hl k, rfl⟩)
  have hpW : p ∈ u ++ p :: t := by simp
  have hg := gather_near (up := up) (nm := nm) hO hpW h₀
  have hgm : ∀ q, ∀ x ∈ gather D p (near up nm (u ++ p :: t) D) q,
      ∃ r ∈ u ++ p :: t, x = legMark up (nm r) := by
    intro q x hx
    rw [hg] at hx
    dsimp only at hx
    split_ifs at hx with k1 k2
    · exact ⟨p, hpW, List.mem_singleton.1 hx⟩
    · exact ⟨_, k2.1, List.mem_singleton.1 hx⟩
    · exact absurd hx List.not_mem_nil
  have hw : ∀ x ∈ track up b nm (u ++ p :: t), ∃ r ∈ u ++ p :: t, x = pieceMark up (nm r) :=
    fun x => mem_track
  refine (leads_gather hO p).1.trans ?_
  have key := leads_slide (s := s) (q := b) (away := fun k => leaves D (Sum.inr (End.leg v k)))
    (d := weave κ (gather D p (near up nm (u ++ p :: t) D)) (track up b nm (u ++ p :: t)) D)
    (c := nm p) (up := up) (l := l) hv
    (nextTo_dress _ _ (hl l) (t := []) (by rw [hg, hp]; simp))
    (h.notMem_names hgm hw h₁) (h.notMem_names hgm hw h₂)
    (fun e => (leg_add_ne l).2.2 (inr_leg_inj.1 (hO.across_injective (h.injective e))))
    (fun k => (isSome_strandFrom_dress _ _ _ _ _).symm) ?_ ?_ ?_
  · rw [slid_weave hO (fun r hr => ?_) (h.notMem p)] at key
    · refine Eq.mp (congrArg _ ?_) key
      have hp' : p ∉ u ∧ p ∉ t := by
        have := List.nodup_append.1 hW
        simp only [List.nodup_cons, List.mem_cons] at this
        exact ⟨fun hu => this.2.2 _ hu _ (Or.inl rfl) rfl, this.2.1.1⟩
      have hflat : ∀ L : List Port, p ∉ L → (L.map fun r => pieceMark up (nm r)).flatMap
          (slidMark up (nm p) (nm (across D (Sum.inr (End.leg v (l + 1)))))
            (nm (across D (Sum.inr (End.leg v (l + 2))))) b) = L.map fun r => pieceMark up (nm r) :=
        fun L hL => by
          rw [List.flatMap_map, List.map_eq_flatMap]
          exact List.flatMap_congr fun r hr => slidMark_pieceMark fun e => hL (h.injective e ▸ hr)
      have h1 : (Sum.inr (End.leg v (l + 1)) : Port) ≠ p := fun e =>
        (leg_add_ne l).1 (inr_leg_inj.1 (e.trans hp))
      have h2 : (Sum.inr (End.leg v (l + 2)) : Port) ≠ p := fun e =>
        (leg_add_ne l).2.1 (inr_leg_inj.1 (e.trans hp))
      unfold lay
      congr 1
      · funext r
        rw [hg]
        simp only [near, List.mem_append, List.mem_cons, hO.across_injective.eq_iff] at h₀ h₁ h₂ ⊢
        by_cases e0 : r = p
        · subst e0
          have e1 : slidMark up (nm r) (nm (across D (Sum.inr (End.leg v (l + 1)))))
            (nm (across D (Sum.inr (End.leg v (l + 2))))) b (legMark up (nm r)) = [] := if_pos rfl
          simp [h1.symm, h2.symm, e1, not_or.1 h₀]
          tauto
        · by_cases e1 : r = Sum.inr (End.leg v (l + 1))
          · have e2 : r ≠ Sum.inr (End.leg v (l + 2)) := fun e =>
              (leg_add_ne l).2.2 (inr_leg_inj.1 (e1.symm.trans e))
            rw [if_neg e2, if_pos e1, if_neg e0, if_neg fun h => h₁ (e1 ▸ h.1),
              if_pos (Or.inr (Or.inl e1)), e1]
            rfl
          · by_cases e2 : r = Sum.inr (End.leg v (l + 2))
            · subst e2
              simp [e0, h₂]
            · simp only [e0, e1, e2, if_false, false_or, List.nil_append]
              by_cases k : across D r ∈ u ∨ across D r ∈ t
              · have hk : across D r ≠ p := fun e => k.elim (e ▸ hp'.1) (e ▸ hp'.2)
                rw [if_pos ⟨by tauto, hk⟩, if_pos k, List.flatMap_singleton,
                  slidMark_legMark fun e => hk (h.injective e)]
              · rw [if_neg fun h => k (by tauto), if_neg k]
                rfl
      · have e1 : ∀ c₁ c₂, slidMark up (nm p) c₁ c₂ b (pieceMark up (nm p)) =
            if b then [pieceMark up c₁, pieceMark up c₂] else [pieceMark up c₂, pieceMark up c₁] :=
          fun c₁ c₂ => (if_neg (legMark_ne_pieceMark _ _ _).symm).trans (if_pos rfl)
        have i1 := hflat u hp'.1
        have i2 := hflat t hp'.2
        have i3 := hflat u.reverse (mt List.mem_reverse.1 hp'.1)
        have i4 := hflat t.reverse (mt List.mem_reverse.1 hp'.2)
        unfold track
        cases b
        · simp [List.flatMap_append, i3, i4, e1, -List.map_reverse]
        · simp [List.flatMap_append, i1, i2, e1]
    · obtain ⟨r, -, e⟩ := hgm _ _ hr
      exact legMark_ne_pieceMark _ _ _ e.symm
  · rw [h.sign, h.sign, hO.leaves_across (hpl _), hp]
    cases leaves D (Sum.inr (End.leg v l)) <;> cases leaves D (Sum.inr (End.leg v (l + 1))) <;>
      cases up <;> cases b <;> rfl
  · rw [h.sign, h.sign, hO.leaves_across (hpl _), hp]
    cases leaves D (Sum.inr (End.leg v l)) <;> cases leaves D (Sum.inr (End.leg v (l + 2))) <;>
      cases up <;> cases b <;> rfl
  · rw [h.sign, hp]
    cases leaves D (Sum.inr (End.leg v l)) <;> cases up <;> cases b <;> rfl

theorem Joins.symm {i : Bool} {x y : Mark} {d : Diagram Bool} (h : Joins i x y d) :
    Joins (!i) y x d := by
  cases i <;> exact h

theorem filter_track {P : Mark → Bool} (h : ∀ r ∈ u ++ t, P (pieceMark up (nm r)) = true)
    (hp : P (pieceMark up (nm p)) = false) (hq : P (pieceMark up (nm q)) = false) :
    (track up b nm (u ++ p :: q :: t)).filter P = track up b nm (u ++ t) := by
  have key : ∀ L : List Port, (∀ r ∈ L, r ∈ u ++ t) →
    (L.map fun r => pieceMark up (nm r)).filter P =
      L.map fun r => pieceMark up (nm r) := fun L hL => List.filter_eq_self.2 fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact h r (hL r hr)
  have i1 := key u (by simp +contextual)
  have i2 := key t (by simp +contextual)
  have i3 := key u.reverse (by simp +contextual)
  have i4 := key t.reverse (by simp +contextual)
  unfold track
  cases b
  · simp [List.filter_append, i3, i4, hp, hq, -List.map_reverse]
  · simp [List.filter_append, i1, i2, hp, hq]

/-- Crossings of the piece are removed. -/
theorem without_weave {cs : List ℕ} {I : Port → List Mark} {w : List Mark}
    (hcs : ∀ c ∈ cs, c ∉ names D) : without cs (weave κ I w D) =
      weave κ (fun q => (I q).filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))
        (w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) D := by
  have hf : ∀ (q : Mark → Bool) (w : List Mark),
      w.filter q = w.flatMap fun x => if q x then [x] else [] := fun q w => by
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.flatMap_cons, ← ih, List.filter_cons]; split_ifs <;> rfl
  have e : without cs (weave κ I w D) = (weave κ I w D).bindMarks fun x =>
      if decide (∀ c ∈ cs, x.chord ≠ some c) then [x] else [] := by
    rw [bindMarks_eq_reword]
    exact reword_congr (fun w _ => hf _ w) _
  rw [e, bindMarks_weave (fun q z _ => by split_ifs <;> simp) fun z hz hzw _ => ?_]
  · simp only [hf]
  · have h : ∀ c ∈ cs, z.chord ≠ some c := fun c hc e => hcs c hc (mem_names hz e)
    exact if_pos (decide_eq_true h)

/-- Two crossings of the piece that follow each other on the piece. -/
theorem IsNaming.joins_track (h : IsNaming s up b nm D) {I : Port → List Mark} (p q : Port)
    (u t : List Port) : Joins b (pieceMark up (nm p)) (pieceMark up (nm q))
      (weave κ I (track up b nm (u ++ p :: q :: t)) D) := by
  cases b
  · exact Or.inl (before_weave_word h.wen (u := t.reverse.map fun p => pieceMark up (nm p))
      (t := u.reverse.map fun p => pieceMark up (nm p)) (by simp [track, -List.map_reverse]))
  · exact Or.inl (before_weave_word h.wen (u := u.map fun p => pieceMark up (nm p))
      (t := t.map fun p => pieceMark up (nm p)) (by simp [track]))

/-- Two crossings of opposite signs that follow each other on both pieces are removed. -/
theorem leads_without {a c : ℕ} {i j : Bool} {d : Diagram Bool}
    (h₁ : Joins i (pieceMark up a) (pieceMark up c) d)
      (h₂ : Joins j (legMark up a) (legMark up c) d)
    (hs : s a ≠ s c) : Leads s d (without [a, c] d) := by
  cases up
  · exact leads_moveR2 h₂ h₁ hs
  · exact leads_moveR2 h₁ h₂ hs

/-- **The piece is moved off a piece that it crosses twice in a row.** -/
theorem leads_lay_cancel (h : IsNaming s up b nm D) (hp : IsPlace D p)
    (hW : (u ++ p :: across D p :: t).Nodup) :
    Leads s (lay κ up b nm (u ++ p :: across D p :: t) D) (lay κ up b nm (u ++ t) D) := by
  have hO := h.toIsOpen
  have hne := hO.across_ne hp
  set W := u ++ p :: across D p :: t with hWd
  have h1 : near up nm W D p = [legMark up (nm (across D p))] := if_pos (by simp [hWd])
  have h2 : near up nm W D (across D p) = [legMark up (nm p)] := by
    rw [near, hO.across_across, if_pos (by simp [hWd])]
  have h3 : gather D p (near up nm W D) p =
      [legMark up (nm (across D p)), legMark up (nm p)] := by
    rw [gather, if_pos rfl, h1, h2]
    rfl
  obtain ⟨i, hi⟩ := joins_weave_place (κ := κ) (w := track up b nm W) hp h3
  refine (leads_gather hO p).1.trans ?_
  have key := leads_without (s := s) (h.joins_track p (across D p) u t) hi.symm (by
    rw [h.sign, h.sign, hO.leaves_across hp]
    cases leaves D p <;> cases up <;> cases b <;> decide)
  refine Eq.mp (congrArg _ ?_) key
  rw [without_weave (by simp [h.notMem])]
  have hu : (p ∉ u ∧ across D p ∉ u) ∧ p ∉ t ∧ across D p ∉ t := by
    have := List.nodup_append.1 hW
    simp only [List.nodup_cons, List.mem_cons, not_or] at this
    exact ⟨⟨fun h => this.2.2 _ h _ (Or.inl rfl) rfl,
      fun h => this.2.2 _ h _ (Or.inr (Or.inl rfl)) rfl⟩, this.2.1.1.2, this.2.1.2.1⟩
  have hk : ∀ {r : Port} {x : Mark}, x.chord = some (nm r) → r ≠ p → r ≠ across D p →
      decide (∀ c ∈ [nm p, nm (across D p)], x.chord ≠ some c) = true := by
    intro r x hx h1 h2
    simp [hx, h.injective.eq_iff, h1, h2]
  unfold lay
  congr 1
  · funext r
    by_cases e0 : r = p
    · subst e0
      rw [h3, near, if_neg (by simp [hu])]
      simp [chord_legMark]
    by_cases e1 : r = across D p
    · subst e1
      rw [near, hO.across_across, if_neg (by simp [hu]), gather, if_neg e0, if_pos rfl]
      rfl
    rw [gather, if_neg e0, if_neg e1]
    have e2 : across D r ≠ p := fun e => e1 (by rw [← e, hO.across_across])
    have e3 : across D r ≠ across D p := fun e => e0 (hO.across_injective e)
    unfold near
    by_cases k : across D r ∈ u ++ t
    · rw [if_pos k, if_pos (by simp [hWd] at k ⊢; tauto)]
      exact List.filter_eq_self.2 fun x hx =>
        hk (by rw [List.mem_singleton.1 hx, chord_legMark]) e2 e3
    · rw [if_neg k, if_neg (by simpa [hWd, e2, e3] using k)]
      rfl
  · refine filter_track (fun r hr => hk (chord_pieceMark _ _) (fun e => ?_) fun e => ?_) ?_ ?_
    · rw [e] at hr
      simp [hu] at hr
    · rw [e] at hr
      simp [hu] at hr
    · simp [chord_pieceMark]
    · simp [chord_pieceMark]

end WFoamB.SKTG

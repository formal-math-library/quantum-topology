import Canon.Lemmas.WFoam.ChordRel.Unzip
import Canon.Lemmas.WFoam.SKTG.Isotopy.Named
import Canon.Lemmas.WFoam.SKTG.Plane.Grid

/-!
# An unzip keeps the planar diagrams

-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel ArrowFlow Function

variable {α : Type*} {ι : α → α} {F : Mark → Bool → α} {E : End → α} {d : Diagram Bool} {v v' : ℕ}
  {a b : List Mark}

/-- A diagram with named crossings is planar when every flow on it can be lifted to heights. -/
theorem Numbers.isDiagram {f : ℕ → ℕ} {s : ℕ → Bool} {X e : Diagram Bool} (h : Numbers f s X e)
    (he : IsPlain e) (H : ∀ F E, Follows flowRule.opp F E E X →
      (∀ c ∈ names X, flowRule.crossing (s c) (F (Mark.over c)) (F (Mark.under c))) →
      (∀ v < X.vertices.length,
        flowRule.vertex (E (End.leg v 0)) (E (End.leg v 1)) (E (End.leg v 2))) →
      ∃ (F' : Mark → Bool → ℚ × ℚ) (E' : End → ℚ × ℚ), Follows sideRule.opp F' E' E' X ∧
        (∀ c ∈ names X, sideRule.crossing (s c) (F' (Mark.over c)) (F' (Mark.under c)) ∧
          ∀ i, (F' (Mark.over c) i).1 - (F' (Mark.over c) i).2 = F (Mark.over c) i ∧
            (F' (Mark.under c) i).1 - (F' (Mark.under c) i).2 = F (Mark.under c) i) ∧
        (∀ v < X.vertices.length,
          sideRule.vertex (E' (End.leg v 0)) (E' (End.leg v 1)) (E' (End.leg v 2)) ∧
            ∀ l, (E' (End.leg v l)).1 - (E' (End.leg v l)).2 = E (End.leg v l)) ∧
        (∀ i < X.ends, (E' (End.tangle i)).1 - (E' (End.tangle i)).2 = E (End.tangle i)) ∧
        (X.ends = 2 → E' (End.tangle 1) = (E' (End.tangle 0)).swap)) : IsDiagram e := by
  refine he.isDiagram ((planar_iff_exists_isLift he.valid he.caps he.wen he.ends).2
    fun F E hF => ?_)
  have hfol : ∀ {α : Type} {ι : α → α} {F : Mark → Bool → α} {E : End → α}, Follows ι F E E e ↔
      Follows ι (fun x => F (x.map f)) E E X := by
    intro α ι F E
    conv_lhs => rw [← h.relabel_eq]
    exact follows_mapMarks
  have hve : e.vertices = X.vertices := (congrArg Diagram.vertices h.relabel_eq).symm
  have hen : e.ends = X.ends := (congrArg Diagram.ends h.relabel_eq).symm
  obtain ⟨F', E', h1, h2, h3, h4, h5⟩ := H (fun x => F (x.map f)) E (hfol.1 hF.follows)
    (fun c hc => h.sgn_eq c hc ▸ hF.crossing (f c) (h.lt hc)) (fun v hv => hF.vertex v (hve ▸ hv))
  set g : ℕ → ℕ := Function.invFunOn f (names X)
  have hg : ∀ c ∈ names X, g (f c) = c := fun c hc => h.injOn.leftInvOn_invFunOn hc
  have key : ∀ c < e.chords.length, ∃ k ∈ names X, f k = c ∧ g c = k := fun c hc => by
    obtain ⟨k, hk, -, rfl⟩ := h.exists_name hc
    exact ⟨k, Or.inl hk, rfl, hg k (Or.inl hk)⟩
  refine ⟨fun x => F' (x.map g), E', ⟨⟨hfol.2 ((follows_congr (fun x hx => ?_) (fun _ _ => rfl)
    fun _ _ => rfl).1 h1), fun c hc => ?_, fun v hv => (h3 v (hve ▸ hv)).1⟩, fun c hc i => ?_,
      fun v hv => (h3 v (hve ▸ hv)).2, fun i hi => h4 i (hen ▸ hi), fun h => h5 (hen ▸ h)⟩⟩
  · rcases mark_cases hx with ⟨c, hc, rfl | rfl⟩ | rfl
    · exact congrArg (fun k => F' (Mark.over k)) (hg c hc).symm
    · exact congrArg (fun k => F' (Mark.under k)) (hg c hc).symm
    · rfl
  · obtain ⟨k, hk, rfl, hgk⟩ := key c hc
    show sideRule.crossing _ (F' (Mark.over (g (f k)))) (F' (Mark.under (g (f k))))
    rw [hgk, h.sgn_eq k hk]
    exact (h2 k hk).1
  · obtain ⟨k, hk, rfl, hgk⟩ := key c hc
    show (F' (Mark.over (g (f k))) i).1 - (F' (Mark.over (g (f k))) i).2 = _ ∧
      (F' (Mark.under (g (f k))) i).1 - (F' (Mark.under (g (f k))) i).2 = _
    rw [hgk]
    exact (h2 k hk).2 i

/-- Values follow the result of a closing step exactly when they follow the diagram before, for
suitable values at the ends that are joined. -/
theorem follows_finish (hι : Involutive ι) {P : Closing} {C : Diagram Bool} (hC : P.Ready C) :
    Follows ι F E E (P.finish C) ↔ ∃ M : End → α,
      Follows ι F (fun e => if e ∈ P.fused then M e else E (P.ren e))
        (fun e => if e ∈ P.fused then ι (M e) else E (P.ren e)) C := by
  rw [← follows_foldr_fuse hι hC.2.2.1 hC.1 hC.2.1 hC.2.2.2]
  unfold Closing.finish
  generalize P.fused.foldr fuse C = X
  exact and_congr List.forall_mem_map Iff.rfl

/-- Values follow a diagram in which an edge is unzipped exactly when they follow the two copies of
the edge and the rest of the diagram, for suitable values at the ends of the copies. -/
theorem follows_unzipWith (hι : Involutive ι) (h : UnzipAt v v' d) (hd : d.HasSkeleton)
    (hw : Mark.wen ∉ edgeWord v d) : Follows ι F E E (unzipWith v v' a b d) ↔ ∃ K : End → α,
      (∀ e ∉ edgeLegs v v', K e = E (e.map id (shiftDown [v, v']) id)) ∧
      Runs ι F (ι (K (End.leg v 1))) a (ι (K (End.leg v' 2))) ∧
      Runs ι F (ι (K (End.leg v 2))) b (ι (K (End.leg v' 1))) ∧ Follows ι F K K (edgeRest v d) := by
  have hZ := h.edgeCut hd hw
  rw [unzipWith_eq h.isSome, follows_finish hι (ready_unzipPre hZ d.ends d.vertices a b)]
  have hf : ∀ e, e ∈ (unzipClosing v v' d.ends d.vertices).fused ↔ e ∈ edgeLegs v v' := by
    clear * -
    intro e
    simp only [unzipClosing, edgeLegs_eq, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  simp only [hf]
  have key : ∀ M K : End → α, (∀ e ∈ edgeLegs v v', K e = if e ∈ (edgeRest v d).stops then ι (M e)
      else M e) → (∀ e ∉ edgeLegs v v', K e = E (e.map id (shiftDown [v, v']) id)) →
      (Follows ι F (fun e => if e ∈ edgeLegs v v' then M e else E (e.map id (shiftDown [v, v']) id))
        (fun e => if e ∈ edgeLegs v v' then ι (M e) else E (e.map id (shiftDown [v, v']) id))
        (unzipPre v v' a b (edgeRest v d)) ↔
      Runs ι F (ι (K (End.leg v 1))) a (ι (K (End.leg v' 2))) ∧
      Runs ι F (ι (K (End.leg v 2))) b (ι (K (End.leg v' 1))) ∧
        Follows ι F K K (edgeRest v d)) := by
    intro M K hK hE
    have hl : ∀ e : End, e = End.leg v 1 ∨ e = End.leg v 2 ∨ e = End.leg v' 1 ∨ e = End.leg v' 2 →
        e ∈ edgeLegs v v' := fun e he => by
      rw [edgeLegs_eq]
      rcases he with rfl | rfl | rfl | rfl <;> simp
    have h1 : ∀ e ∈ edgeLegs v v', e ∈ (edgeRest v d).stops → ι (K e) = M e := fun e he h => by
      rw [hK e he, if_pos h, hι]
    have h2 : ∀ e ∈ edgeLegs v v', e ∈ (edgeRest v d).starts → K e = M e := fun e he h => by
      rw [hK e he, if_neg (hZ.2.2.2.1 e h)]
    have l1 := hl _ (Or.inl rfl)
    have l2 := hl _ (Or.inr (Or.inl rfl))
    have l3 := hl _ (Or.inr (Or.inr (Or.inl rfl)))
    have l4 := hl _ (Or.inr (Or.inr (Or.inr rfl)))
    rw [h1 _ l1 hZ.2.2.2.2.1, h1 _ l2 hZ.2.2.2.2.2.1, h2 _ l3 hZ.2.2.2.2.2.2.1,
      h2 _ l4 hZ.2.2.2.2.2.2.2.1]
    have hc : Follows ι F (fun e => if e ∈ edgeLegs v v' then M e else
        E (e.map id (shiftDown [v, v']) id)) (fun e => if e ∈ edgeLegs v v' then ι (M e) else
        E (e.map id (shiftDown [v, v']) id)) (edgeRest v d) ↔ Follows ι F K K (edgeRest v d) := by
      refine follows_congr (fun _ _ => rfl) (fun e he => ?_) fun e he => ?_
      · by_cases h : e ∈ edgeLegs v v'
        · rw [if_pos h, h2 e h he]
        · rw [if_neg h, hE e h]
      · by_cases h : e ∈ edgeLegs v v'
        · rw [if_pos h, ← h1 e h he, hι]
        · rw [if_neg h, hE e h]
    rw [← hc]
    simp only [Follows, unzipPre, setStrands, strands_mk, loops_mk,
      List.forall_mem_cons, l1, l2, l3, l4, if_true, and_assoc]
  constructor
  · rintro ⟨M, h⟩
    obtain ⟨K, hK, hK'⟩ : ∃ K : End → α, (∀ e ∈ edgeLegs v v', K e = if e ∈ (edgeRest v d).stops
        then ι (M e) else M e) ∧ ∀ e ∉ edgeLegs v v', K e = E (e.map id (shiftDown [v, v']) id) :=
      ⟨fun e => if e ∈ edgeLegs v v' then (if e ∈ (edgeRest v d).stops then ι (M e) else M e)
        else E (e.map id (shiftDown [v, v']) id), fun _ he => if_pos he, fun _ he => if_neg he⟩
    exact ⟨K, hK', (key M K hK hK').1 h⟩
  · rintro ⟨K, hK, h⟩
    obtain ⟨M, hM⟩ : ∃ M : End → α, ∀ e, K e = if e ∈ (edgeRest v d).stops
        then ι (M e) else M e := by
      refine ⟨fun e => if e ∈ (edgeRest v d).stops then ι (K e) else K e, fun e => ?_⟩
      by_cases he : e ∈ (edgeRest v d).stops <;> simp [he, hι (K e)]
    exact ⟨M, (key M K (fun e _ => hM e) hK).2 h⟩

/-! ### The copies of a crossing -/

/-- The number of a copy of the crossing `c` when an edge of a diagram with `n` crossings is
doubled: `a` is `1` on the far copy of the over strand and `b` is `1` on the far copy of the under
strand. -/
def copyNo (n a b c : ℕ) : ℕ :=
  c + a * n + b * (2 * n)

theorem copyNo_inv {β : Type*} {HO : ℕ → ℕ → ℕ → β} {n a b c : ℕ} (hc : c < n) (ha : a ≤ 1) :
    HO (copyNo n a b c % n) (copyNo n a b c / n % 2) (copyNo n a b c / n / 2) = HO c a b := by
  have e : copyNo n a b c = c + n * (a + 2 * b) := by unfold copyNo; ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hc, show (0 + (a + 2 * b)) % 2 = a by omega,
      show (0 + (a + 2 * b)) / 2 = b by omega]

variable {L : List Bool} {t far : Bool} {w : List Mark} {x : Mark} {p q : α}

/-- The first (`i` false) or last (`i` true) mark of a copy of a passage through a crossing. -/
def rim (L : List Bool) (t : Bool) (w : List Mark) (far i : Bool) : Mark → Mark
  | Mark.over c => Mark.over (copyNo L.length far.toNat
      (if i = (L.getD c true == t) then 0 else (decide (Mark.under c ∈ w)).toNat) c)
  | Mark.under c => Mark.under (copyNo L.length
      (if i = (L.getD c true == t) then (decide (Mark.over c ∈ w)).toNat else 0) far.toNat c)
  | Mark.wen => Mark.wen

/-- The values at the two ends of the piece between the two marks of a copy of a passage belong to
each other. -/
def Linked (ι : α → α) (F : Mark → Bool → α) (L : List Bool) (t : Bool)
    (w : List Mark) (far : Bool) :
    Mark → Prop
  | Mark.over c => Mark.under c ∈ w →
      F (Mark.over (copyNo L.length far.toNat 1 c)) (L.getD c true == t) =
        ι (F (Mark.over (copyNo L.length far.toNat 0 c)) !(L.getD c true == t))
  | Mark.under c => Mark.over c ∈ w →
      F (Mark.under (copyNo L.length 1 far.toNat c)) (!(L.getD c true == t)) =
        ι (F (Mark.under (copyNo L.length 0 far.toNat c)) (L.getD c true == t))
  | Mark.wen => True

theorem doubleMark_over (L : List Bool) (t : Bool) (w : List Mark) (far : Bool) (c : ℕ) :
    doubleMark L t w far (Mark.over c) = if Mark.under c ∈ w then
      if L.getD c true == t then [Mark.over (copyNo L.length far.toNat 1 c),
        Mark.over (copyNo L.length far.toNat 0 c)] else [Mark.over (copyNo L.length far.toNat 0 c),
          Mark.over (copyNo L.length far.toNat 1 c)]
            else [Mark.over (copyNo L.length far.toNat 0 c)] := by
  cases far <;> simp [doubleMark, copyNo]

theorem doubleMark_under (L : List Bool) (t : Bool) (w : List Mark) (far : Bool) (c : ℕ) :
    doubleMark L t w far (Mark.under c) = if Mark.over c ∈ w then
      if L.getD c true == t then [Mark.under (copyNo L.length 0 far.toNat c),
        Mark.under (copyNo L.length 1 far.toNat c)]
          else [Mark.under (copyNo L.length 1 far.toNat c),
          Mark.under (copyNo L.length 0 far.toNat c)]
            else [Mark.under (copyNo L.length 0 far.toNat c)] := by
  cases far <;> simp [doubleMark, copyNo, Nat.add_right_comm c L.length]

/-- The marks of the copies of a passage over a crossing. -/
theorem mem_doubleMark_over {c : ℕ} : x ∈ doubleMark L t w far (Mark.over c) ↔
    ∃ b ≤ (decide (Mark.under c ∈ w)).toNat, x = Mark.over (copyNo L.length far.toNat b c) := by
  rw [doubleMark_over]
  by_cases hw : Mark.under c ∈ w
  · have : ∀ b, b ≤ 1 ↔ b = 0 ∨ b = 1 := fun b => by omega
    simp only [hw, if_true, decide_true, Bool.toNat_true, this, or_and_right,
      exists_or, exists_eq_left]
    split_ifs <;> simp [or_comm]
  · simp [hw]

/-- The marks of the copies of a passage under a crossing. -/
theorem mem_doubleMark_under {c : ℕ} : x ∈ doubleMark L t w far (Mark.under c) ↔
    ∃ a ≤ (decide (Mark.over c ∈ w)).toNat, x = Mark.under (copyNo L.length a far.toNat c) := by
  rw [doubleMark_under]
  by_cases hw : Mark.over c ∈ w
  · have : ∀ b, b ≤ 1 ↔ b = 0 ∨ b = 1 := fun b => by omega
    simp only [hw, if_true, decide_true, Bool.toNat_true, this, or_and_right,
      exists_or, exists_eq_left]
    split_ifs <;> simp [or_comm]
  · simp [hw]

theorem runs_doubleMark (hι : Involutive ι) (hx : x ≠ Mark.wen) :
    Runs ι F p (doubleMark L t w far x) q ↔ F (rim L t w far false x) false = ι p ∧
      q = ι (F (rim L t w far true x) true) ∧ Linked ι F L t w far x := by
  have hs : ∀ y z : α, y = ι z ↔ z = ι y := fun y z => by rw [eq_comm, hι.eq_iff]
  rcases x with (c | c) | ⟨⟩
  · show Runs ι F p (doubleMark L t w far (Mark.over c)) q ↔ _
    rw [doubleMark_over]
    simp only [rim, Linked]
    generalize (L.getD c true == t) = z
    by_cases hw : Mark.under c ∈ w <;> cases z <;> simp [hw, Runs]
    exacts [fun _ => and_comm, fun _ => and_comm.trans (and_congr_right fun _ => hs _ _)]
  · show Runs ι F p (doubleMark L t w far (Mark.under c)) q ↔ _
    rw [doubleMark_under]
    simp only [rim, Linked]
    generalize (L.getD c true == t) = z
    by_cases hw : Mark.over c ∈ w <;> cases z <;> simp [hw, Runs]
    exacts [fun _ => and_comm.trans (and_congr_right fun _ => hs _ _), fun _ => and_comm]
  · exact absurd rfl hx

/-- Values run along a copy of the word `u` exactly when they run along `u` and the values between
the marks of a copy of a passage belong to each other. -/
theorem runs_double (hι : Involutive ι) {u : List Mark} (hu : Mark.wen ∉ u) :
    Runs ι F p (u.flatMap (doubleMark L t w far)) q ↔
      Runs ι (fun x i => F (rim L t w far i x) i) p u q ∧ ∀ x ∈ u, Linked ι F L t w far x := by
  induction u generalizing p with
  | nil => simp [Runs]
  | cons x u ih =>
    rw [List.mem_cons, not_or] at hu
    simp only [List.flatMap_cons, runs_append hι, runs_doubleMark hι (Ne.symm hu.1), ih hu.2, Runs,
      List.forall_mem_cons]
    constructor
    · rintro ⟨m, ⟨h1, rfl, h2⟩, h3, h4⟩
      rw [hι] at h3
      exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨_, ⟨h1, rfl, h2⟩, by rwa [hι], h4⟩

theorem follows_bindMarks_double (hι : Involutive ι) {E₀ E₁ : End → α} {Z : Diagram Bool}
    (hZ : Mark.wen ∉ Z.marks) (cs : List Bool) :
    Follows ι F E₀ E₁ ((Z.bindMarks (doubleMark L t w far)).setChords cs) ↔
      Follows ι (fun x i => F (rim L t w far i x) i) E₀ E₁ Z ∧
        ∀ x ∈ Z.marks, Linked ι F L t w far x := by
  have h : ∀ u ∈ Z.words, Mark.wen ∉ u := fun u hu h => hZ (mem_marks_of_mem_words hu h)
  have h0 : ∀ s ∈ Z.strands, Mark.wen ∉ s.2.1 := fun s hs =>
    h _ (List.mem_append_left _ (List.mem_map_of_mem hs))
  have h1 : ∀ u ∈ Z.loops, Mark.wen ∉ u := fun u hu => h _ (List.mem_append_right _ hu)
  have e : Follows ι F E₀ E₁ ((Z.bindMarks (doubleMark L t w far)).setChords cs) ↔
      (∀ s ∈ Z.strands, Runs ι F (E₀ s.1) (s.2.1.flatMap (doubleMark L t w far)) (E₁ s.2.2)) ∧
        ∀ u ∈ Z.loops, ∃ p, Runs ι F p (u.flatMap (doubleMark L t w far)) (ι p) :=
    and_congr List.forall_mem_map List.forall_mem_map
  rw [e, forall₂_congr fun s hs => runs_double hι (h0 s hs),
    forall₂_congr fun u hu => exists_congr fun p => runs_double hι (h1 u hu)]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨⟨fun s hs => (h2 s hs).1, fun u hu => (h3 u hu).imp fun _ h => h.1⟩, fun x hx => ?_⟩
    rcases mem_marks.1 hx with ⟨s, hs, hx⟩ | ⟨u, hu, hx⟩
    · exact (h2 s hs).2 x hx
    · exact (h3 u hu).elim fun _ h => h.2 x hx
  · rintro ⟨h2, h3⟩
    exact ⟨fun s hs => ⟨h2.1 s hs, fun x hx => h3 x (mem_marks.2 (Or.inl ⟨s, hs, hx⟩))⟩, fun u hu =>
      (h2.2 u hu).imp fun _ h => ⟨h, fun x hx => h3 x (mem_marks.2 (Or.inr ⟨u, hu, hx⟩))⟩⟩

/-- The diagram `d` with the edge from the leg `0` of `v` to the leg `0` of `v'` unzipped, in which
the copies of a crossing still have the numbers `copyNo`. -/
def unzipped (v v' : ℕ) (d : Diagram Bool) : Diagram Bool :=
  unzipWith v v'
    ((edgeWord v d).flatMap (doubleMark d.chords (d.vertices.getD v true) (edgeWord v d)
      (d.vertices.getD v true)))
    ((edgeWord v d).flatMap (doubleMark d.chords (d.vertices.getD v true) (edgeWord v d)
      !(d.vertices.getD v true)))
    ((d.bindMarks (doubleMark d.chords (d.vertices.getD v true) (edgeWord v d) false)).setChords
      (d.chords ++ d.chords ++ d.chords ++ d.chords))

theorem unzipFrom_eq (h : UnzipAt v v' d) (hd : d.HasSkeleton) :
    unzipFrom v d = compact (unzipped v v' d) := by
  obtain ⟨w, hs, rfl⟩ := h.exists_word hd
  unfold unzipFrom
  rw [hs]
  dsimp only
  rw [if_pos ⟨rfl, h.1⟩]
  unfold unzipped doubleEdge
  cases d.vertices.getD v true <;> rfl

theorem unzipAt_reword (h : UnzipAt v v' d) (φ : List Mark → List Mark) (cs : List Bool) :
    UnzipAt v v' (d.reword φ cs) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  exact ⟨⟨h1, h2, by rwa [isOut_reword], by rwa [isOut_reword], by rwa
    [strandFrom_reword, Option.isSome_map],
    by rwa [strandFrom_reword, Option.isSome_map]⟩, by simpa [Function.comp_def] using h7⟩

/-- Values follow the diagram in which an edge is unzipped exactly when they follow the two copies
of the edge and the rest of the diagram, for suitable values at the ends of the edges next to the
edge, and the values between the marks of a copy of a passage belong to each other. -/
theorem follows_unzipped (hι : Involutive ι) (h : UnzipAt v v' d) (hd : IsPlain d) :
    Follows ι F E E (unzipped v v' d) ↔ ∃ K : End → α,
      (∀ e ∉ edgeLegs v v', K e = E (e.map id (shiftDown [v, v']) id)) ∧
      (∀ b : Bool, Runs ι (fun x i => F (rim d.chords (d.vertices.getD v true) (edgeWord v d)
        (d.vertices.getD v true == b) i x) i)
          (ι (K (End.leg v (if b then 1 else 2)))) (edgeWord v d)
          (ι (K (End.leg v' (if b then 2 else 1))))) ∧
      Follows ι (fun x i => F (rim d.chords (d.vertices.getD v true) (edgeWord v d) false i x) i)
        K K
        (edgeRest v d) ∧
      (∀ b : Bool, ∀ x ∈ edgeWord v d, Linked ι F d.chords (d.vertices.getD v true)
        (edgeWord v d) b x) ∧
      ∀ x ∈ (edgeRest v d).marks,
        Linked ι F d.chords (d.vertices.getD v true) (edgeWord v d) false x := by
  obtain ⟨w, hs, hw⟩ := h.exists_word hd.valid.1
  have hsm := List.mem_of_find?_eq_some hs
  have hR : edgeRest v d = d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0)) := by
    unfold edgeRest
    rw [hs]
  have hmw : ∀ x ∈ w, x ∈ d.marks := fun x hx => mem_marks.2 (Or.inl ⟨_, hsm, hx⟩)
  have hmR : ∀ x ∈ (edgeRest v d).marks, x ∈ d.marks := fun x hx => by
    rw [hR] at hx
    exact mem_marks.2 ((mem_marks.1 hx).imp_left
      fun ⟨s, hs, hx⟩ => ⟨s, List.mem_of_mem_erase hs, hx⟩)
  rw [hw]
  unfold unzipped
  rw [hw]
  set L := d.chords
  set t := d.vertices.getD v true
  set dd := (d.bindMarks (doubleMark L t w false)).setChords (L ++ L ++ L ++ L)
  have hdd : dd = d.reword (fun u => u.flatMap (doubleMark L t w false)) (L ++ L ++ L ++ L) := rfl
  have hwd : edgeWord v dd = w.flatMap (doubleMark L t w false) := by
    rw [hdd, edgeWord_reword rfl, hw]
  have hRd : edgeRest v dd = ((edgeRest v d).bindMarks (doubleMark L t w false)).setChords
      (L ++ L ++ L ++ L) := edgeRest_reword _ _ _ _
  have hww : Mark.wen ∉ w := fun h => hd.wen (hmw _ h)
  rw [follows_unzipWith hι (hdd ▸ unzipAt_reword h _ _) ?_ ?_]
  · refine exists_congr fun K => and_congr_right fun _ => ?_
    rw [hRd, follows_bindMarks_double hι fun h => hd.wen (hmR _ h), runs_double hι hww,
      runs_double hι hww, Bool.forall_bool, Bool.forall_bool]
    have hL : ∀ (P : Bool → Prop) (t : Bool), (P t ∧ P !t) ↔ P false ∧ P true := fun P t => by
      cases t <;> simp [and_comm]
    rw [← hL (fun b => ∀ x ∈ w, Linked ι F L t w b x) t]
    simp only [beq_false, beq_true, if_true, Bool.false_eq_true, if_false]
    tauto
  · show dd.strandEnds.Perm dd.skeletonEnds
    rw [hdd, strandEnds_reword]
    exact hd.valid.1
  · rw [hwd, List.mem_flatMap]
    rintro ⟨x, hx, h⟩
    rcases x with (c | c) | ⟨⟩
    · obtain ⟨b, -, h⟩ := mem_doubleMark_over.1 h
      exact over_ne_wen _ h.symm
    · obtain ⟨b, -, h⟩ := mem_doubleMark_under.1 h
      exact under_ne_wen _ h.symm
    · exact hww hx

theorem marks_unzipped (h : UnzipAt v v' d) (hd : d.HasSkeleton) : (unzipped v v' d).marks.Perm
    ((edgeWord v d).flatMap (doubleMark d.chords (d.vertices.getD v true) (edgeWord v d) true) ++
      d.marks.flatMap (doubleMark d.chords (d.vertices.getD v true) (edgeWord v d) false)) := by
  obtain ⟨w, hs, rfl⟩ := h.exists_word hd
  unfold unzipped
  set w := edgeWord v d
  set t := d.vertices.getD v true
  set dd := (d.bindMarks (doubleMark d.chords t w false)).setChords
    (d.chords ++ d.chords ++ d.chords ++ d.chords)
  have hs' : dd.strandFrom (End.leg v 0) =
      some (End.leg v 0, w.flatMap (doubleMark d.chords t w false), End.leg v' 0) :=
    (strandFrom_reword (fun u => u.flatMap (doubleMark d.chords t w false)) _ d _).trans
      (by rw [hs]; rfl)
  have hm : dd.marks = d.marks.flatMap (doubleMark d.chords t w false) := marks_bindMarks _ d
  have key : ∀ (f : Bool → List Mark) (b : Bool) (D : List Mark),
      (f b ++ f (!b) ++ D).Perm (f true ++ D ++ f false) := fun f b D => by
    rw [List.perm_iff_count]
    intro x
    cases b <;> simp only [List.count_append, Bool.not_true, Bool.not_false] <;> omega
  have hp := marks_unzipWith_perm hs' v' (w.flatMap (doubleMark d.chords t w t))
    (w.flatMap (doubleMark d.chords t w !t))
  rw [← hm]
  exact (List.perm_append_right_iff _).1
    (hp.trans (key (fun b => w.flatMap (doubleMark d.chords t w b)) t _))

/-- The copies of the crossing `c`: the over strand has two copies when it is on the edge, and so
has the under strand. -/
theorem mem_names_unzipped (h : UnzipAt v v' d) (hd : IsPlain d) {k : ℕ} : k ∈
    names (unzipped v v' d) ↔
    ∃ c < d.chords.length, ∃ a ≤ (decide (Mark.over c ∈ edgeWord v d)).toNat,
      ∃ b ≤ (decide (Mark.under c ∈ edgeWord v d)).toNat, k = copyNo d.chords.length a b c := by
  obtain ⟨w, hs, hw⟩ := h.exists_word hd.valid.1
  have hmw : ∀ x ∈ edgeWord v d, x ∈ d.marks := fun x hx =>
    mem_marks.2 (Or.inl ⟨_, List.mem_of_find?_eq_some hs, hw ▸ hx⟩)
  have hm : ∀ x, x ∈ (unzipped v v' d).marks ↔ ∃ far : Bool, ∃ y ∈ d.marks,
      (far = true → y ∈ edgeWord v d) ∧
        x ∈ doubleMark d.chords (d.vertices.getD v true) (edgeWord v d) far y := fun x => by
    rw [(marks_unzipped h hd.valid.1).mem_iff, List.mem_append, List.mem_flatMap,
      List.mem_flatMap, or_comm, Bool.exists_bool]
    refine or_congr (exists_congr fun y => by simp) (exists_congr fun y => ?_)
    exact ⟨fun ⟨h1, h2⟩ => ⟨hmw y h1, fun _ => h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1 rfl, h2⟩⟩
  have hfar : ∀ (far : Bool) (P : Prop) [Decidable P], (far = true → P) ↔
      far.toNat ≤ (decide P).toNat :=
    fun far P _ => by by_cases hP : P <;> cases far <;> simp [hP]
  constructor
  · rintro (hk | hk) <;> obtain ⟨far, y, hy, hf, hx⟩ := (hm _).1 hk <;> rcases y with (c | c) | ⟨⟩
    · obtain ⟨b, hb, e⟩ := mem_doubleMark_over.1 hx
      exact ⟨c, hd.valid.chord_lt hy rfl, _, (hfar _ _).1 hf, b, hb, over_inj e⟩
    · obtain ⟨b, hb, e⟩ := mem_doubleMark_under.1 hx
      exact absurd e (over_ne _ _)
    · exact absurd (List.mem_singleton.1 hx) (over_ne_wen _)
    · obtain ⟨b, hb, e⟩ := mem_doubleMark_over.1 hx
      exact absurd e.symm (over_ne _ _)
    · obtain ⟨a, ha, e⟩ := mem_doubleMark_under.1 hx
      exact ⟨c, hd.valid.chord_lt hy rfl, a, ha, _, (hfar _ _).1 hf, under_inj e⟩
    · exact absurd (List.mem_singleton.1 hx) (under_ne_wen _)
  · rintro ⟨c, hc, a, ha, b, hb, rfl⟩
    obtain ⟨far, rfl⟩ : ∃ far : Bool, a = far.toNat := by
      have : a ≤ 1 := ha.trans (Bool.toNat_le _)
      interval_cases a
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    exact Or.inl ((hm _).2 ⟨far, _, (hd.mem_marks hc).1, (hfar _ _).2 ha,
      mem_doubleMark_over.2 ⟨b, hb, rfl⟩⟩)

theorem sgn_unzipped {a b c : ℕ} (hc : c < d.chords.length) (ha : a ≤ 1) (hb : b ≤ 1) :
    sgn (unzipped v v' d) (copyNo d.chords.length a b c) = sgn d c := by
  have key : ∀ (L L' : List Bool) (k : ℕ), (L ++ L').getD (k + L.length) true = L'.getD k true :=
    fun L L' k => by simp [List.getElem?_append]
  have h0 : ∀ L', (d.chords ++ L').getD c true = d.chords.getD c true := fun L' =>
    List.getD_append _ _ _ _ hc
  unfold sgn unzipped
  rw [chords_unzipWith]
  show (d.chords ++ d.chords ++ d.chords ++ d.chords).getD (c + a * d.chords.length +
    b * (2 * d.chords.length)) true = _
  simp only [List.append_assoc, two_mul, mul_add, ← add_assoc]
  interval_cases a <;> interval_cases b <;>
    simp only [zero_mul, one_mul, add_zero, key, h0]

/-- The heights along a copy of a strand. -/
theorem Runs.half {G : Mark → Bool → ℚ × ℚ} {f : Mark → Bool → ℚ} {p q : ℚ × ℚ} {x y : ℚ} (l : Bool)
    {u : List Mark} (h : Runs sideRule.opp G p u q) (hf : Runs flowRule.opp f x u y) :
    Runs sideRule.opp (fun m i => half l i (G m i) (f m i)) (half l true p x)
      u (half l false q y) := by
  have key : ∀ (p : ℚ × ℚ) (x : ℚ), SKTG.half l false p.swap (-x) = (SKTG.half l true p x).swap :=
    fun p x => by cases l <;> simp [SKTG.half, sub_eq_add_neg]
  induction u generalizing p x with
  | nil =>
    obtain rfl : q = p.swap := h
    obtain rfl : y = -x := hf
    exact key p x
  | cons m u ih =>
    refine ⟨?_, ih h.2 hf.2⟩
    show SKTG.half l false (G m false) (f m false) = _
    rw [h.1, hf.1]
    exact key p x

theorem Runs.add {f g : Mark → Bool → ℚ} {x x' y y' : ℚ} {u : List Mark}
    (h : Runs flowRule.opp f x u y) (h' : Runs flowRule.opp g x' u y') :
    Runs flowRule.opp (fun m i => f m i + g m i) (x + x') u (y + y') := by
  induction u generalizing x x' with
  | nil =>
    obtain rfl : y = -x := h
    obtain rfl : y' = -x' := h'
    exact (neg_add _ _).symm
  | cons m u ih =>
    refine ⟨?_, ih h.2 h'.2⟩
    show f m false + g m false = -(x + x')
    rw [h.1, h'.1]
    exact (neg_add _ _).symm

theorem follows_iff_edgeRest {s : Strand} (hs : d.strandFrom (End.leg v 0) = some s)
    : Follows ι F E E d ↔
    Runs ι F (E s.1) s.2.1 (E s.2.2) ∧ Follows ι F E E (edgeRest v d) := by
  have hR : edgeRest v d = d.setStrands (d.strands.erase s) := by
    unfold edgeRest
    rw [hs]
  have hp := List.perm_cons_erase (List.mem_of_find?_eq_some hs)
  rw [hR]
  exact (and_congr_left' ((forall_congr' fun x => imp_congr_left (hp.mem_iff)).trans
    List.forall_mem_cons)).trans and_assoc

theorem ends_vertices_unzipped (h : UnzipAt v v' d) : (unzipped v v' d).ends = d.ends ∧
    (unzipped v v' d).vertices = (d.vertices.eraseIdx (max v v')).eraseIdx (min v v') := by
  have e := fun a b => unzipWith_eq (unzipAt_reword h (fun u => u.flatMap (doubleMark d.chords
    (d.vertices.getD v true) (edgeWord v d) false))
      (d.chords ++ d.chords ++ d.chords ++ d.chords)).isSome
      v' a b
  exact ⟨(congrArg Diagram.ends (e _ _)).trans rfl, (congrArg Diagram.vertices (e _ _)).trans rfl⟩

/-- The vertices that remain. -/
theorem lt_vertices_unzipped (h : UnzipAt v v' d) (hv : v < d.vertices.length)
    (hv' : v' < d.vertices.length) {k : ℕ} : k < (unzipped v v' d).vertices.length ↔
      ∃ x < d.vertices.length, x ≠ v ∧ x ≠ v' ∧ shiftDown [v, v'] x = k := by
  have hl : (unzipped v v' d).vertices.length = d.vertices.length - 2 := by
    rw [(ends_vertices_unzipped h).2, List.length_eraseIdx, List.length_eraseIdx]
    have := h.1.1
    split_ifs <;> omega
  rw [hl, ← List.mem_range, ← (map_shiftDown_pair_perm hv hv' h.1.1).mem_iff, List.mem_map]
  refine exists_congr fun x => ?_
  rw [mem_erase_erase_range]
  tauto

theorem IsDiagram.compact_unzipped (hd : IsDiagram d) (h : UnzipAt v v' d)
    (he : IsPlain (compact (unzipped v v' d))) : IsDiagram (compact (unzipped v v' d)) := by
  have hp := hd.isPlain
  have hn := fun k => mem_names_unzipped h hp (k := k)
  have hlt : ∀ k ∈ names (unzipped v v' d), k < (unzipped v v' d).chords.length := fun k hk => by
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := (hn k).1 hk
    have ha := ha.trans (Bool.toNat_le _)
    have hb := hb.trans (Bool.toNat_le _)
    unfold unzipped copyNo
    rw [chords_unzipWith]
    show _ < (d.chords ++ d.chords ++ d.chords ++ d.chords).length
    simp only [List.length_append]
    interval_cases a <;> interval_cases b <;> omega
  obtain ⟨f, hf⟩ := numbers_compact hlt he.valid
  refine hf.isDiagram he fun F E hF hc hv => ?_
  obtain ⟨K, hK, hr, hR, hl, hl'⟩ := (follows_unzipped neg_involutive h hp).1 hF
  obtain ⟨w, hs, hw⟩ := h.exists_word hp.valid.1
  have hsm := List.mem_of_find?_eq_some hs
  have hww : Mark.wen ∉ edgeWord v d := fun hx => hp.wen (mem_marks.2 (Or.inl ⟨_, hsm, hw ▸ hx⟩))
  have hZ := h.edgeCut hp.valid.1 hww
  rw [hw] at hr hR hl hl' hn
  have hm : d.marks.Perm (w ++ (edgeRest v d).marks) := by
    unfold edgeRest
    rw [hs]
    exact marksOf_perm (List.perm_cons_erase (List.mem_of_find?_eq_some hs)) d.loops
  have hnd : (w ++ (edgeRest v d).marks).Nodup :=
    hm.nodup_iff.1 (hp.marks_perm.nodup_iff.2 (nodup_allMarks _))
  have hcw : ∀ x ∈ (edgeRest v d).marks, x ∉ w := fun x hx hx' =>
    (List.disjoint_of_nodup_append hnd) hx' hx
  set L := d.chords
  set t := d.vertices.getD v true
  have hlink : ∀ x ∈ d.marks, ∀ far : Bool, (far = true → x ∈ w) →
      Linked flowRule.opp F L t w far x := by
    intro x hx far hf
    rcases List.mem_append.1 (hm.subset hx) with hx | hx
    · exact hl far x hx
    · cases far
      · exact hl' x hx
      · exact absurd (hf rfl) (hcw x hx)
  have hlen : ∀ {x}, End.leg x 0 ∈ d.strandEnds → x < d.vertices.length := fun he =>
    lt_of_leg_mem_skeletonEnds (hp.valid.1.subset he)
  have hvlt : v < d.vertices.length :=
    hlen (mem_strandEnds_of_mem_starts (List.mem_map.2 ⟨_, hsm, rfl⟩))
  have hvlt' : v' < d.vertices.length :=
    hlen (mem_strandEnds_of_mem_stops (List.mem_map.2 ⟨_, hsm, rfl⟩))
  -- the flow through the copies of a crossing
  let mo : ℕ → Bool := fun c => decide (Mark.over c ∈ w)
  let mu : ℕ → Bool := fun c => decide (Mark.under c ∈ w)
  let o : ℕ → ℕ → ℕ → Bool → ℚ := fun c a b => F (Mark.over (copyNo L.length a b c))
  let u : ℕ → ℕ → ℕ → Bool → ℚ := fun c a b => F (Mark.under (copyNo L.length a b c))
  have hfar : ∀ {m : Bool} {a : ℕ}, a < m.toNat + 1 → ∃ far : Bool, a = far.toNat ∧
      (far = true → m = true) :=
    fun {m a} ha => by
      cases m
      · exact ⟨false, by simpa using ha, by simp⟩
      · have : a < 2 := ha
        interval_cases a
        exacts [⟨false, rfl, by simp⟩, ⟨true, rfl, by simp⟩]
  have hlast : ∀ {m : Bool} {a : ℕ}, a < m.toNat → m = true ∧ a = 0 := fun {m a} ha => by
    cases m <;> simp at ha ⊢
    exact ha
  have h1 : ∀ c < L.length, ∀ a < (mo c).toNat + 1, ∀ b < (mu c).toNat + 1,
      flowRule.crossing (sgn d c) (o c a b) (u c a b) := fun c hc' a ha b hb => by
    have := hc _ ((hn _).2 ⟨c, hc', a, Nat.le_of_lt_succ ha, b, Nat.le_of_lt_succ hb, rfl⟩)
    rwa [sgn_unzipped hc' ((Nat.le_of_lt_succ ha).trans (Bool.toNat_le _))
      ((Nat.le_of_lt_succ hb).trans (Bool.toNat_le _))] at this
  have h2 : ∀ c < L.length, ∀ a < (mo c).toNat + 1, ∀ b < (mu c).toNat,
      o c a (b + 1) (sgn d c == t) = -o c a b !(sgn d c == t) := fun c hc' a ha b hb => by
    obtain ⟨far, rfl, hf⟩ := hfar ha
    obtain ⟨hb', rfl⟩ := hlast hb
    exact hlink _ (hp.mem_marks hc').1 far (fun e => of_decide_eq_true (hf e))
      (of_decide_eq_true hb')
  have h3 : ∀ c < L.length, ∀ b < (mu c).toNat + 1, ∀ a < (mo c).toNat,
      u c (a + 1) b (!(sgn d c == t)) = -u c a b (sgn d c == t) := fun c hc' b hb a ha => by
    obtain ⟨far, rfl, hf⟩ := hfar hb
    obtain ⟨ha', rfl⟩ := hlast ha
    exact hlink _ (hp.mem_marks hc').2 far (fun e => of_decide_eq_true (hf e))
      (of_decide_eq_true ha')
  -- the flow on the diagram before
  let Fd : Mark → Bool → ℚ := fun x i =>
    if x ∈ w then F (rim L t w false i x) i + F (rim L t w true i x) i
    else F (rim L t w false i x) i
  let Ed : End → ℚ := fun e => if e = End.leg v 0 then -K (End.leg v 1) + -K (End.leg v 2) else
    if e = End.leg v' 0 then -K (End.leg v' 2) + -K (End.leg v' 1) else K e
  have hEv : Ed (End.leg v 0) = -K (End.leg v 1) + -K (End.leg v 2) := if_pos rfl
  have hEv' : Ed (End.leg v' 0) = -K (End.leg v' 2) + -K (End.leg v' 1) :=
    (if_neg (by simp [leg_inj, h.1.1.symm])).trans (if_pos rfl)
  have hE : ∀ e, e ≠ End.leg v 0 → e ≠ End.leg v' 0 → Ed e = K e := fun e h h' =>
    (if_neg h).trans (if_neg h')
  have h4 : ∀ c i, Fd (Mark.over c) i = ∑ a ∈ Finset.range ((mo c).toNat + 1),
      o c a (if i = (sgn d c == t) then 0 else (mu c).toNat) i := fun c i => by
    by_cases hc : Mark.over c ∈ w <;> simp [Fd, mo, mu, o, hc, Finset.sum_range_succ, rim, sgn, L]
  have h5 : ∀ c i, Fd (Mark.under c) i = ∑ b ∈ Finset.range ((mu c).toNat + 1),
      u c (if i = (sgn d c == t) then (mo c).toNat else 0) b i := fun c i => by
    by_cases hc : Mark.under c ∈ w <;> simp [Fd, mo, mu, u, hc, Finset.sum_range_succ, rim, sgn, L]
  have h12 : ∀ x, Ed (End.leg x 1) = K (End.leg x 1) ∧
    Ed (End.leg x 2) = K (End.leg x 2) := fun x =>
    ⟨hE _ (by simp [leg_inj]) (by simp [leg_inj]), hE _ (by simp [leg_inj]) (by simp [leg_inj])⟩
  have hO : Obeys flowRule Fd Ed d := by
    refine ⟨(follows_iff_edgeRest hs).2 ⟨?_, ?_⟩, fun c hc' => ?_, fun x hx => ?_⟩
    · show Runs _ Fd (Ed (End.leg v 0)) w (Ed (End.leg v' 0))
      rw [hEv, hEv']
      refine (runs_congr fun x hx => funext fun i => ?_).1 ((hr true).add (hr false))
      rcases Bool.eq_false_or_eq_true t with ht | ht <;> simp [Fd, hx, ht, add_comm]
    · refine (follows_congr (fun x hx => funext fun i => ?_) (fun e he => ?_) fun e he => ?_).1 hR
      · simp [Fd, hcw x hx]
      · exact (hE e (fun h => hZ.2.2.2.2.2.2.2.2.1 (h ▸ he))
          fun h => hZ.2.2.2.2.2.2.2.2.2.2.1 (h ▸ he)).symm
      · exact (hE e (fun h => hZ.2.2.2.2.2.2.2.2.2.1 (h ▸ he))
          fun h => hZ.2.2.2.2.2.2.2.2.2.2.2 (h ▸ he)).symm
    · have := flowRule_of_copies t (mo c) (mu c) (h1 c hc') (h2 c hc') (h3 c hc')
      rwa [← funext (h4 c), ← funext (h5 c)] at this
    · show Ed (End.leg x 0) + Ed (End.leg x 1) + Ed (End.leg x 2) = 0
      rw [(h12 x).1, (h12 x).2]
      by_cases hxv : x = v
      · rw [hxv, hEv]
        ring
      · by_cases hxv' : x = v'
        · rw [hxv', hEv']
          ring
        · rw [hE _ (by simp [leg_inj, hxv]) (by simp [leg_inj, hxv'])]
          have hx' : ∀ l, K (End.leg x l) = E (End.leg (shiftDown [v, v'] x) l) := fun l =>
            hK _ (by simp [edgeLegs_eq, leg_inj, hxv, hxv'])
          rw [hx', hx', hx']
          exact hv _ ((lt_vertices_unzipped h hvlt hvlt').2 ⟨x, hx, hxv, hxv', rfl⟩)
  obtain ⟨G, J, hG⟩ := (planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends).1
    hd.2.2.2.2 Fd Ed hO
  -- the heights around the copies of the crossings
  have hcop := fun c (hc' : c < L.length) =>
    exists_copies t (mo c) (mu c) (hG.crossing c hc') (h1 c hc')
    (h2 c hc') (h3 c hc') (fun i => (h4 c i).symm.trans (hG.mark c hc' i).1.symm)
    (fun i => (h5 c i).symm.trans (hG.mark c hc' i).2.symm)
  choose! HO HU hH hlo hlu hHO hHU using hcop
  obtain ⟨H, hO', hU'⟩ : ∃ H : Mark → Bool → ℚ × ℚ,
      (∀ c < L.length, ∀ a ≤ 1, ∀ b ≤ 1, H (Mark.over (copyNo L.length a b c)) = HO c a b) ∧
        ∀ c < L.length, ∀ a ≤ 1, ∀ b ≤ 1, H (Mark.under (copyNo L.length a b c)) = HU c a b :=
    ⟨Sum.elim (Sum.elim (fun k => HO (k % L.length) (k / L.length % 2) (k / L.length / 2))
      fun k => HU (k % L.length) (k / L.length % 2) (k / L.length / 2)) fun _ _ => 0,
        fun c hc a ha b hb => copyNo_inv hc ha (HO := HO), fun c hc a ha b hb =>
          copyNo_inv hc ha (HO := HU)⟩
  obtain ⟨back, hback⟩ : ∃ back : End → End, ∀ e, (∀ l, e ≠ End.leg v l ∧ e ≠ End.leg v' l) →
      back (e.map id (shiftDown [v, v']) id) = e :=
    haveI : Nonempty End := ⟨End.tangle 0⟩
    ⟨Function.invFunOn (End.map id (shiftDown [v, v']) id)
      {e | ∀ l, e ≠ End.leg v l ∧ e ≠ End.leg v' l}, fun e he => Set.InjOn.leftInvOn_invFunOn
        (fun e he e' he' hee => map_shiftDown_pair_inj h.1.1 he he' hee) he⟩
  have hcopy : ∀ x ∈ d.marks, ∀ far : Bool, (far = true → x ∈ w) → ∀ i, H (rim L t w far i x) i =
      if x ∈ w then half (far == t) i (G x i) (F (rim L t w far i x) i) else G x i := by
    intro x hx far hf i
    have hle : ∀ {P : Prop} [Decidable P] {Q : Prop} [Decidable Q],
        (if Q then 0 else (decide P).toNat) ≤ 1 ∧ (if Q then (decide P).toNat else 0) ≤ 1 := by
      intro P _ Q _
      have := Bool.toNat_le (decide P)
      constructor <;> split_ifs <;> omega
    have hfm : ∀ {P : Prop} [Decidable P], (far = true → P) → far.toNat < (decide P).toNat + 1 := by
      intro P _ hP
      cases far
      · simp
      · simp [hP rfl]
    rcases x with (c | c) | ⟨⟩
    · have hc' := hp.valid.chord_lt hx rfl
      refine (congrFun (hO' c hc' _ (Bool.toNat_le _) _ hle.1) i).trans
        ((hHO c hc' far i (hfm hf)).trans ?_)
      by_cases hx' : Mark.over c ∈ w
      · exact (if_pos (decide_eq_true hx')).trans (if_pos hx').symm
      · exact (if_neg fun e => hx' (of_decide_eq_true e)).trans (if_neg hx').symm
    · have hc' := hp.valid.chord_lt hx rfl
      refine (congrFun (hU' c hc' _ hle.2 _ (Bool.toNat_le _)) i).trans
        ((hHU c hc' far i (hfm hf)).trans ?_)
      by_cases hx' : Mark.under c ∈ w
      · exact (if_pos (decide_eq_true hx')).trans (if_pos hx').symm
      · exact (if_neg fun e => hx' (of_decide_eq_true e)).trans (if_neg hx').symm
    · exact absurd hx hp.wen
  have hlinkH : ∀ x ∈ d.marks, ∀ far : Bool, Linked Prod.swap H L t w far x := by
    intro x hx far
    rcases x with (c | c) | ⟨⟩
    · have hc' := hp.valid.chord_lt hx rfl
      intro _
      rw [hO' c hc' _ (Bool.toNat_le _) _ le_rfl, hO' c hc' _ (Bool.toNat_le _) _ zero_le_one]
      exact hlo c hc' far.toNat 0
    · have hc' := hp.valid.chord_lt hx rfl
      intro _
      rw [hU' c hc' _ le_rfl _ (Bool.toNat_le _), hU' c hc' _ zero_le_one _ (Bool.toNat_le _)]
      exact hlu c hc' 0 far.toNat
    · trivial
  have hJ : ∀ e, e ∈ (edgeRest v d).starts ∨ e ∈ (edgeRest v d).stops →
    J e = if e ∈ edgeLegs v v' then J e
      else J (back (e.map id (shiftDown [v, v']) id)) := fun e he => by
    by_cases h : e ∈ edgeLegs v v'
    · rw [if_pos h]
    · rw [if_neg h, hback e (hZ.ne_leg he h)]
  have hne : ∀ i x l, End.tangle i ≠ End.leg x l := fun _ _ _ => Sum.inl_ne_inr
  have hbt : ∀ i, back (End.tangle i) = End.tangle i := fun i =>
    hback (End.tangle i) fun l => ⟨hne i v l, hne i v' l⟩
  refine ⟨H, fun e => J (back e),
    (follows_unzipped Prod.swap_swap h hp).2 ⟨fun e => if e ∈ edgeLegs v v'
    then J e else J (back (e.map id (shiftDown [v, v']) id)), fun e he =>
      if_neg he, ?_, ?_, ?_, ?_⟩,
      fun k hk => ?_, fun k hk => ?_, fun i hi => ?_, fun h2 => ?_⟩
  · intro b
    rw [hw]
    have hrun := Runs.half b ((follows_iff_edgeRest hs).1 hG.follows).1 (hr b)
    have e1 : half b true (J (End.leg v 0)) (-K (End.leg v (if b then 1 else 2))) =
        (J (End.leg v (if b then 1 else 2))).swap := by
      obtain ⟨g1, g2, g3⟩ := hG.vertex v hvlt
      have g4 := hG.leg v hvlt 1
      have g5 := hG.leg v hvlt 2
      rw [(h12 v).1] at g4
      rw [(h12 v).2] at g5
      cases b <;> refine Prod.ext ?_ ?_ <;> simp [half] <;> linarith
    have e2 : half b false (J (End.leg v' 0)) (-K (End.leg v' (if b then 2 else 1))) =
        (J (End.leg v' (if b then 2 else 1))).swap := by
      obtain ⟨g1, g2, g3⟩ := hG.vertex v' hvlt'
      have g4 := hG.leg v' hvlt' 1
      have g5 := hG.leg v' hvlt' 2
      rw [(h12 v').1] at g4
      rw [(h12 v').2] at g5
      cases b <;> refine Prod.ext ?_ ?_ <;> simp [half] <;> linarith
    have e3 : ∀ x, ∀ l : Leg, l ≠ 0 → x = v ∨ x = v' → End.leg x l ∈ edgeLegs v v' := by
      intro x l hl hx
      have hl' : l = 1 ∨ l = 2 := by
        revert l
        decide
      rcases hl' with rfl | rfl <;> rcases hx with rfl | rfl <;> simp [edgeLegs_eq]
    simp only
    rw [if_pos (e3 v _ (by cases b <;> decide) (Or.inl rfl)),
      if_pos (e3 v' _ (by cases b <;> decide) (Or.inr rfl)), ← e1, ← e2]
    refine (runs_congr fun x hx => funext fun i => ?_).1 hrun
    have := hcopy x (hm.symm.subset (List.mem_append_left _ hx)) (t == b) (fun _ => hx) i
    rw [if_pos hx, show ((t == b) == t) = b by cases t <;> cases b <;> rfl] at this
    exact this.symm
  · rw [hw]
    refine (follows_congr (fun x hx => funext fun i => ?_) (fun e he => ?_) fun e he => ?_).1
      ((follows_iff_edgeRest hs).1 hG.follows).2
    · have := hcopy x (hm.symm.subset (List.mem_append_right _ hx)) false (by simp) i
      rw [if_neg (hcw x hx)] at this
      exact this.symm
    · exact hJ e (Or.inl he)
    · exact hJ e (Or.inr he)
  · rw [hw]
    exact fun b x hx => hlinkH x (hm.symm.subset (List.mem_append_left _ hx)) b
  · rw [hw]
    exact fun x hx => hlinkH x (hm.symm.subset (List.mem_append_right _ hx)) false
  · obtain ⟨c, hc', a, ha, b, hb, rfl⟩ := (hn _).1 hk
    have ha' := ha.trans (Bool.toNat_le _)
    have hb' := hb.trans (Bool.toNat_le _)
    rw [sgn_unzipped hc' ha' hb', hO' c hc' a ha' b hb', hU' c hc' a ha' b hb']
    exact hH c hc' a (Nat.lt_succ_of_le ha) b (Nat.lt_succ_of_le hb)
  · obtain ⟨x, hx, hxv, hxv', rfl⟩ := (lt_vertices_unzipped h hvlt hvlt').1 hk
    have hb : ∀ l, back (End.leg (shiftDown [v, v'] x) l) = End.leg x l := fun l =>
      hback (End.leg x l) (by simp [leg_inj, hxv, hxv'])
    simp only [hb]
    exact ⟨hG.vertex x hx, fun l => (hG.leg x hx l).trans ((hE _ (by simp [leg_inj, hxv])
      (by simp [leg_inj, hxv'])).trans (hK _ (by simp [edgeLegs_eq, leg_inj, hxv, hxv'])))⟩
  · rw [(ends_vertices_unzipped h).1] at hi
    show (J (back (End.tangle i))).1 - (J (back (End.tangle i))).2 = _
    rw [hbt, hG.tangle i hi, hE _ (hne i v 0) (hne i v' 0), hK _ (by simp [edgeLegs_eq, hne])]
    rfl
  · rw [(ends_vertices_unzipped h).1] at h2
    show J (back (End.tangle 1)) = (J (back (End.tangle 0))).swap
    rw [hbt, hbt, hG.ends h2]

/-- **An unzip keeps the planar diagrams.** -/
theorem IsDiagram.unzipFrom (hd : IsDiagram d) (v : ℕ) : IsDiagram (unzipFrom v d) := by
  by_cases h : ∃ v', UnzipAt v v' d
  · obtain ⟨v', h⟩ := h
    have hp := hd.isPlain.gaussUnary (Sum.inr (End.leg v 0))
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h.isSome
    have e : SKTG.gaussUnary (Sum.inr (End.leg v 0)) d = SKTG.unzipFrom v d := by
      show SKTG.unzip (End.leg v 0) d = _
      simp only [SKTG.unzip, if_true, hs]
    rw [e, unzipFrom_eq h hd.1.1] at hp
    rw [unzipFrom_eq h hd.1.1]
    exact hd.compact_unzipped h hp
  · have e : SKTG.unzipFrom v d = d := by
      unfold SKTG.unzipFrom
      split
      · rename_i a w v' l hs
        rw [if_neg]
        rintro ⟨rfl, hu⟩
        have ha : a = End.leg v 0 := of_decide_eq_true (List.find?_some (p := fun s : Strand =>
          decide (s.1 = End.leg v 0)) hs)
        exact h ⟨v', hu, List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, ha ▸ rfl⟩⟩
      · rfl
    rwa [e]

theorem IsDiagram.unzip (hd : IsDiagram d) (ε : End) : IsDiagram (unzip ε d) := by
  unfold SKTG.unzip
  split
  · split_ifs
    · split
      · exact hd.unzipFrom _
      · split_ifs
        exacts [hd.unzipFrom _, hd]
      · exact hd
    · exact hd
  · exact hd

end WFoamB.SKTG

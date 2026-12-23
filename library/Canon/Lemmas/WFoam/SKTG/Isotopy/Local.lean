import Canon.Lemmas.WFoam.SKTG.Isotopy.Create

/-!
# Sequences of local moves

Some isotopies between diagrams with named crossings consist of many Reidemeister moves in a small
part of the diagram. Such a part is given by the words of marks on the pieces of edges in it, and a
sequence of moves on these words is checked by computation.

## Main definitions

* `WFoamB.SKTG.LocalMove`: a Reidemeister move, given by the crossings that it involves.
* `WFoamB.SKTG.run`: the words after a sequence of moves, if all of them can be made.

## Main results

* `WFoamB.SKTG.leads_of_run`: the moves of such a sequence lead from one diagram to another.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

/-- A Reidemeister move between diagrams with named crossings. The passages through two crossings
that are next to each other on an edge come with a truth value that says whether the first one
comes first. -/
inductive LocalMove
  /-- The kink with the crossing `c` is turned over. -/
  | kink (c : ℕ) (t : Bool)
  /-- The crossings `a` and `b` disappear. -/
  | cancel (a b : ℕ) (t₁ t₂ : Bool)
  /-- The crossings `a` and `b` appear next to a piece of an edge from the crossing `q` to the
  crossing `z`, as in `WFoamB.SKTG.leads_addPair`. -/
  | create (q z a b : ℕ) (o o' i up : Bool)
  /-- The third move at the crossings `a`, `b` and `c`, as in `WFoamB.SKTG.leads_moveR3`. -/
  | triangle (a b c : ℕ) (t₁ t₂ t₃ : Bool)
  /-- The crossings `a` and `b` exchange their names. -/
  | rename (a b : ℕ)

/-- The marks `x` and `y` are next to each other in one of the words `L`, in this order for `t`
true and in the other order otherwise. -/
def Next (L : List (List Mark)) (t : Bool) (x y : Mark) : Prop :=
  ∃ u ∈ L, (if t then [x, y] else [y, x]) <:+: u

instance (L : List (List Mark)) (t : Bool) (x y : Mark) : Decidable (Next L t x y) := by
  unfold Next
  infer_instance

/-- A crossing with a passage in one of the words `L`. -/
def Occurs (L : List (List Mark)) (c : ℕ) : Prop :=
  ∃ u ∈ L, ∃ x ∈ u, Mark.chord x = some c

instance (L : List (List Mark)) (c : ℕ) : Decidable (Occurs L c) := by
  unfold Occurs
  infer_instance

namespace LocalMove

/-- The word that a mark becomes under a move; `s` are the signs of the crossings. -/
def act (s : ℕ → Bool) : LocalMove → Mark → List Mark
  | kink c _, x => [swapFun (Mark.over c) (Mark.under c) x]
  | cancel a b _ _, x => if ∀ c ∈ [a, b], x.chord ≠ some c then [x] else []
  | create q z a b o o' i up, x =>
    pairMark (pieceMark (!o) q) (pieceMark (!o') z) ((i == s q) == o) ((i == s z) == o') up a b x
  | triangle a b c _ _ _, x => [swapFun (Mark.under b) (Mark.under c)
      (swapFun (Mark.under a) (Mark.over c) (swapFun (Mark.over a) (Mark.over b) x))]
  | rename a b, x => [x.map (Equiv.swap a b)]

/-- The move can be made, and the crossings that it involves have names less than `N`. -/
def Ok (N : ℕ) (s : ℕ → Bool) (L : List (List Mark)) : LocalMove → Prop
  | kink c t => c < N ∧ Next L t (Mark.over c) (Mark.under c)
  | cancel a b t₁ t₂ => a < N ∧ b < N ∧ s a ≠ s b ∧ Next L t₁ (Mark.over a) (Mark.over b) ∧
      Next L t₂ (Mark.under a) (Mark.under b)
  | create q z a b o o' i up => q < N ∧ z < N ∧ a < N ∧ b < N ∧ q ≠ z ∧ a ≠ b ∧ ¬ Occurs L a ∧
      ¬ Occurs L b ∧ Next L i (pieceMark o q) (pieceMark o' z) ∧
      s a = ((((i == s q) == o) == ((i == s z) == o')) == up) ∧ s b = !s a
  | triangle a b c t₁ t₂ t₃ => a < N ∧ b < N ∧ c < N ∧ a ≠ c ∧ a ≠ b ∧ b ≠ c ∧
      Next L t₁ (Mark.over a) (Mark.over b) ∧ Next L t₂ (Mark.under a) (Mark.over c) ∧
      Next L t₃ (Mark.under b) (Mark.under c) ∧ (s a == s b) = (t₂ == t₃) ∧
      (s b == s c) = (t₁ == t₂)
  | rename a b => a < N ∧ b < N ∧ s a = s b

instance (N : ℕ) (s : ℕ → Bool) (L : List (List Mark)) (m : LocalMove) :
    Decidable (m.Ok N s L) := by
  cases m <;> unfold Ok <;> infer_instance

end LocalMove

/-- The words `L` after a sequence of moves, if all of them can be made. -/
def run (N : ℕ) (s : ℕ → Bool) : List LocalMove → List (List Mark) → Option (List (List Mark))
  | [], L => some L
  | m :: M, L => if m.Ok N s L then run N s M (L.map fun u => u.flatMap (m.act s)) else none

/-- The words `L` are parts of the words of the diagram `d`, and contain all the passages through
crossings with a name less than `N`. -/
structure Shows (N : ℕ) (L : List (List Mark)) (d : Diagram Bool) : Prop where
  segment : ∀ u ∈ L, Segment u d
  exists_mem : ∀ x ∈ d.marks, ∀ c < N, x.chord = some c → ∃ u ∈ L, x ∈ u

variable {N : ℕ} {s σ : ℕ → Bool} {L L' : List (List Mark)} {d : Diagram Bool} {M : List LocalMove}

theorem Shows.joins (h : Shows N L d) {t : Bool} {x y : Mark} (hn : Next L t x y) :
    Joins t x y d := by
  obtain ⟨u, hu, hi⟩ := hn
  have := (h.segment u hu).of_infix hi
  cases t
  exacts [Or.inl this, Or.inl this]

theorem Shows.notMem_names (h : Shows N L d) {c : ℕ} (hc : c < N) (ho : ¬ Occurs L c) :
    c ∉ names d := by
  have key : ∀ x ∈ d.marks, x.chord ≠ some c := fun x hx e => by
    obtain ⟨u, hu, hxu⟩ := h.exists_mem x hx c hc e
    exact ho ⟨u, hu, x, hxu, e⟩
  exact fun h => h.elim (fun h => key _ h rfl) fun h => key _ h rfl

theorem swapFun_of_ne {x y z : Mark} (h₁ : z ≠ x) (h₂ : z ≠ y) : swapFun x y z = z := by
  rw [swapFun, if_neg h₁, if_neg h₂]

theorem LocalMove.act_eq_self {m : LocalMove} (h : m.Ok N σ L) {x : Mark}
    (hx : ∀ c < N, x.chord ≠ some c) : m.act σ x = [x] := by
  have h1 : ∀ c < N, x ≠ Mark.over c ∧ x ≠ Mark.under c := fun c hc =>
    ⟨fun e => hx c hc (e ▸ rfl), fun e => hx c hc (e ▸ rfl)⟩
  have h2 : ∀ o, ∀ c < N, x ≠ pieceMark o c := fun o c hc e => hx c hc (e ▸ chord_pieceMark o c)
  cases m with
  | kink c t => exact congrArg (fun x => [x]) (swapFun_of_ne (h1 c h.1).1 (h1 c h.1).2)
  | cancel a b t₁ t₂ =>
    refine if_pos fun c hc => ?_
    rcases List.mem_pair.1 hc with rfl | rfl
    exacts [hx _ h.1, hx _ h.2.1]
  | create q z a b o o' i up =>
    exact (if_neg (h2 _ q h.1)).trans (if_neg (h2 _ z h.2.1))
  | triangle a b c t₁ t₂ t₃ =>
    obtain ⟨ha, hb, hc, -⟩ := h
    simp only [act]
    rw [swapFun_of_ne (h1 a ha).1 (h1 b hb).1, swapFun_of_ne (h1 a ha).2 (h1 c hc).1,
      swapFun_of_ne (h1 b hb).2 (h1 c hc).2]
  | rename a b =>
    refine congrArg (fun x => [x]) ?_
    rcases x with (c | c) | ⟨⟩
    · exact congrArg Mark.over (Equiv.swap_apply_of_ne_of_ne (fun e => hx a h.1 (e ▸ rfl))
        fun e => hx b h.2.1 (e ▸ rfl))
    · exact congrArg Mark.under (Equiv.swap_apply_of_ne_of_ne (fun e => hx a h.1 (e ▸ rfl))
        fun e => hx b h.2.1 (e ▸ rfl))
    · rfl

theorem without_eq_bindMarks (cs : List ℕ) (d : Diagram Bool) :
    without cs d = d.bindMarks fun x => if ∀ c ∈ cs, x.chord ≠ some c then [x] else [] := by
  refine reword_congr (fun w hw => ?_) d.chords
  clear hw
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, ← ih, List.filter_cons]
    split_ifs <;> simp_all

theorem LocalMove.leads {m : LocalMove} (h : m.Ok N σ L) (hd : Shows N L d)
    (hs : ∀ c < N, s c = σ c) : Leads s d (d.bindMarks (m.act σ)) := by
  have hsw : ∀ (x y : Mark) (d : Diagram Bool),
      d.swapMarks x y = d.bindMarks fun z => [swapFun x y z] :=
    fun x y d => ChordRel.mapMarks_eq_bindMarks _ d
  cases m with
  | kink c t =>
    have := leads_moveR1s (s := s) (hd.joins h.2)
    rwa [hsw] at this
  | cancel a b t₁ t₂ =>
    obtain ⟨ha, hb, hab, h1, h2⟩ := h
    have := leads_moveR2 (s := s) (hd.joins h1) (hd.joins h2) (by rwa [hs a ha, hs b hb])
    rwa [without_eq_bindMarks] at this
  | create q z a b o o' i up =>
    obtain ⟨hq, hz, ha, hb, hqz, hab, hoa, hob, h1, h2, h3⟩ := h
    exact leads_addPair hqz (hd.joins h1) (hd.notMem_names ha hoa) (hd.notMem_names hb hob) hab
      (by rw [hs q hq]) (by rw [hs z hz]) (by rw [hs a ha, h2]) (by rw [hs a ha, hs b hb, h3])
  | triangle a b c t₁ t₂ t₃ =>
    obtain ⟨ha, hb, hc, hac, hab, hbc, h1, h2, h3, h4, h5⟩ := h
    have := leads_moveR3 (s := s) hac hab hbc (hd.joins h1) (hd.joins h2) (hd.joins h3)
      (by rw [hs a ha, hs b hb, h4]) (by rw [hs b hb, hs c hc, h5])
    simp only [swapMarks_eq, mapMarks_mapMarks] at this
    rwa [ChordRel.mapMarks_eq_bindMarks] at this
  | rename a b =>
    intro f e hf he
    obtain ⟨f', hf'⟩ := hf.rename (g := Equiv.swap a b) (s' := s) (Equiv.injective _).injOn
      fun c _ => by
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, hs a h.1, hs b h.2.1, h.2.2]
        · rw [h2, hs a h.1, hs b h.2.1, h.2.2]
        · rfl
    rw [ChordRel.mapMarks_eq_bindMarks] at hf'
    exact ⟨f', e, hf', he, .refl _⟩

theorem Shows.act {m : LocalMove} (h : m.Ok N σ L) (hd : Shows N L d) :
    Shows N (L.map fun u => u.flatMap (m.act σ)) (d.bindMarks (m.act σ)) := by
  refine ⟨fun u hu => ?_, fun x hx c hc hxc => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact (hd.segment v hv).bindMarks _
  · rw [marks_bindMarks] at hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
    by_cases hy' : ∃ c < N, y.chord = some c
    · obtain ⟨c', hc', e⟩ := hy'
      obtain ⟨u, hu, hyu⟩ := hd.exists_mem y hy c' hc' e
      exact ⟨_, List.mem_map_of_mem hu, List.mem_flatMap.2 ⟨y, hyu, hxy⟩⟩
    · rw [LocalMove.act_eq_self h fun c hc e => hy' ⟨c, hc, e⟩, List.mem_singleton] at hxy
      exact absurd ⟨c, hc, hxy ▸ hxc⟩ hy'

theorem bindMarks_singleton (d : Diagram Bool) : d.bindMarks (fun x => [x]) = d := by
  rw [bindMarks_eq_reword, reword_eq, mapWords_eq_self fun w _ => List.flatMap_singleton' w]
  rfl

/-- **A sequence of local moves** leads from a diagram to another one, which arises by replacing
marks by words; this changes the words in the small part of the diagram in the way computed. -/
theorem leads_of_run (h : run N σ M L = some L') (hd : Shows N L d) (hs : ∀ c < N, s c = σ c) :
    ∃ ψ : Mark → List Mark, Leads s d (d.bindMarks ψ) ∧ L.map (fun u => u.flatMap ψ) = L' ∧
      ∀ x : Mark, (∀ c < N, x.chord ≠ some c) → ψ x = [x] := by
  induction M generalizing L d with
  | nil =>
    obtain rfl := Option.some.inj h
    refine ⟨fun x => [x], ?_, ?_, fun _ _ => rfl⟩
    · rw [bindMarks_singleton]
      exact Leads.refl s d
    · simp
  | cons m M ih =>
    rw [run] at h
    split_ifs at h with hm
    obtain ⟨ψ, h1, h2, h3⟩ := ih h (hd.act hm)
    refine ⟨fun x => (m.act σ x).flatMap ψ, ?_, ?_, fun x hx => ?_⟩
    · rw [ChordRel.bindMarks_bindMarks] at h1
      exact (LocalMove.leads hm hd hs).trans h1
    · rw [← h2, List.map_map]
      exact List.map_congr_left fun u _ => (List.flatMap_assoc).symm
    · show (m.act σ x).flatMap ψ = [x]
      rw [LocalMove.act_eq_self hm hx, List.flatMap_singleton, h3 x hx]

end WFoamB.SKTG

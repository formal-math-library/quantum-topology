/-
Walking round the faces of a system of chords.
-/
import Canon.Lemmas.StableMappingClass.Chord.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Walking round the faces of a system

A corner of a system `E` that contains the boundary is the gap at a point `x` before a chord
`xy`, recorded as `(x, y)`.  The turn sends it to the corner at the previous neighbour `w` of
`y` that lies in the same face, `(w, x)`.  The cycles of turns are the boundaries of the regions;
the system is polygonal exactly when they are finite and finitely many chords separate two
points.

## Main results

* `exists_turn`, `exists_turn_to`, `Turn.right_unique`, `Turn.left_unique`.
* `exists_walk`: unseparated points are joined by turns when the cycles are finite.
* `IsPolygonal.finite_cycle` and `finite_face_of_finite_cycle`.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E : Set (Sym2 P)} {a b u v w x y z : P}

/-- No chord of `E` separates `a` from `b`. -/
def Unseparated (E : Set (Sym2 P)) (a b : P) : Prop :=
  ∀ c ∈ E, ¬Crosses c s(a, b)

/-- The system contains all chords from a point to the next one. -/
structure HasBoundary (Q : Set P) (E : Set (Sym2 P)) : Prop where
  /-- Every point is followed by another along a chord, unless it is the only one. -/
  exists_next : ∀ x ∈ Q, ∀ z ∈ Q, z ≠ x → ∃ y, IsNext Q x y ∧ s(x, y) ∈ E
  /-- Every point is preceded by another along a chord, unless it is the only one. -/
  exists_prev : ∀ x ∈ Q, ∀ z ∈ Q, z ≠ x → ∃ y, IsNext Q y x ∧ s(y, x) ∈ E

/-- A polygonal system contains the boundary. -/
theorem IsPolygonal.hasBoundary (hE : IsPolygonal H Q E) : HasBoundary Q E :=
  ⟨hE.exists_next, hE.exists_prev⟩

/-- A larger system still contains the boundary. -/
theorem HasBoundary.mono (hB : HasBoundary Q E) {E' : Set (Sym2 P)} (h : E ⊆ E') :
    HasBoundary Q E' :=
  ⟨fun x hx z hz hne => (hB.exists_next x hx z hz hne).imp fun _ hy => ⟨hy.1, h hy.2⟩,
    fun x hx z hz hne => (hB.exists_prev x hx z hz hne).imp fun _ hy => ⟨hy.1, h hy.2⟩⟩

/-- `y'` is the last neighbour of `x` before its neighbour `y`. -/
def IsBefore (E : Set (Sym2 P)) (x y' y : P) : Prop :=
  s(x, y') ∈ E ∧ s(x, y) ∈ E ∧ Between x y' y ∧ ∀ z, s(x, z) ∈ E → ¬Between y' z y

/-- A corner `(x, y)`: the gap at `x` before the chord `xy`. -/
def IsCorner (Q : Set P) (E : Set (Sym2 P)) (c : P × P) : Prop :=
  s(c.1, c.2) ∈ E ∧ ¬IsNext Q c.1 c.2

/-- The turn from the corner `c` to the following corner of the same face. -/
def Turn (E : Set (Sym2 P)) (c d : P × P) : Prop :=
  d.2 = c.1 ∧ IsBefore E c.1 d.1 c.2

/-- The point `z` lies strictly inside the gap of the corner `c`. -/
def InGap (E : Set (Sym2 P)) (c : P × P) (z : P) : Prop :=
  ∃ y', IsBefore E c.1 y' c.2 ∧ Between y' z c.2

/-- The ends of a chord of a system are not separated. -/
theorem IsSystem.unseparated (hE : IsSystem H Q E) (h : s(a, b) ∈ E) : Unseparated E a b :=
  fun c hc => hE.not_crosses c hc _ h

omit [Group π] [MulAction π P] in
/-- Being unseparated is symmetric. -/
theorem Unseparated.symm (h : Unseparated E a b) : Unseparated E b a := by
  rwa [Unseparated, Sym2.eq_swap]

omit [Group π] [MulAction π P] in
/-- Separation spelt out by linking. -/
theorem Unseparated.not_linked (h : Unseparated E a b) (hc : s(u, v) ∈ E) : ¬Linked u v a b :=
  fun hl => h _ hc (crosses_mk.mpr hl)

omit [Group π] [MulAction π P] in
/-- A finite set of points other than `x` has a last one seen from `x`. -/
theorem exists_last {S : Set P} (hS : S.Finite) (hne : S.Nonempty) (hx : x ∉ S) :
    ∃ m ∈ S, ∀ z ∈ S, ¬Between x m z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a S _ _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨a, Set.mem_insert _ _, fun z hz => by grind [Between]⟩
    · obtain ⟨m, hm, hmax⟩ := ih hS fun h => hx (Set.mem_insert_of_mem _ h)
      have hax : a ≠ x := fun h => hx (h ▸ Set.mem_insert _ _)
      by_cases h : Between x m a
      · refine ⟨a, Set.mem_insert _ _, fun z hz k => ?_⟩
        rcases hz with rfl | hz
        · exact k.ne_right rfl
        · exact hmax z hz (by grind [Between])
      · refine ⟨m, Set.mem_insert_of_mem _ hm, fun z hz => ?_⟩
        rcases hz with rfl | hz
        exacts [h, hmax z hz]

section System

variable (hA : IsActing H Q) (hE : IsSystem H Q E)

include hA hE

/-- The neighbours of `x` before a point have a last one, as soon as there is one. -/
theorem exists_last_neighbour (hw : s(x, w) ∈ E) (h : Between x w y) :
    ∃ y', s(x, y') ∈ E ∧ Between x y' y ∧ ∀ z, s(x, z) ∈ E → ¬Between y' z y := by
  obtain ⟨m, ⟨hm, hmy⟩, hmax⟩ := exists_last (S := {z | s(x, z) ∈ E ∧ Between x z y})
    ((hE.finite_setOf_mem hA x).subset fun z hz => hz.1) ⟨w, hw, h⟩ (fun h => h.2.ne_left rfl)
  exact ⟨m, hm, hmy, fun z hz k => hmax z ⟨hz, by grind [Between]⟩ (by grind [Between])⟩

/-- The neighbours of `x` after a point have a first one, as soon as there is one. -/
theorem exists_first_neighbour (hw : s(x, w) ∈ E) (h : Between x y w) :
    ∃ y', s(x, y') ∈ E ∧ Between x y y' ∧ ∀ z, s(x, z) ∈ E → ¬Between y z y' := by
  obtain ⟨m, ⟨hm, hmy⟩, hmax⟩ := exists_last (P := Pᵒᵈ) (x := OrderDual.toDual x)
    (S := {z | s(x, OrderDual.ofDual z) ∈ E ∧ Between x y (OrderDual.ofDual z)})
    (((hE.finite_setOf_mem hA x).image OrderDual.toDual).subset
      fun z hz => ⟨OrderDual.ofDual z, hz.1, rfl⟩)
    ⟨OrderDual.toDual w, hw, h⟩ (fun h => h.2.ne_outer rfl)
  refine ⟨OrderDual.ofDual m, hm, hmy, fun z hz k => hmax (OrderDual.toDual z)
    ⟨hz, by simp only [OrderDual.ofDual_toDual]; grind [Between]⟩ ?_⟩
  have : Between z (OrderDual.ofDual m) x := by grind [Between]
  simpa [Between, OrderDual.lt_toDual, OrderDual.toDual_lt, and_comm, or_comm, or_left_comm]
    using this

/-- Every corner has a previous neighbour. -/
theorem exists_isBefore (hB : HasBoundary Q E) {c : P × P} (hc : IsCorner Q E c) :
    ∃ y', IsBefore E c.1 y' c.2 := by
  have h1 := hE.mem _ _ hc.1
  have h2 := hE.mem_right hc.1
  obtain ⟨w, hw, hwE⟩ := hB.exists_next _ h1 _ h2 (Ne.symm (hE.ne _ _ hc.1))
  have hne : w ≠ c.2 := fun h => hc.2 (h ▸ hw)
  have hb : Between c.1 w c.2 := by
    have := hw.2.2.2 _ h2
    grind [Between, hw.2.2.1, hE.ne _ _ hc.1]
  obtain ⟨y', h, hy, hmax⟩ := exists_last_neighbour hA hE hwE hb
  exact ⟨y', h, hc.1, hy, hmax⟩

/-- Every corner has a turn. -/
theorem exists_turn (hB : HasBoundary Q E) {c : P × P} (hc : IsCorner Q E c) :
    ∃ d, Turn E c d :=
  let ⟨y', h⟩ := exists_isBefore hA hE hB hc
  ⟨(y', c.1), rfl, h⟩

omit hA in
/-- A turn arrives at a corner. -/
theorem Turn.isCorner {c d : P × P} (h : Turn E c d) : IsCorner Q E d := by
  obtain ⟨h2, h1, hc, hb, -⟩ := h
  refine ⟨by rw [h2, Sym2.eq_swap]; exact h1, ?_⟩
  rw [h2]
  intro hn
  exact hn.2.2.2 _ (hE.mem_right hc) (by grind [Between])

omit hA in
/-- A turn starts at a corner. -/
theorem Turn.isCorner_left {c d : P × P} (h : Turn E c d) : IsCorner Q E c := by
  obtain ⟨-, h1, hc, hb, -⟩ := h
  exact ⟨hc, fun hn => hn.2.2.2 _ (hE.mem_right h1) hb⟩

/-- Every corner is the turn of one. -/
theorem exists_turn_to (hB : HasBoundary Q E) {d : P × P} (hd : IsCorner Q E d) :
    ∃ c, Turn E c d := by
  have h1 := hE.mem _ _ hd.1
  have h2 := hE.mem_right hd.1
  have hne := hE.ne _ _ hd.1
  have hE' : s(d.2, d.1) ∈ E := Sym2.eq_swap ▸ hd.1
  obtain ⟨w, hw, hwE⟩ := hB.exists_prev _ h2 _ h1 hne
  have hne' : w ≠ d.1 := fun h => hd.2 (h ▸ hw)
  have hb : Between d.2 d.1 w := by
    have := hw.2.2.2 _ h1
    grind [Between, hw.2.2.1]
  obtain ⟨y', h, hy, hmax⟩ := exists_first_neighbour hA hE (Sym2.eq_swap ▸ hwE) hb
  exact ⟨(d.2, y'), rfl, hE', h, hy, hmax⟩

end System

omit [Group π] [MulAction π P] in
/-- The turn is single valued. -/
theorem Turn.right_unique {c d d' : P × P} (h : Turn E c d) (h' : Turn E c d') : d = d' := by
  obtain ⟨e, h1, h2, hb, hm⟩ := h
  obtain ⟨e', h1', h2', hb', hm'⟩ := h'
  have := hm _ h1'
  have := hm' _ h1
  exact Prod.ext (by grind [Between]) (e.trans e'.symm)

omit [Group π] [MulAction π P] in
/-- The turn is injective. -/
theorem Turn.left_unique {c c' d : P × P} (h : Turn E c d) (h' : Turn E c' d) : c = c' := by
  obtain ⟨e, h1, h2, hb, hm⟩ := h
  obtain ⟨e', h1', h2', hb', hm'⟩ := h'
  have e1 : c.1 = c'.1 := e.symm.trans e'
  rw [← e1] at h1' h2' hb' hm'
  have := hm _ h2'
  have := hm' _ h2
  exact Prod.ext e1 (by grind [Between])

/-- The turn is equivariant. -/
theorem Turn.smul (hA : IsActing H Q) (hE : IsSystem H Q E) {g : π} (hg : g ∈ H) {c d : P × P}
    (h : Turn E c d) : Turn E (g • c.1, g • c.2) (g • d.1, g • d.2) := by
  obtain ⟨e, h1, h2, hb, hm⟩ := h
  have m1 := hE.mem _ _ h1
  refine ⟨congrArg _ e, hE.translate_mem g hg _ h1, hE.translate_mem g hg _ h2,
    hA.between_smul g hg _ m1 _ (hE.mem_right h1) _ (hE.mem_right h2) hb, fun z hz k => ?_⟩
  have hz' : s(c.1, g⁻¹ • z) ∈ E := by
    simpa using hE.translate_mem g⁻¹ (H.inv_mem hg) _ hz
  exact hm _ hz' ((hA.between_smul_iff hg (hE.mem_right h1) (hE.mem_right hz')
    (hE.mem_right h2)).1 (by rwa [smul_inv_smul]))

section Walk

variable (hA : IsActing H Q) (hE : IsSystem H Q E) (hB : HasBoundary Q E)

include hE

/-- The end of the turn from a gap that holds `z` is not separated from `z`. -/
theorem unseparated_turn (hu : Unseparated E v z) {y : P} (hw : IsBefore E v w y)
    (hz : Between w z y) : Unseparated E w z := by
  intro c hc
  induction c using Sym2.ind with
  | h p q =>
    rw [crosses_mk]
    intro hl
    have hv := hu.not_linked hc
    have hvw := hE.not_linked hc hw.1
    have hp : ∀ t, s(v, t) ∈ E → ¬Between w t y := hw.2.2.2
    have hpv : p = v → ¬Between w q y := fun e => hp q (e ▸ hc)
    have hqv : q = v → ¬Between w p y := fun e => hp p (e ▸ Sym2.eq_swap ▸ hc)
    grind [Linked, Between, IsBefore]

/-- The end of the turn from a gap that holds `z` is not separated from a point outside. -/
theorem unseparated_turn_outer (hu : Unseparated E v x) (hxz : Unseparated E x z) {y : P}
    (hw : IsBefore E v w y) (hz : Between w z y) (hx : Between v z x) : Unseparated E w x := by
  intro c hc
  induction c using Sym2.ind with
  | h p q =>
    rw [crosses_mk]
    intro hl
    have h1 := hu.not_linked hc
    have h2 := hxz.not_linked hc
    have h3 := hE.not_linked hc hw.1
    have hp : ∀ t, s(v, t) ∈ E → ¬Between w t y := hw.2.2.2
    have hpv : p = v → ¬Between w q y := fun e => hp q (e ▸ hc)
    have hqv : q = v → ¬Between w p y := fun e => hp p (e ▸ Sym2.eq_swap ▸ hc)
    grind [Linked, Between, IsBefore]

include hA hB

/-- Unseparated points are joined by turns round their face, if the cycle is finite. -/
theorem exists_walk {c : P × P} (hc : IsCorner Q E c)
    (hfin : {d | Relation.ReflTransGen (Turn E) c d}.Finite) (hgap : InGap E c z)
    (hu : Unseparated E c.1 z) (hz : z ∈ Q) :
    ∃ d, Relation.ReflTransGen (Turn E) c d ∧ d.1 = z ∧
      (s(c.1, z) ∉ E → InGap E d c.1) := by
  let V := {v | ∃ d, Relation.ReflTransGen (Turn E) c d ∧ d.1 = v}
  have hV : V.Finite := (hfin.image Prod.fst).subset fun v ⟨d, hd, e⟩ => ⟨d, hd, e⟩
  have key : ∀ (n : ℕ) (d : P × P), Relation.ReflTransGen (Turn E) c d → IsCorner Q E d →
      InGap E d z → Unseparated E d.1 z → Unseparated E d.1 c.1 →
      (d.1 = c.1 ∨ Between c.1 d.1 z) →
      {v ∈ V | Between d.1 v z}.ncard < n →
      ∃ d, Relation.ReflTransGen (Turn E) c d ∧ d.1 = z ∧ (s(c.1, z) ∉ E → InGap E d c.1) := by
    intro n
    induction n with
    | zero => exact fun d _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      rintro ⟨v, y⟩ hcd hdc ⟨w, hw, hwz⟩ huz hux hpos hn
      simp only at hw hwz huz hux hpos hn
      have hvwy : Between v w y := hw.2.2.1
      have hturn : Turn E (v, y) (w, v) := ⟨rfl, hw⟩
      have hwd := hcd.tail hturn
      have hwc : IsCorner Q E (w, v) := hturn.isCorner hE
      have huwz := unseparated_turn hE huz hw hwz
      have hxz0 : z ≠ c.1 := by
        obtain ⟨y', hy', hy''⟩ := hgap
        have := hy'.2.2.1
        grind [Between]
      have hwzv : Between w z v := by
        clear * - hvwy hwz
        grind [Between]
      have hxwz : Between c.1 w z := by
        clear * - hvwy hwz hpos hxz0
        grind [Between]
      have huwx : Unseparated E w c.1 := by
        rcases hpos with e | e
        · exact e ▸ (hE.unseparated hw.1).symm
        · exact unseparated_turn_outer hE hux hu hw hwz (by grind [Between])
      obtain ⟨w', hw'⟩ := exists_isBefore hA hE hB hwc
      have hwwv : Between w w' v := hw'.2.2.1
      rcases eq_or_ne w' z with rfl | hne
      · refine ⟨(w', w), hwd.tail ⟨rfl, hw'⟩, rfl, fun hxz => ?_⟩
        obtain ⟨w'', hw''⟩ := exists_isBefore hA hE hB (Turn.isCorner hE (c := (w, v))
          (d := (w', w)) ⟨rfl, hw'⟩)
        refine ⟨w'', hw'', ?_⟩
        have h1 := huwx.not_linked hw''.1
        have h2 : w'' ≠ c.1 := fun e => hxz (e ▸ Sym2.eq_swap ▸ hw''.1)
        have h3 : Between w' w'' w := hw''.2.2.1
        clear * - h1 h2 h3 hxwz
        grind [Linked, Between]
      · have hzw : Between w' z v := by
          have h1 := huz.not_linked hw'.1
          clear * - h1 hne hwwv hwzv
          grind [Linked, Between]
        refine ih (w, v) hwd hwc ⟨w', hw', hzw⟩ huwz huwx (Or.inr hxwz) ?_
        refine lt_of_lt_of_le ?_ (Nat.lt_succ_iff.mp hn)
        refine Set.ncard_lt_ncard ?_ (hV.subset fun _ h => h.1)
        refine Set.ssubset_iff_exists.mpr ⟨fun t ht => ⟨ht.1, ?_⟩, w, ⟨⟨(w, v), hwd, rfl⟩, ?_⟩,
          fun h => h.2.ne_left rfl⟩
        · have := ht.2
          grind [Between]
        · grind [Between]
  exact key _ c .refl hc hgap hu (fun d _ => by
    induction d using Sym2.ind
    rw [crosses_mk]
    grind [Linked, Between]) (Or.inl rfl) (Nat.lt_succ_self _)

omit hA hB in
/-- The turns from a chord stay in its face. -/
theorem walk_mem_face {c d : P × P} (hc : s(c.1, c.2) ∈ E)
    (h : Relation.ReflTransGen (Turn E) c d) :
    d = c ∨ ((d.1 = c.2 ∨ d.1 ∈ face Q E c.1 c.2) ∧ (d.2 = c.1 ∨ d.2 ∈ face Q E c.1 c.2) ∧
      (d.2 = c.1 ∧ d.1 ≠ c.2 ∨ Between c.1 d.2 d.1)) := by
  obtain ⟨x, q⟩ := c
  simp only at hc ⊢
  have hxq := hE.ne _ _ hc
  induction h with
  | refl => exact Or.inl rfl
  | @tail d e _ ht ih =>
    obtain ⟨v, u⟩ := d
    obtain ⟨w, v'⟩ := e
    obtain ⟨rfl, hvw, -, hb, hmax⟩ := ht
    simp only at hvw hb hmax ih ⊢
    have hwQ : w ∈ Q := hE.mem_right hvw
    have hcr := hE.not_linked hvw hc
    rcases ih with ih | ⟨hv, hu, hord⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ih
      refine Or.inr ⟨Or.inr ⟨hwQ, hb, fun p r hpr hp => ?_⟩, Or.inl rfl,
        Or.inl ⟨rfl, hb.ne_right⟩⟩
      have h1 := hE.not_linked hvw hpr
      have h2 : p = v' → ¬Between w r u := fun e => hmax r (e ▸ hpr)
      have h3 : r = v' → ¬Between w p u := fun e => hmax p (e ▸ Sym2.eq_swap ▸ hpr)
      clear * - h1 h2 h3 hb hp
      grind [Linked, Between]
    · by_cases hw0 : w = x
      · subst hw0
        have : v' = q := by
          by_contra hne
          have hv' := hv.resolve_left hne
          have hvq : Between w v' q := hv'.2.1
          rcases hord with ⟨hux, -⟩ | hord
          · exact hb.ne_right hux.symm
          · obtain ⟨-, -, hu'⟩ := hu.resolve_left hord.ne_left.symm
            have := hu' w v' (Sym2.eq_swap ▸ hvw) hord
            clear * - this hne hord hvq
            grind [Between]
        exact Or.inl (by rw [this])
      have hvx : v' ≠ x := by
        rcases hv with e | e
        · exact e.trans_ne hxq.symm
        · exact e.2.1.ne_left.symm
      have hxv : v' ≠ q → Between x v' q := fun e => (hv.resolve_left e).2.1
      have hside : ¬(Between x w u ∧ u ≠ x) := fun ⟨hwu, hne⟩ => by
        obtain ⟨-, hxuq, hu'⟩ := hu.resolve_left hne
        have hord' := hord.resolve_left fun h => hne h.1
        have := hu' w v' (Sym2.eq_swap ▸ hvw)
        have hvq : v' = q ∨ Between x v' q := (em (v' = q)).imp id hxv
        clear * - this hwu hord' hw0 hxuq hvq
        grind [Between]
      have hvq : v' ≠ q := by
        rintro rfl
        rcases hord with ⟨-, h⟩ | h
        · exact h rfl
        · have h' := hu.resolve_left h.ne_left.symm
          have h'' := h'.2.1
          have hmx := hmax x (Sym2.eq_swap ▸ hc)
          clear * - hside hmx hb h h'' hw0 hxq
          grind [Linked, Between]
      have hvw' : Between x v' w := by
        have := hxv hvq
        clear * - this hord hside hcr hb hw0
        grind [Linked, Between]
      refine Or.inr ⟨?_, Or.inr (hv.resolve_left hvq), Or.inr hvw'⟩
      by_cases hwq : w = q
      · exact Or.inl hwq
      have hwq' : Between x w q := by
        have := hxv hvq
        clear * - this hcr hvw' hwq hw0
        grind [Linked, Between]
      refine Or.inr ⟨hwQ, hwq', fun p r hpr hp => ?_⟩
      obtain ⟨-, hv1, hv2⟩ := hv.resolve_left hvq
      have h0 := hv2 p r hpr
      have h1 := hE.not_linked hvw hpr
      have h2 : p = v' → ¬Between w r u := fun e => hmax r (e ▸ hpr)
      have h3 := hE.not_linked hc hpr
      clear * - h0 h1 h2 h3 hb hp hord hvw' hwq' hv1
      grind [Linked, Between]

end Walk

section Polygonal

/-- The cycles of turns of a polygonal system are finite. -/
theorem IsPolygonal.finite_cycle (hE : IsPolygonal H Q E) {c : P × P} (hc : IsCorner Q E c) :
    {d | Relation.ReflTransGen (Turn E) c d}.Finite := by
  let S := insert c.1 (insert c.2 (face Q E c.1 c.2))
  have hS : S.Finite := ((hE.finite_face _ _ hc.1).insert _).insert _
  refine ((hS.prod hS).insert c).subset fun d hd => ?_
  rcases walk_mem_face hE.toIsSystem hc.1 hd with h | ⟨h1, h2, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e)),
      h2.elim Or.inl (fun e => Or.inr (Or.inr e))⟩

omit [Group π] [MulAction π P] in
/-- A point of a face is not separated from the start of its chord. -/
theorem unseparated_of_mem_face (h : z ∈ face Q E x y) (hxy : ∀ u v, s(u, v) ∈ E →
    ¬Linked u v x y) : Unseparated E x z := by
  intro c hc
  induction c using Sym2.ind with
  | h u v =>
    rw [crosses_mk]
    intro hl
    have h1 := h.2.2 u v hc
    have h2 := h.2.2 v u (Sym2.eq_swap ▸ hc)
    have h3 := hxy u v hc
    have h4 := h.2.1
    clear * - hl h1 h2 h3 h4
    grind [Linked, Between]

/-- A point of a face lies in a gap at the start of its chord or is a neighbour. -/
theorem exists_inGap (hA : IsActing H Q) (hE : IsSystem H Q E) (hB : HasBoundary Q E)
    (hx : x ∈ Q) (hz : z ∈ Q) (hne : z ≠ x) (hnot : s(x, z) ∉ E) :
    ∃ q, IsCorner Q E (x, q) ∧ InGap E (x, q) z := by
  obtain ⟨s₁, hs₁, hs₁E⟩ := hB.exists_next x hx z hz hne
  obtain ⟨p₁, hp₁, hp₁E⟩ := hB.exists_prev x hx z hz hne
  have hp' : s(x, p₁) ∈ E := Sym2.eq_swap ▸ hp₁E
  have h1 : z ≠ s₁ := fun e => hnot (e ▸ hs₁E)
  have h2 : z ≠ p₁ := fun e => hnot (e ▸ hp')
  have k1 := hs₁.2.2.2 z hz
  have k2 := hp₁.2.2.2 z hz
  have n1 := hs₁.2.2.1
  have n2 := hp₁.2.2.1
  obtain ⟨q, hq, hzq, hqmin⟩ := exists_first_neighbour hA hE (y := z) hp' (by
    clear * - k2 h2 hne n2
    grind [Between])
  obtain ⟨q', hq', hqz, hqmax⟩ := exists_last_neighbour hA hE (y := z) hs₁E (by
    clear * - k1 h1 hne n1
    grind [Between])
  have hqb : Between x q' q ∧ Between q' z q := by
    clear * - hzq hqz
    grind [Between]
  refine ⟨q, ⟨hq, fun hn => hn.2.2.2 q' (hE.mem_right hq') hqb.1⟩, q',
    ⟨hq', hq, hqb.1, fun t ht k => ?_⟩, hqb.2⟩
  simp only at ht k
  have := hqmax t ht
  have := hqmin t ht
  have : t ≠ z := fun e => hnot (e ▸ ht)
  have : t ≠ x := (hE.ne _ _ ht).symm
  clear hA hB
  grind [Between]

/-- If the cycles of turns are finite, the faces are finite. -/
theorem finite_face_of_finite_cycle (hA : IsActing H Q) (hE : IsSystem H Q E)
    (hB : HasBoundary Q E)
    (hfin : ∀ c, IsCorner Q E c → {d | Relation.ReflTransGen (Turn E) c d}.Finite)
    (hxy : s(x, y) ∈ E) : (face Q E x y).Finite := by
  have hN := hE.finite_setOf_mem hA x
  let K := {q | IsCorner Q E (x, q)}
  have hK : K.Finite := hN.subset fun q hq => hq.1
  refine (hN.union (hK.biUnion fun q hq => (hfin _ hq).image Prod.fst)).subset fun z hz => ?_
  by_cases hnot : s(x, z) ∈ E
  · exact Or.inl hnot
  have hu := unseparated_of_mem_face hz fun u v huv => hE.not_linked huv hxy
  obtain ⟨q, hq, hgap⟩ := exists_inGap hA hE hB (hE.mem _ _ hxy) hz.1 hz.2.1.ne_left.symm hnot
  obtain ⟨d, hd, rfl, -⟩ := exists_walk hA hE hB hq (hfin _ hq) hgap hu hz.1
  exact Or.inr (Set.mem_biUnion hq ⟨d, hd, rfl⟩)

/-- Chords of the system join any two points of a polygonal system. -/
theorem IsPolygonal.reflTransGen_chord (hA : IsActing H Q) (hE : IsPolygonal H Q E)
    (ha : a ∈ Q) (hb : b ∈ Q) : Relation.ReflTransGen (fun u v => s(u, v) ∈ E) a b := by
  obtain ⟨n, hn⟩ : ∃ n, {c ∈ E | Crosses c s(a, b)}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst hn
    by_cases hab : b = a
    · exact hab ▸ .refl
    by_cases hu : Unseparated E a b
    · by_cases hmem : s(a, b) ∈ E
      · exact .single hmem
      obtain ⟨q, hq, hgap⟩ := exists_inGap hA hE.toIsSystem hE.hasBoundary ha hb hab hmem
      obtain ⟨d, hd, rfl, -⟩ := exists_walk hA hE.toIsSystem hE.hasBoundary hq
        (hE.finite_cycle hq) hgap hu hb
      clear * - hd
      induction hd with
      | refl => exact .refl
      | tail _ ht ih => exact ih.tail ht.2.1
    · simp only [Unseparated, not_forall, not_not] at hu
      obtain ⟨c, hc, hx⟩ := hu
      induction c using Sym2.ind with
      | h u v =>
        have huQ := hE.mem _ _ hc
        have hvQ := hE.mem_right hc
        rw [crosses_mk] at hx
        have key : ∀ t, {c ∈ E | Crosses c s(t, u)} ⊆ {c ∈ E | Crosses c s(a, b)} →
            {c ∈ E | Crosses c s(t, u)}.ncard < {c ∈ E | Crosses c s(a, b)}.ncard := by
          intro t ht
          refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨ht, s(u, v),
            ⟨hc, crosses_mk.mpr hx⟩, fun h => ?_⟩) (hE.finite_crosses a ha b hb)
          have := crosses_mk.mp h.2
          clear * - this
          grind [Linked, Between]
        have sub : ∀ t, t = a ∨ t = b →
            {c ∈ E | Crosses c s(t, u)} ⊆ {c ∈ E | Crosses c s(a, b)} := by
          rintro t ht d ⟨hd, hdt⟩
          refine ⟨hd, ?_⟩
          induction d using Sym2.ind with
          | h p r =>
            rw [crosses_mk] at hdt ⊢
            have hpc := hE.toIsSystem.not_linked hd hc
            clear * - ht hdt hpc hx
            grind [Linked, Between]
        have h1 : Relation.ReflTransGen (fun u v => s(u, v) ∈ E) a u :=
          ih _ (key a (sub a (Or.inl rfl))) ha huQ rfl
        have h2 : Relation.ReflTransGen (fun u v => s(u, v) ∈ E) u b := by
          refine ih _ ?_ huQ hb rfl
          have e : {c ∈ E | Crosses c s(u, b)} = {c ∈ E | Crosses c s(b, u)} := by
            rw [Sym2.eq_swap]
          rw [e]
          exact key b (sub b (Or.inr rfl))
        exact h1.trans h2

end Polygonal

end StableMappingClass.Chord

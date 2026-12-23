import Canon.Lemmas.WFoam.SKTG.Plane.Plain
import Canon.Lemmas.WFoam.SKTG.Plane.Rules

/-!
# Values changed on some pieces of a diagram

Values that follow a diagram still follow it when they are changed at both ends of some pieces. The
heights around a crossing are determined by the order in which its four places follow each other.

## Main definitions

* `WFoamB.SKTG.Turns`: heights at four places around a crossing.

## Main results

* `WFoamB.SKTG.Follows.change`, `WFoamB.SKTG.follows_mapMarks`.
* `WFoamB.SKTG.sideRule_crossing_iff`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α : Type*} {ι : α → α} {F F' : Mark → Bool → α} {E : End → α} {d : Diagram Bool}
  {x y : Mark}

theorem mem_wordLinks_of_infix {z : Mark} {t : List Mark} {b : Port} (h : [x, y] <:+: z :: t) :
    (Sum.inl (x, true), Sum.inl (y, false)) ∈ wordLinks (Sum.inl (z, true)) t b := by
  induction t generalizing z with
  | nil => simpa using h.length_le
  | cons a t ih =>
    rcases List.infix_cons_iff.1 h with h | h
    · obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
      obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 h'
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- The piece between two consecutive marks. -/
theorem mem_links_of_before (h : Before x y d) :
    (Sum.inl (x, true), Sum.inl (y, false)) ∈ links d := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨z, t, rfl⟩ : ∃ z t, w = z :: t := by
    cases w with
    | nil => simpa using h.length_le
    | cons z t => exact ⟨z, t, rfl⟩
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs, e⟩ := List.mem_map.1 hw
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, ?_⟩)
    rw [show s.2.1 = z :: t from e]
    exact List.mem_cons_of_mem _ (mem_wordLinks_of_infix h)
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hw, mem_wordLinks_of_infix h⟩)

/-- A piece joins the places `p` and `q`, which are sides of passages through crossings. -/
def Joined (d : Diagram Bool) (p q : Mark × Bool) : Prop :=
  (Sum.inl p, Sum.inl q) ∈ links d ∨ (Sum.inl q, Sum.inl p) ∈ links d

/-- The piece between two marks that are next to each other. -/
theorem joined_of_adjacent (h : Adjacent x y d) :
    Joined d (x, decide (Before x y d)) (y, !decide (Before x y d)) := by
  by_cases hb : Before x y d
  · simpa [hb, Joined] using Or.inl (mem_links_of_before hb)
  · simpa [hb, Joined] using Or.inr (mem_links_of_before (h.resolve_left hb))

theorem Joined.across {p q : Mark × Bool} (h : Joined d p q) (hd : d.Valid)
    (hwen : Mark.wen ∉ d.marks) :
    across d (Sum.inl p) = Sum.inl q ∧ SKTG.across d (Sum.inl q) = Sum.inl p ∧ p ≠ q := by
  rcases h with h | h <;> obtain ⟨h1, h2, h3⟩ := across_of_mem_links hd hwen h
  · exact ⟨h1, h2, fun e => h3 (congrArg Sum.inl e)⟩
  · exact ⟨h2, h1, fun e => h3 (congrArg Sum.inl e.symm)⟩

theorem Follows.joined {p q : Mark × Bool} (h : Follows ι F E E d) (hι : Involutive ι)
    (hpq : Joined d p q) : F q.1 q.2 = ι (F p.1 p.2) := by
  have h' := (forall_mem_links_iff hι (G := Sum.elim (fun p => F p.1 p.2) E)).2 h
  rcases hpq with h | h
  · exact h' _ h
  · exact (hι _).symm.trans (congrArg ι (h' _ h).symm)

/-- Values that follow a diagram still follow it when they are changed at both ends of pieces. -/
theorem Follows.change (h : Follows ι F E E d) (hd : d.Valid) (hwen : Mark.wen ∉ d.marks)
    (hι : Involutive ι) (hF : ∀ x k, F' x k = F x k ∨
      ∃ y j, across d (Sum.inl (x, k)) = Sum.inl (y, j) ∧ F' y j = ι (F' x k)) :
    Follows ι F' E E d := by
  have h' := (forall_mem_links_iff hι (G := Sum.elim (fun p => F p.1 p.2) E)).2 h
  refine (forall_mem_links_iff hι (G := Sum.elim (fun p => F' p.1 p.2) E)).1 fun l hl => ?_
  obtain ⟨h1, h2, -⟩ := across_of_mem_links hd hwen hl
  have hl' := h' l hl
  obtain ⟨p, q⟩ := l
  have key : ∀ {p q : Port}, across d p = q →
      Sum.elim (fun p : Mark × Bool => F' p.1 p.2) E p = Sum.elim (fun p => F p.1 p.2) E p ∨
        Sum.elim (fun p : Mark × Bool => F' p.1 p.2) E q =
          ι (Sum.elim (fun p : Mark × Bool => F' p.1 p.2) E p) := by
    rintro (⟨x, k⟩ | e) q hq
    · exact (hF x k).imp_right fun ⟨y, j, hy, hj⟩ => by rw [← hq, hy]; exact hj
    · exact Or.inl rfl
  rcases key h1 with e1 | e1
  · rcases key h2 with e2 | e2
    · rw [e1, e2, hl']
    · rw [e2, hι]
  · exact e1

/-- Values changed at the two ends `p` and `q` of a piece, to `v` and its partner. -/
def reset (ι : α → α) (p q : Mark × Bool) (v : α) (F : Mark → Bool → α) (x : Mark)
    (k : Bool) : α :=
  if (x, k) = p then v else if (x, k) = q then ι v else F x k

theorem reset_of_ne {p q : Mark × Bool} (hp : x ≠ p.1) (hq : x ≠ q.1) (v : α) :
    reset ι p q v F x = F x :=
  funext fun _ => (if_neg fun e => hp (congrArg Prod.fst e)).trans
    (if_neg fun e => hq (congrArg Prod.fst e))

theorem Follows.reset (h : Follows ι F E E d) (hd : d.Valid) (hwen : Mark.wen ∉ d.marks)
    (hι : Involutive ι) {p q : Mark × Bool} (hpq : Joined d p q) (v : α) :
    Follows ι (reset ι p q v F) E E d := by
  obtain ⟨h1, h2, hne⟩ := hpq.across hd hwen
  refine h.change hd hwen hι fun x k => ?_
  by_cases hp : (x, k) = p
  · exact Or.inr ⟨q.1, q.2, hp ▸ h1, by simp [SKTG.reset, hp, hne.symm]⟩
  · by_cases hq : (x, k) = q
    · exact Or.inr ⟨p.1, p.2, hq ▸ h2, by simp [SKTG.reset, hq, hne.symm, hι v]⟩
    · exact Or.inl (by simp [SKTG.reset, hp, hq])

theorem follows_mapMarks {E₀ E₁ : End → α} {f : Mark → Mark} :
    Follows ι F E₀ E₁ (d.mapMarks f) ↔ Follows ι (fun x => F (f x)) E₀ E₁ d := by
  simp only [Follows, mapMarks, setStrands, setLoops, strands_mk, loops_mk, List.forall_mem_map,
    runs_map]

/-- The heights at four places that follow each other counterclockwise around a crossing. -/
def Turns (a b c d : ℚ × ℚ) : Prop :=
  b.1 = a.2 ∧ c.1 = b.2 ∧ d.1 = c.2 ∧ a.1 = d.2

theorem sideRule_crossing_iff (s i j : Bool) (o u : Bool → ℚ × ℚ) : sideRule.crossing s o u ↔
    if (i == s) = j then Turns (o i) (u j) (o !i) (u !j) else Turns (o i) (u !j) (o !i) (u j) := by
  cases s <;> cases i <;> cases j <;> simp [sideRule, Turns] <;> tauto

theorem flowRule_crossing_iff (s i j : Bool) (o u : Bool → ℚ) :
    flowRule.crossing s o u ↔ o i + o (!i) + u j + u (!j) = 0 := by
  have h : ∀ (x : Bool → ℚ) (i : Bool), x i + x (!i) = x false + x true := fun x i => by
    cases i
    exacts [rfl, add_comm _ _]
  rw [add_assoc, h o, h u]
  exact (congrArg (· = 0) (add_assoc ..)).to_iff

end WFoamB.SKTG

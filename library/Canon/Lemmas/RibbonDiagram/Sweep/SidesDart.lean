import Canon.Lemmas.RibbonDiagram.Sweep.Sides
import Mathlib.Data.List.GetD

/-!
# The regions seen by the darts

The region seen by a dart of a picture is a side of its arc, the next dart sees the other side,
and every region is a side of an arc.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-! ### The effect of one event -/

/-- The regions after a cup in an interval of the row: the new arc has the region of the
interval on its left and the new region on its right. -/
theorem SweepEvent.regionStep_cup_of_lt {p : ℕ} (V : C) (x : List (LinkStrand C) × LinkState C)
    {r : RegionState} (hp : p < r.row.length) :
    ((SweepEvent.cup p V).regionStep x r).name = r.name ∧
      ((SweepEvent.cup p V).regionStep x r).fresh = r.fresh + 1 ∧
      ((SweepEvent.cup p V).regionStep x r).corners = r.corners ∧
      ((SweepEvent.cup p V).regionStep x r).side =
        Function.update r.side x.2.fresh (r.row[p], r.fresh) := by
  have hr : r.row.drop p = r.row[p] :: r.row.drop (p + 1) := by simp
  simp only [SweepEvent.regionStep, hr, and_self]

/-- The picture and the regions after a crossing of two strands of the row: the crossing that
is drawn, the regions at its corners, and the sides of its two new arcs. -/
theorem SweepEvent.draw_regionStep_cross_of_lt {p : ℕ} (o : Bool)
    {x : List (LinkStrand C) × LinkState C} {r : RegionState} (hp : p + 1 < x.1.length)
    (hp' : p + 2 < r.row.length) :
    ((cross p o).draw x).2.crossings =
        x.2.crossings ++ [(x.1[p], x.1[p + 1], x.2.fresh, x.2.fresh + 1, o)] ∧
      ((cross p o).draw x).2.fresh = x.2.fresh + 2 ∧
      ((cross p o).regionStep x r).name = r.name ∧
      ((cross p o).regionStep x r).fresh = r.fresh + 1 ∧
      ((cross p o).regionStep x r).corners =
        r.corners ++ [(r.row[p], r.row[p + 1], r.row[p + 2], r.fresh)] ∧
      ((cross p o).regionStep x r).side = Function.update (Function.update r.side x.2.fresh
        (if (x.1[p]).2.2 then (r.fresh, r.row[p + 2]) else (r.row[p + 2], r.fresh)))
        (x.2.fresh + 1)
        (if (x.1[p + 1]).2.2 then (r.row[p], r.fresh) else (r.fresh, r.row[p])) := by
  have hx : x.1.drop p = x.1[p] :: x.1[p + 1] :: x.1.drop (p + 2) := by simp
  have hr : r.row.drop p = r.row[p] :: r.row[p + 1] :: r.row[p + 2] :: r.row.drop (p + 3) := by
    simp
  simp only [SweepEvent.draw, SweepEvent.regionStep, hx, hr, and_self, and_true]
  exact ⟨rfl, rfl⟩

/-- The picture and the regions after a curl on a strand of the row: the crossing that is
drawn, the regions at its corners, and the sides of its two new arcs. -/
theorem SweepEvent.draw_regionStep_curl_of_lt {p : ℕ} (o : Bool)
    {x : List (LinkStrand C) × LinkState C} {r : RegionState} (hp : p < x.1.length)
    (hp' : p + 1 < r.row.length) :
    ((curl p o).draw x).2.crossings =
        x.2.crossings ++ [(x.1[p], (x.2.fresh, (x.1[p]).2), x.2.fresh, x.2.fresh + 1, o)] ∧
      ((curl p o).draw x).2.fresh = x.2.fresh + 2 ∧
      ((curl p o).regionStep x r).name = r.name ∧
      ((curl p o).regionStep x r).fresh = r.fresh + 1 ∧
      ((curl p o).regionStep x r).corners =
        r.corners ++ [(r.row[p], r.row[p + 1], r.fresh, r.row[p + 1])] ∧
      ((curl p o).regionStep x r).side = Function.update (Function.update r.side x.2.fresh
        (if (x.1[p]).2.2 then (r.row[p + 1], r.fresh) else (r.fresh, r.row[p + 1])))
        (x.2.fresh + 1)
        (if (x.1[p]).2.2 then (r.row[p], r.row[p + 1]) else (r.row[p + 1], r.row[p])) := by
  have hx : x.1.drop p = x.1[p] :: x.1.drop (p + 1) := by simp
  have hr : r.row.drop p = r.row[p] :: r.row[p + 1] :: r.row.drop (p + 2) := by simp
  simp only [SweepEvent.draw, SweepEvent.regionStep, hx, hr, and_self, and_true]
  exact ⟨rfl, rfl⟩

/-- The picture and the regions after a cap on two strands of the row: no crossing, arc or
region is added, the corners and the sides are kept, and the regions are renamed. -/
theorem SweepEvent.draw_regionStep_cap_of_lt {p : ℕ} {x : List (LinkStrand C) × LinkState C}
    {r : RegionState} (hp : p + 1 < x.1.length) (hp' : p + 2 < r.row.length) :
    ((SweepEvent.cap p).draw x).2.crossings = x.2.crossings ∧
      ((SweepEvent.cap p).draw x).2.fresh = x.2.fresh ∧
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).fresh = r.fresh ∧
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).corners = r.corners ∧
      ((SweepEvent.cap p : SweepEvent C).regionStep x r).side = r.side ∧
      ∃ g : ℕ → ℕ,
        ∀ n, ((SweepEvent.cap p : SweepEvent C).regionStep x r).name n = g (r.name n) := by
  have hx : x.1.drop p = x.1[p] :: x.1[p + 1] :: x.1.drop (p + 2) := by simp
  have hr : r.row.drop p = r.row[p] :: r.row[p + 1] :: r.row[p + 2] :: r.row.drop (p + 3) := by
    simp
  simp only [SweepEvent.draw, SweepEvent.regionStep, hx, hr]
  refine ⟨by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl,
    by split_ifs <;> rfl, by split_ifs <;> rfl, ?_⟩
  by_cases hyz : r.name r.row[p] = r.name r.row[p + 2]
  · exact ⟨fun n => n, fun n => by rw [if_pos hyz]⟩
  · exact ⟨fun n => if n = r.name r.row[p + 2] then r.name r.row[p] else n,
      fun n => by rw [if_neg hyz]⟩

/-- A cap that fits acts on two strands of the row. -/
theorem SweepEvent.lt_length_of_fits_cap {p : ℕ} {l : List (LinkStrand C)}
    (h : (SweepEvent.cap p).Fits l) : p + 1 < l.length := by
  obtain ⟨a, b, -, hb, -, -⟩ := h
  by_contra hlt
  rw [List.getElem?_eq_none (by omega)] at hb
  exact absurd hb (by simp)

/-! ### The regions seen by the darts -/

/-- The regions seen by the darts stay the sides of their arcs under an event that draws no
crossing, keeps the corners and the sides of the arcs at the darts, and renames the regions. -/
theorem RegionState.sideDart_of_crossings_eq {s s' : LinkState C} {r r' : RegionState}
    (hc : s'.crossings = s.crossings) (hcor : r'.corners = r.corners)
    (hside : ∀ d : Fin s.crossings.length × ZMod 4, r'.side (s.rawArc d) = r.side (s.rawArc d))
    (g : ℕ → ℕ) (hname : ∀ a, r'.name a = g (r.name a))
    (H : ∀ d : Fin s.crossings.length × ZMod 4,
      r.kappa d = r.name (if s.out d then (r.side (s.rawArc d)).2 else (r.side (s.rawArc d)).1) ∧
        r.kappa (d.1, d.2 + 1) =
          r.name (if s.out d then (r.side (s.rawArc d)).1 else (r.side (s.rawArc d)).2))
    (d : Fin s'.crossings.length × ZMod 4) :
    r'.kappa d =
        r'.name (if s'.out d then (r'.side (s'.rawArc d)).2 else (r'.side (s'.rawArc d)).1) ∧
      r'.kappa (d.1, d.2 + 1) =
        r'.name (if s'.out d then (r'.side (s'.rawArc d)).1 else (r'.side (s'.rawArc d)).2) := by
  obtain ⟨f', cr', rest⟩ := s'
  change cr' = s.crossings at hc
  subst hc
  have hs := hside d
  refine ⟨?_, ?_⟩
  · change r'.name (quad (r'.corners.getD d.1 (0, 0, 0, 0)) d.2) =
      r'.name (if s.out d then (r'.side (s.rawArc d)).2 else (r'.side (s.rawArc d)).1)
    rw [hname, hname, hcor, hs]
    exact congrArg g (H d).1
  · change r'.name (quad (r'.corners.getD d.1 (0, 0, 0, 0)) (d.2 + 1)) =
      r'.name (if s.out d then (r'.side (s.rawArc d)).1 else (r'.side (s.rawArc d)).2)
    rw [hname, hname, hcor, hs]
    exact congrArg g (H d).2

/-- The regions seen by the darts are the sides of their arcs after an event that draws one
crossing, keeps the names of the regions and the sides of the arcs at the old darts, if the
regions at the four corners of the new crossing are the sides of the arcs at its four darts. -/
theorem RegionState.sideDart_of_crossings_eq_append {s s' : LinkState C} {r r' : RegionState}
    {a b : LinkStrand C} {o : Bool} {k : ℕ × ℕ × ℕ × ℕ}
    (hc : s'.crossings = s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)])
    (hcor : r'.corners = r.corners ++ [k]) (hlen : r.corners.length = s.crossings.length)
    (hname : r'.name = r.name)
    (hside : ∀ d : Fin s.crossings.length × ZMod 4, r'.side (s.rawArc d) = r.side (s.rawArc d))
    (H : ∀ d : Fin s.crossings.length × ZMod 4,
      r.kappa d = r.name (if s.out d then (r.side (s.rawArc d)).2 else (r.side (s.rawArc d)).1) ∧
        r.kappa (d.1, d.2 + 1) =
          r.name (if s.out d then (r.side (s.rawArc d)).1 else (r.side (s.rawArc d)).2))
    (h0 : r.name k.1 = r.name (if !a.2.2 then (r'.side a.1).2 else (r'.side a.1).1) ∧
      r.name k.2.1 = r.name (if !a.2.2 then (r'.side a.1).1 else (r'.side a.1).2))
    (h1 : r.name k.2.1 = r.name (if !b.2.2 then (r'.side b.1).2 else (r'.side b.1).1) ∧
      r.name k.2.2.1 = r.name (if !b.2.2 then (r'.side b.1).1 else (r'.side b.1).2))
    (h2 : r.name k.2.2.1 =
        r.name (if a.2.2 then (r'.side s.fresh).2 else (r'.side s.fresh).1) ∧
      r.name k.2.2.2 = r.name (if a.2.2 then (r'.side s.fresh).1 else (r'.side s.fresh).2))
    (h3 : r.name k.2.2.2 =
        r.name (if b.2.2 then (r'.side (s.fresh + 1)).2 else (r'.side (s.fresh + 1)).1) ∧
      r.name k.1 =
        r.name (if b.2.2 then (r'.side (s.fresh + 1)).1 else (r'.side (s.fresh + 1)).2))
    (d : Fin s'.crossings.length × ZMod 4) :
    r'.kappa d =
        r'.name (if s'.out d then (r'.side (s'.rawArc d)).2 else (r'.side (s'.rawArc d)).1) ∧
      r'.kappa (d.1, d.2 + 1) =
        r'.name (if s'.out d then (r'.side (s'.rawArc d)).1 else (r'.side (s'.rawArc d)).2) := by
  obtain ⟨f', cr', rest⟩ := s'
  change cr' = s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)] at hc
  subst hc
  obtain ⟨⟨c, hc⟩, i⟩ := d
  have hc' : c < (s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)]).length := hc
  rw [List.length_append, List.length_singleton] at hc'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
  · have hget : (s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)]).get ⟨c, hc⟩ =
        s.crossings.get ⟨c, hlt⟩ := by
      simp [List.getElem_append_left hlt]
    have hcorner : ∀ j : ZMod 4, r'.corner c j = r.corner c j := by
      intro j
      unfold RegionState.corner
      rw [hcor, List.getD_append _ _ _ _ (by omega)]
    have hs := hside (⟨c, hlt⟩, i)
    have hraw : LinkState.rawArc (f', s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)], rest)
        (⟨c, hc⟩, i) = s.rawArc (⟨c, hlt⟩, i) := by
      unfold LinkState.rawArc
      exact congrArg (fun K : LinkCrossing C => quad (K.1.1, K.2.1.1, K.2.2.1, K.2.2.2.1) i) hget
    have hout : LinkState.out (f', s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)], rest)
        (⟨c, hc⟩, i) = s.out (⟨c, hlt⟩, i) := by
      unfold LinkState.out
      exact congrArg
        (fun K : LinkCrossing C => quad (!K.1.2.2, !K.2.1.2.2, K.1.2.2, K.2.1.2.2) i) hget
    refine ⟨?_, ?_⟩
    · change r'.name (r'.corner c i) = _
      rw [hraw, hout, hcorner, hname, hs]
      exact (H (⟨c, hlt⟩, i)).1
    · change r'.name (r'.corner c (i + 1)) = _
      rw [hraw, hout, hcorner, hname, hs]
      exact (H (⟨c, hlt⟩, i)).2
  · have hget : (s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)]).get
        ⟨s.crossings.length, hc⟩ = (a, b, s.fresh, s.fresh + 1, o) := by
      simp
    have hcorner : ∀ j : ZMod 4, r'.corner s.crossings.length j = quad k j := by
      intro j
      unfold RegionState.corner
      rw [hcor, ← hlen]
      simp
    have hraw : LinkState.rawArc (f', s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)], rest)
        (⟨s.crossings.length, hc⟩, i) = quad (a.1, b.1, s.fresh, s.fresh + 1) i := by
      unfold LinkState.rawArc
      exact congrArg (fun K : LinkCrossing C => quad (K.1.1, K.2.1.1, K.2.2.1, K.2.2.2.1) i) hget
    have hout : LinkState.out (f', s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)], rest)
        (⟨s.crossings.length, hc⟩, i) = quad (!a.2.2, !b.2.2, a.2.2, b.2.2) i := by
      unfold LinkState.out
      exact congrArg
        (fun K : LinkCrossing C => quad (!K.1.2.2, !K.2.1.2.2, K.1.2.2, K.2.1.2.2) i) hget
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hnew : r.name (quad k i) = r.name (if quad (!a.2.2, !b.2.2, a.2.2, b.2.2) i then
          (r'.side (quad (a.1, b.1, s.fresh, s.fresh + 1) i)).2
        else (r'.side (quad (a.1, b.1, s.fresh, s.fresh + 1) i)).1) ∧
      r.name (quad k (i + 1)) = r.name (if quad (!a.2.2, !b.2.2, a.2.2, b.2.2) i then
          (r'.side (quad (a.1, b.1, s.fresh, s.fresh + 1) i)).1
        else (r'.side (quad (a.1, b.1, s.fresh, s.fresh + 1) i)).2) := by
      rcases key i with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    refine ⟨?_, ?_⟩
    · change r'.name (r'.corner s.crossings.length i) = _
      rw [hraw, hout, hcorner, hname]
      exact hnew.1
    · change r'.name (r'.corner s.crossings.length (i + 1)) = _
      rw [hraw, hout, hcorner, hname]
      exact hnew.2

/-- `Reach.side_row`, read side by side: the region on the left and the region on the right of
the arc of an open strand. -/
theorem Reach.name_side_row {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {j : ℕ} (hj : j < x.1.length) (hj' : j + 1 < r.row.length) :
    r.name (r.side (x.1[j]).1).1 = r.name (if (x.1[j]).2.2 then r.row[j] else r.row[j + 1]) ∧
      r.name (r.side (x.1[j]).1).2 =
        r.name (if (x.1[j]).2.2 then r.row[j + 1] else r.row[j]) := by
  have key := h.side_row hj
  rw [List.getD_eq_getElem _ _ (by omega : j < r.row.length), List.getD_eq_getElem _ _ hj'] at key
  cases hu : (x.1[j]).2.2
  · rw [hu] at key
    simpa using key
  · rw [hu] at key
    simpa using key

/-- An arc arrives at a crossing from below between the regions `P`, on the left of the
picture, and `Q`: the first of its two darts sees `P` and the next dart sees `Q`. -/
theorem name_eq_side_of_arrives {nm : ℕ → ℕ} {u : Bool} {P Q : ℕ} {s : ℕ × ℕ}
    (h1 : nm s.1 = nm (if u then P else Q)) (h2 : nm s.2 = nm (if u then Q else P)) :
    nm P = nm (if !u then s.2 else s.1) ∧ nm Q = nm (if !u then s.1 else s.2) := by
  cases u <;> simp_all

/-- An arc leaves a crossing upwards between the regions `A`, on the left of the picture, and
`B`: the first of its two darts sees `B` and the next dart sees `A`. -/
theorem name_eq_side_of_leaves (nm : ℕ → ℕ) (u : Bool) (A B : ℕ) :
    nm B = nm (if u then (if u then (A, B) else (B, A)).2 else (if u then (A, B) else (B, A)).1) ∧
      nm A =
        nm (if u then (if u then (A, B) else (B, A)).1 else (if u then (A, B) else (B, A)).2) := by
  cases u <;> simp

/-- The region seen by a dart is the side of its arc on the right of the strand that leaves the
crossing, and the next dart sees the other side. -/
theorem Reach.side_dart {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (d : Fin x.2.crossings.length × ZMod 4) :
    r.kappa d =
        r.name (if x.2.out d then (r.side (x.2.rawArc d)).2 else (r.side (x.2.rawArc d)).1) ∧
      r.kappa (d.1, d.2 + 1) =
        r.name (if x.2.out d then (r.side (x.2.rawArc d)).1 else (r.side (x.2.rawArc d)).2) := by
  induction h with
  | init => exact absurd d.1.2 (Nat.not_lt_zero _)
  | @step x r e h hfit ih =>
    have hrow := h.length_row
    cases e with
    | cross p o =>
      have hp : p + 1 < x.1.length := hfit
      obtain ⟨hc, -, hn, -, hcor, hS⟩ :=
        draw_regionStep_cross_of_lt o (x := x) (r := r) hp (by omega)
      have hfa : (x.1[p]).1 < x.2.fresh := h.strand_lt (List.getElem_mem _)
      have hfb : (x.1[p + 1]).1 < x.2.fresh := h.strand_lt (List.getElem_mem _)
      have hA := h.name_side_row (j := p) (by omega) (by omega)
      have hB := h.name_side_row (j := p + 1) (by omega) (by omega)
      have hSlt : ∀ n < x.2.fresh, ((cross p o).regionStep x r).side n = r.side n := by
        intro n hn
        rw [hS, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      refine RegionState.sideDart_of_crossings_eq_append hc hcor h.length_corners hn
        (fun d => hSlt _ (h.rawArc_lt d)) ih ?_ ?_ ?_ ?_ d
      · rw [hSlt _ hfa]
        exact name_eq_side_of_arrives hA.1 hA.2
      · rw [hSlt _ hfb]
        exact name_eq_side_of_arrives hB.1 hB.2
      · rw [hS, Function.update_of_ne (by omega), Function.update_self]
        exact name_eq_side_of_leaves r.name _ _ _
      · rw [hS, Function.update_self]
        exact name_eq_side_of_leaves r.name _ _ _
    | curl p o =>
      have hp : p < x.1.length := hfit
      obtain ⟨hc, -, hn, -, hcor, hS⟩ :=
        draw_regionStep_curl_of_lt o (x := x) (r := r) hp (by omega)
      have hfa : (x.1[p]).1 < x.2.fresh := h.strand_lt (List.getElem_mem _)
      have hA := h.name_side_row (j := p) (by omega) (by omega)
      have hSlt : ∀ n < x.2.fresh, ((curl p o).regionStep x r).side n = r.side n := by
        intro n hn
        rw [hS, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      refine RegionState.sideDart_of_crossings_eq_append hc hcor h.length_corners hn
        (fun d => hSlt _ (h.rawArc_lt d)) ih ?_ ?_ ?_ ?_ d
      · rw [hSlt _ hfa]
        exact name_eq_side_of_arrives hA.1 hA.2
      · rw [hS, Function.update_of_ne (by omega), Function.update_self]
        cases (x.1[p]).2.2 <;> simp
      · rw [hS, Function.update_of_ne (by omega), Function.update_self]
        exact name_eq_side_of_leaves r.name _ _ _
      · rw [hS, Function.update_self]
        exact name_eq_side_of_leaves r.name _ _ _
    | cup p V =>
      have hp : p ≤ x.1.length := hfit
      obtain ⟨hn, -, hcor, hS⟩ := regionStep_cup_of_lt V x (r := r) (p := p) (by omega)
      refine RegionState.sideDart_of_crossings_eq (s := x.2) rfl hcor ?_ (fun n => n)
        (fun a => by rw [hn]) ih d
      intro d
      rw [hS]
      exact Function.update_of_ne (h.rawArc_lt d).ne _ _
    | cap p =>
      have hp := lt_length_of_fits_cap hfit
      obtain ⟨hc, -, -, hcor, hS, g, hg⟩ :=
        draw_regionStep_cap_of_lt (x := x) (r := r) hp (by omega)
      exact RegionState.sideDart_of_crossings_eq hc hcor (fun d => by rw [hS]) g hg ih d

/-! ### Every region is a side of an arc -/

/-- A picture without arcs is the empty picture: it has no open strands, and its regions are
those of the start. -/
theorem Reach.eq_init_of_fresh_eq_zero {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (h0 : x.2.fresh = 0) : x.1 = [] ∧ r = RegionState.init := by
  induction h with
  | init => exact ⟨rfl, rfl⟩
  | @step x r e h hfit ih =>
    have hle : x.2.fresh ≤ (e.draw x).2.fresh := fresh_le_drawAll [e] x
    obtain ⟨hx, -⟩ := ih (by omega)
    cases e with
    | cross p o =>
      have hp : p + 1 < x.1.length := hfit
      rw [hx] at hp
      exact absurd hp (by simp)
    | curl p o =>
      have hp : p < x.1.length := hfit
      rw [hx] at hp
      exact absurd hp (by simp)
    | cup p V =>
      have hf : ((SweepEvent.cup p V).draw x).2.fresh = x.2.fresh + 1 := rfl
      omega
    | cap p =>
      have hp := lt_length_of_fits_cap hfit
      rw [hx] at hp
      exact absurd hp (by simp)

/-- Every region is a side of an arc, once an arc has been drawn. -/
theorem Reach.exists_side {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {a : ℕ} (ha : a < r.fresh) :
    (x.2.fresh = 0 ∧ a = 0) ∨
      ∃ b < x.2.fresh, r.name a = r.name (r.side b).1 ∨ r.name a = r.name (r.side b).2 := by
  induction h generalizing a with
  | init => exact Or.inl ⟨rfl, Nat.lt_one_iff.mp ha⟩
  | @step x r e h hfit ih =>
    have hrow := h.length_row
    cases e with
    | cross p o =>
      have hp : p + 1 < x.1.length := hfit
      obtain ⟨-, hf, hn, hr', -, hS⟩ :=
        draw_regionStep_cross_of_lt o (x := x) (r := r) hp (by omega)
      have hfa : (x.1[p]).1 < x.2.fresh := h.strand_lt (List.getElem_mem _)
      right
      rw [hf, hn]
      rw [hr'] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · rcases ih hlt with ⟨h0, -⟩ | ⟨b, hb, hb'⟩
        · omega
        · refine ⟨b, by omega, ?_⟩
          rw [hS, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hb'
      · refine ⟨x.2.fresh, by omega, ?_⟩
        rw [hS, Function.update_of_ne (by omega), Function.update_self]
        cases (x.1[p]).2.2 <;> simp
    | curl p o =>
      have hp : p < x.1.length := hfit
      obtain ⟨-, hf, hn, hr', -, hS⟩ :=
        draw_regionStep_curl_of_lt o (x := x) (r := r) hp (by omega)
      have hfa : (x.1[p]).1 < x.2.fresh := h.strand_lt (List.getElem_mem _)
      right
      rw [hf, hn]
      rw [hr'] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · rcases ih hlt with ⟨h0, -⟩ | ⟨b, hb, hb'⟩
        · omega
        · refine ⟨b, by omega, ?_⟩
          rw [hS, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hb'
      · refine ⟨x.2.fresh, by omega, ?_⟩
        rw [hS, Function.update_of_ne (by omega), Function.update_self]
        cases (x.1[p]).2.2 <;> simp
    | cup p V =>
      have hp : p ≤ x.1.length := hfit
      obtain ⟨hn, hr', -, hS⟩ := regionStep_cup_of_lt V x (r := r) (p := p) (by omega)
      have hf : ((SweepEvent.cup p V).draw x).2.fresh = x.2.fresh + 1 := rfl
      right
      rw [hf, hn]
      rw [hr'] at ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · rcases ih hlt with ⟨h0, rfl⟩ | ⟨b, hb, hb'⟩
        · obtain ⟨hx0, rfl⟩ := h.eq_init_of_fresh_eq_zero h0
          have hp0 : p = 0 := by
            rw [hx0] at hp
            simpa using hp
          subst hp0
          refine ⟨x.2.fresh, by omega, Or.inl ?_⟩
          rw [hS, Function.update_self]
          rfl
        · exact ⟨b, by omega, by rw [hS, Function.update_of_ne (by omega)]; exact hb'⟩
      · exact ⟨x.2.fresh, by omega, Or.inr (by rw [hS, Function.update_self])⟩
    | cap p =>
      have hp := lt_length_of_fits_cap hfit
      obtain ⟨-, hf, hr', -, hS, g, hg⟩ :=
        draw_regionStep_cap_of_lt (x := x) (r := r) hp (by omega)
      rw [hr'] at ha
      rw [hf, hS]
      rcases ih ha with h0 | ⟨b, hb, hb'⟩
      · exact Or.inl h0
      · refine Or.inr ⟨b, hb, ?_⟩
        rw [hg, hg, hg]
        exact hb'.imp (congrArg g) (congrArg g)

end RibbonDiagramB

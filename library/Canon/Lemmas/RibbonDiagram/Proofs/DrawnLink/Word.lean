/-
Closed sweeps as sliced diagrams: their link diagrams and their colours.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Diagram.SlicedClosureCode
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnColours
import Canon.Lemmas.CGP.Sweep.Colour
import Canon.Lemmas.RibbonDiagram.Proofs.DrawnLink.Labels

/-!
# Sweeps as sliced diagrams

An elementary event of a sweep is one slice of a sliced diagram, except for a curl, which is a
minimum, a crossing and a maximum.  So a sweep is a sliced diagram.  Of a closed sweep both the
picture (`RibbonDiagramB.linkCode`) and the sliced diagram (`Canon.SlicedTangle.linkDiagram`) have a
combinatorial link diagram, and here the two are shown to be the same.  The picture names the arcs
between its crossings, and these names are labels that the code of the sliced diagram keeps.

## Main definitions

* `RibbonDiagramB.Sweep.sliced`: a sweep as a sliced diagram.

## Main results

* `RibbonDiagramB.Sweep.toLinkDiagram_linkCode`: the two link diagrams of a closed sweep.
* `RibbonDiagramB.Sweep.crossingLabels_sliced`: the colours of the strands at the crossings.
-/

universe v u

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.SlicedTangle.PartialCode

namespace RibbonDiagramB

variable {C : Type u}

/-! ### Sweeps as words of slices -/

/-- The slices of an elementary event of a sweep, from below to above.  A curl is a minimum on the
right of the strand, the crossing of the strand with itself and a maximum. -/
def SweepStep.word : {r r' : List (C × Bool)} → SweepStep C r r' → List (Slice C (NoCoupon C))
  | _, _, .cup V r => [⟨[], .cup (V, true), r⟩]
  | _, _, .cap V r => [⟨[], .cap (V, false), r⟩]
  | _, _, .cross o a b r => [⟨[], .crossing a b !o, r⟩]
  | _, _, .curl o a r => [⟨[a], .cup a, r⟩, ⟨[], .crossing a a !o, (a.1, !a.2) :: r⟩,
      ⟨[a], .cap a, r⟩]
  | _, _, .shift x t => (word t).map (Slice.whisker · [x] [])

/-- The slices of an event lead from its source row to its target row. -/
theorem SweepStep.isPath_word : ∀ {r r' : List (C × Bool)} (t : SweepStep C r r'),
    IsPath r t.word r'
  | _, _, .cup V r => ⟨rfl, rfl⟩
  | _, _, .cap V r => ⟨rfl, rfl⟩
  | _, _, .cross o a b r => ⟨rfl, rfl⟩
  | _, _, .curl o a r => ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .shift x t => by simpa [word] using (isPath_word t).whisker [x] []

/-- A sweep as a sliced diagram. -/
def Sweep.sliced : {r r' : List (C × Bool)} → Sweep C r r' → SlicedTangle C (NoCoupon C) r r'
  | _, _, .nil r => .id r
  | _, _, .cons t S => ⟨t.word ++ S.sliced.slices, t.isPath_word.append S.sliced.isPath⟩

/-- The colours at the crossing of an event, the upper strand first. -/
private theorem SweepStep.crossingLabels_word : ∀ {r r' : List (C × Bool)} (t : SweepStep C r r'),
    t.word.filterMap Slice.crossingLabels =
      t.crossingData.map fun k => if k.2.2 then (k.2.1.1, k.1.1) else (k.1.1, k.2.1.1)
  | _, _, .cup _ _ => rfl
  | _, _, .cap _ _ => rfl
  | _, _, .cross o _ _ _ => by cases o <;> rfl
  | _, _, .curl o _ _ => by cases o <;> rfl
  | _, _, .shift _ t => List.filterMap_map.trans t.crossingLabels_word

/-- The colours at the crossings of a sweep, the upper strand first. -/
theorem Sweep.crossingLabels_eq_map : ∀ {r r' : List (C × Bool)} (S : Sweep C r r'),
    S.sliced.crossingLabels =
      S.crossingData.map fun k => if k.2.2 then (k.2.1.1, k.1.1) else (k.1.1, k.2.1.1)
  | _, _, .nil _ => rfl
  | _, _, .cons t S => List.filterMap_append.trans ((congrArg₂ (· ++ ·) t.crossingLabels_word
      S.crossingLabels_eq_map).trans List.map_append.symm)

/-! ### The names of the arcs -/

/-- The arcs at the slots of a crossing, slot `0` being the incoming end of the lower strand. -/
private def slotArcs (k : LinkCrossing C) (q : Fin 4) : ℕ :=
  ![k.2.1.1, k.2.2.1, k.2.2.2.1, k.1.1] (q + firstSlot k.1.2 k.2.1.2 !k.2.2.2.2)

/-- The slots of a crossing are its darts, counted from the incoming end of the lower strand. -/
private theorem quad_eq_slotArcs (k : LinkCrossing C) (q : Fin 4) :
    quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1)
      ((bif decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == k.2.2.2.2 then
        (bif !k.1.2.2 then (2 : ZMod 4) else 0) else (bif !k.2.1.2.2 then 3 else 1)) +
          ZMod.finEquiv 4 q) = slotArcs k q := by
  obtain ⟨⟨_, _, a⟩, ⟨_, _, b⟩, _, _, o⟩ := k
  cases a <;> cases b <;> cases o <;> fin_cases q <;> rfl

/-- The name of the arc at a slot of a crossing or at an open strand of a picture. -/
private def arcName (x : List (LinkStrand C) × LinkState C) : Place → ℕ
  | .inl (c, q) => x.2.name ((x.2.crossings.map slotArcs).getD c (fun _ => 0) q)
  | .inr j => x.2.name ((x.1.map Prod.fst).getD j 0)

/-- A partial code is that of a picture: the signs of the crossings are those of the picture, no
circle is free, and two places are joined only when one arc ends at both. -/
private structure Draws {t : List (TangleEnd C)} (x : List (LinkStrand C) × LinkState C)
    (p : PartialCode ([] : List (TangleEnd C)) t) : Prop where
  signs : p.signs = x.2.crossings.map fun k => crossingIsPositive k.1.2 k.2.1.2 !k.2.2.2.2
  free : p.numFree = 0
  keeps : p.Keeps (arcName x)

private theorem Draws.num {t : List (TangleEnd C)} {x : List (LinkStrand C) × LinkState C}
    {p : PartialCode ([] : List (TangleEnd C)) t} (h : Draws x p) :
    p.1 = x.2.crossings.length := by
  simpa [PartialCode.signs] using congrArg List.length h.signs

private theorem Draws.cast {T T' : List (TangleEnd C)} (e : T = T')
    {p : PartialCode ([] : List (TangleEnd C)) T} {x : List (LinkStrand C) × LinkState C}
    (h : Draws x p) : Draws x (e ▸ p : PartialCode ([] : List (TangleEnd C)) T') := by
  subst e
  exact h

private theorem joins_cast {T T' : List (TangleEnd C)} (e : T = T')
    {p : PartialCode ([] : List (TangleEnd C)) T} {x y : Place} (h : p.Joins x y) :
    (e ▸ p : PartialCode ([] : List (TangleEnd C)) T').Joins x y := by
  subst e
  exact h

variable {pre post : List (LinkStrand C)} {a b : LinkStrand C} {s : LinkState C}
  {L R : List (TangleEnd C)}

private theorem Draws.congr {T : List (TangleEnd C)}
    {p : PartialCode ([] : List (TangleEnd C)) T} {l l' : List (LinkStrand C)}
    (h : Draws (l, s) p) (e : l = l') : Draws (l', s) p := e ▸ h

private theorem row_left {j : ℕ} (hj : j < pre.length) (l l' : List (LinkStrand C)) :
    ((pre ++ l).map Prod.fst).getD j 0 = ((pre ++ l').map Prod.fst).getD j 0 := by
  rw [List.map_append, List.map_append, List.getD_append _ _ _ _ (by simpa using hj),
    List.getD_append _ _ _ _ (by simpa using hj)]

private theorem row_right (i : ℕ) (l : List (LinkStrand C)) :
    ((pre ++ l).map Prod.fst).getD (pre.length + i) 0 = (l.map Prod.fst).getD i 0 := by
  rw [List.map_append, List.getD_append_right _ _ _ _ (by simp), List.length_map,
    Nat.add_sub_cancel_left]

/-- A crossing, above which the strands go on as the arcs `n` and `n'`. -/
private theorem Draws.addCrossing
    {p : PartialCode ([] : List (TangleEnd C)) (L ++ ([a.2, b.2] ++ R))}
    (h : Draws (pre ++ a :: b :: post, s) p) (hL : L.length = pre.length) (o : Bool)
    (m n n' : ℕ) :
    Draws (pre ++ (n', b.2) :: (n, a.2) :: post,
      (m, s.crossings ++ [(a, b, n, n', o)], s.name, s.circles, s.ok))
      (p.addCrossing L R a.2 b.2 !o) := by
  have hnum : p.1 = s.crossings.length := h.num
  have hlast : ∀ i, arcName (pre ++ (n', b.2) :: (n, a.2) :: post,
      (m, s.crossings ++ [(a, b, n, n', o)], s.name, s.circles, s.ok))
        (.inl (p.1, i - firstSlot a.2 b.2 !o)) = s.name (![b.1, n, n', a.1] i) := fun i => by
    simp [arcName, hnum, LinkState.crossings, LinkState.name, slotArcs]
  refine ⟨?_, ?_, h.keeps.addCrossing _ (fun x hx => ?_) ?_ ?_⟩
  · rw [signs_addCrossing, h.signs]
    simp [LinkState.crossings]
  · rw [numFree_addCrossing, h.free]
  · rcases x with ⟨c, q⟩ | j
    · have hc : c < s.crossings.length := hnum ▸ hx
      refine congrArg (fun f : Fin 4 → ℕ => s.name (f q)) ?_
      exact (congrArg (List.getD · c _) List.map_append).trans
        (List.getD_append _ _ _ _ (by simpa using hc))
    · simp only [crossingShift, hL]
      split_ifs with hj hj'
      · subst hj
        rw [hlast]
        simp [arcName]
      · subst hj'
        rw [hlast]
        simp [arcName]
      · refine congrArg s.name ?_
        rcases lt_or_ge j pre.length with hlt | hge
        · exact row_left hlt _ _
        · obtain ⟨i, rfl⟩ : ∃ i, j = pre.length + (i + 2) := ⟨j - pre.length - 2, by omega⟩
          exact (row_right _ _).trans (row_right (i + 2) (a :: b :: post)).symm
  · rw [hlast]
    simp [arcName, LinkState.name, hL]
  · rw [hlast]
    simp [arcName, LinkState.name, hL]

/-- A minimum, whose two ends belong to the arc `n`. -/
private theorem Draws.addCup {p : PartialCode ([] : List (TangleEnd C)) (L ++ ([] ++ R))}
    (h : Draws (pre ++ post, s) p) (hL : L.length = pre.length) (c : TangleEnd C) (m n : ℕ) :
    Draws (pre ++ (n, c) :: (n, c.flip) :: post,
      (m, s.crossings, s.name, s.circles, s.ok)) (p.addCup L R c) := by
  obtain ⟨h₁, h₂⟩ := signs_addCup L R c p
  refine ⟨h₁.trans h.signs, h₂.trans h.free, h.keeps.addCup (fun x hx => ?_) ?_⟩
  · rcases x with ⟨c, q⟩ | j
    · rfl
    · refine congrArg s.name ?_
      simp only [hL]
      split_ifs with hj
      · exact row_left hj _ _
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
        exact (row_right (i + 2) _).trans (row_right i _).symm
  · simp [arcName, hL]

/-- A maximum over two points that are not joined below it; the new names of the arcs agree on the
arcs of these two points. -/
private theorem Draws.addCap {c : TangleEnd C}
    {p : PartialCode ([] : List (TangleEnd C)) (L ++ ([c, c.flip] ++ R))}
    (h : Draws (pre ++ a :: b :: post, s) p) (hL : L.length = pre.length)
    (hp : ¬ p.Joins (.inr pre.length) (.inr (pre.length + 1))) {g : ℕ → ℕ}
    (hg : g (s.name a.1) = g (s.name b.1)) :
    Draws (pre ++ post, (s.fresh, s.crossings, fun n => g (s.name n), s.circles, s.ok))
      (p.addCap L R c) := by
  refine ⟨(signs_addCap _ _ _ p).trans h.signs, ?_, h.keeps.addCap (g := g)
    (fun x hx h0 h1 => ?_) ?_⟩
  · obtain ⟨y, hy⟩ := IsPlace.exists_joins (p := p) (x := .inr pre.length)
      (by simp [IsPlace, hL])
    refine (numFree_addCap_of_joins_ne _ _ _ (y := y) (by simpa [hL] using hy) ?_ ?_).trans h.free
    · simpa [hL] using (joins_ne hy).symm
    · rintro rfl
      exact hp (by simpa [hL] using hy)
  · rcases x with ⟨c, q⟩ | j
    · rfl
    · refine congrArg (fun n => g (s.name n)) ?_
      simp only [hL, ne_eq, Sum.inr.injEq] at h0 h1 ⊢
      split_ifs with hj
      · exact row_left hj _ _
      · obtain ⟨i, rfl⟩ : ∃ i, j = pre.length + (i + 2) := ⟨j - pre.length - 2, by omega⟩
        exact (row_right i _).trans (row_right (i + 2) (a :: b :: post)).symm
  · simpa [arcName, hL] using hg

/-- The picture after an event of a sweep, performed beside the strands `pre`, and the code after
its slices. -/
private theorem SweepStep.draws : ∀ {r r' : List (C × Bool)} (t : SweepStep C r r')
    {pre l : List (LinkStrand C)} {s : LinkState C} {reg : RegionState}, l.map Prod.snd = r →
    Reach (pre ++ l, s) reg → ∀ {L T U : List (TangleEnd C)} {w : List (Slice C (NoCoupon C))},
    L.length = pre.length → w = t.word.map (Slice.whisker · L []) → ∀ (h : IsPath T w U)
    {p : PartialCode ([] : List (TangleEnd C)) T}, Draws (pre ++ l, s) p →
    Draws ((t.event pre.length).draw (pre ++ l, s)) (addWord w h p)
  | _, _, .cup V r, pre, l, s, reg, hl, hreach, L, T, U, w, hL, hw, h, p, hp => by
    obtain rfl : w = [⟨L, .cup (V, true), r⟩] := by simpa [word, Slice.whisker] using hw
    rw [show (SweepStep.cup V r).event pre.length = .cup pre.length V from rfl,
      SweepEvent.draw_cup_append]
    exact .cast h.2 ((Draws.cast h.1.symm hp).addCup hL (V, true) _ _)
  | _, _, .cap V r, pre, l, s, reg, hl, hreach, L, T, U, w, hL, hw, h, p, hp => by
    obtain ⟨a, l, rfl, ha, hl⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨b, l, rfl, hb, rfl⟩ := List.map_eq_cons_iff.1 hl
    obtain rfl : w = [⟨L, .cap (V, false), l.map Prod.snd⟩] := by
      simpa [word, Slice.whisker] using hw
    rw [show (SweepStep.cap V (l.map Prod.snd)).event pre.length = .cap pre.length from rfl,
      SweepEvent.draw_cap_append]
    have hne : s.name a.1 ≠ s.name b.1 := fun e => by
      have := ((List.pairwise_cons.1 (List.pairwise_append.1 hreach.pairwise_up).2.1).1 b
        List.mem_cons_self e).1
      simp [ha] at this
    rw [if_neg hne]
    refine .cast h.2 ((Draws.cast h.1.symm hp).addCap hL (fun hj => hne ?_)
      (g := fun n => if n = s.name b.1 then s.name a.1 else n) (by simp))
    simpa [arcName] using (Draws.cast h.1.symm hp).keeps _ _ hj
  | _, _, .cross o x y r, pre, l, s, reg, hl, hreach, L, T, U, w, hL, hw, h, p, hp => by
    obtain ⟨a, l, rfl, rfl, hl'⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨b, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hl'
    obtain rfl : w = [⟨L, .crossing a.2 b.2 !o, l.map Prod.snd⟩] := by
      simpa [word, Slice.whisker] using hw
    rw [show (SweepStep.cross o a.2 b.2 (l.map Prod.snd)).event pre.length =
      .cross pre.length o from rfl, SweepEvent.draw_cross_append]
    exact .cast h.2 ((Draws.cast h.1.symm hp).addCrossing hL o _ _ _)
  | _, _, .curl o x r, pre, l, s, reg, hl, hreach, L, T, U, w, hL, hw, h, p, hp => by
    obtain ⟨a, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hl
    obtain rfl : w = [⟨L ++ [a.2], .cup a.2, l.map Prod.snd⟩,
        ⟨L, .crossing a.2 a.2 !o, (a.2.1, !a.2.2) :: l.map Prod.snd⟩,
        ⟨L ++ [a.2], .cap a.2, l.map Prod.snd⟩] := by
      simpa [word, Slice.whisker] using hw
    rw [show (SweepStep.curl o a.2 (l.map Prod.snd)).event pre.length =
      .curl pre.length o from rfl, SweepEvent.draw_curl_append]
    have h₁ := ((Draws.cast h.1.symm (hp.congr (l' := (pre ++ [a]) ++ l) (by simp))).addCup
      (by simp [hL]) a.2 (s.fresh + 2) s.fresh).congr (List.append_assoc pre [a] _)
    have h₂ := ((Draws.cast h.2.1.symm h₁).addCrossing hL o (s.fresh + 2) s.fresh
      (s.fresh + 1)).congr (List.append_assoc pre [(s.fresh + 1, a.2)] _).symm
    refine .cast h.2.2.2 (((Draws.cast h.2.2.1.symm h₂).addCap (by simp [hL]) (fun hj => ?_)
      (g := fun n => n) rfl).congr (List.append_assoc pre [(s.fresh + 1, a.2)] l))
    rw [show (pre ++ [(s.fresh + 1, a.2)]).length = L.length + 1 by simp [hL]] at hj
    have := hj.unique (joins_cast h.2.2.1.symm (joins_addCrossing_left L _ a.2 a.2 (!o) _).2)
    simp at this
  | _, _, .shift x t, pre, l, s, reg, hl, hreach, L, T, U, w, hL, hw, h, p, hp => by
    obtain ⟨a, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hl
    have := t.draws (pre := pre ++ [a]) (l := l) (s := s) (reg := reg) rfl
      (by simpa using hreach) (L := L ++ [a.2]) (by simp [hL])
      (hw.trans (by simp [word, Slice.whisker_whisker])) h (hp.congr (by simp))
    rwa [List.length_append, List.append_assoc] at this

/-- The picture after a sweep and the code after its slices. -/
private theorem Sweep.draws : ∀ {r r' : List (C × Bool)} (S : Sweep C r r')
    {x : List (LinkStrand C) × LinkState C} {reg : RegionState}, x.1.map Prod.snd = r →
    Reach x reg → SweepEvent.AllFit S.events x →
    ∀ {p : PartialCode ([] : List (TangleEnd C)) r}, Draws x p →
    Draws (SweepEvent.drawAll S.events x) (addWord S.sliced.slices S.sliced.isPath p)
  | _, _, .nil r, x, reg, hl, hreach, hfit, p, hp => hp
  | _, _, .cons t S, x, reg, hl, hreach, hfit, p, hp => by
    obtain ⟨l', h₁, h₂, -⟩ := t.draw_event [] x.1 x.2 hl
    have := S.draws ((congrArg (List.map Prod.snd) h₁).trans h₂) (hreach.step _ hfit.1) hfit.2
      (t.draws (pre := []) hl hreach (L := []) rfl (by simp) t.isPath_word hp)
    rwa [← PartialCode.addWord_append] at this

/-- In a finished picture an arc joins the two darts at which it ends. -/
private theorem edge_eq_of_arcAt_eq (h : LinkPicture.Paired s 0)
    {d e : Fin s.crossings.length × ZMod 4} (hde : d ≠ e) (hc : s.arcAt d = s.arcAt e) :
    s.edge e = d := by
  obtain ⟨-, h2, h3⟩ := LinkPicture.edge_spec h e
  refine LinkPicture.dart_eq_of_paired h (h2.trans hc.symm) (h3.trans ?_)
  by_contra hne
  refine hde (LinkPicture.dart_eq_of_paired h hc ?_)
  revert hne
  cases s.out d <;> cases s.out e <;> simp

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The link diagram of a closed sweep**: the oriented link diagram that the sweep draws is the
link diagram of its slices, with the crossings in the same order. -/
theorem Sweep.toLinkDiagram_linkCode (S : Sweep C [] []) {P : Diagram.PD} {o : P.Orientation}
    {c : P.Component → C} (h : S.diagram.linkCode = some ⟨P, o, c⟩) :
    P.toLinkDiagram o = S.sliced.linkDiagram := by
  have hloops := S.loops_eq_zero h
  obtain ⟨s, h₁, h₂, hχ, h₃, hfit, hdraw, hX, -⟩ := S.exists_finished h
  cases hX
  have hd := S.draws rfl Reach.init hfit (p := PartialCode.initial [])
    ⟨rfl, rfl, fun x y hxy => by
      have := hxy.isPlace
      rcases x with ⟨c, q⟩ | j
      · exact absurd this (Nat.not_lt_zero _)
      · exact absurd this (Nat.not_lt_zero _)⟩
  have hp : LinkPicture.Paired s 0 := by
    have := reach_drawAll (C := C) Reach.init S.events hfit
    rw [hdraw] at this
    exact this.paired
  rw [hdraw] at hd
  refine (linkDiagram_eq_of_joins S.sliced _ (hd.signs.trans ?_) (hd.free.trans hloops.symm)
    fun x => ?_).symm
  · rw [← List.ofFn_get s.crossings, List.map_ofFn]
    refine congrArg List.ofFn (funext fun c => ?_)
    have key : ∀ a b o : Bool, ((!o) == (a == b)) =
        (((!a) == !b) != (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == o)) := by decide
    exact key _ _ _
  · have harc : ∀ y, s.arcAt ((s.diagram h₁ h₂ hχ).slotDart (s.orientation h₁ h₂ hχ h₃) y) =
        arcName ([], s) (.inl (y.1.1, y.2)) := fun y => by
      refine congrArg s.name (Eq.trans (quad_eq_slotArcs (s.crossings.get y.1) y.2)
        (congrFun ?_ y.2))
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact y.1.2), List.getElem_map]
      rfl
    obtain ⟨y, hy⟩ := IsPlace.exists_joins
      (p := addWord S.sliced.slices S.sliced.isPath (PartialCode.initial []))
      (x := .inl (x.1.1, x.2)) (show x.1.1 < _ from hd.num ▸ x.1.2)
    have hpl := hy.symm.isPlace
    rcases y with ⟨c, q⟩ | j
    · have hc : c < s.crossings.length := hd.num ▸ hpl
      have he : s.edge ((s.diagram h₁ h₂ hχ).slotDart (s.orientation h₁ h₂ hχ h₃) x) =
          (s.diagram h₁ h₂ hχ).slotDart (s.orientation h₁ h₂ hχ h₃) (⟨c, hc⟩, q) := by
        refine edge_eq_of_arcAt_eq hp (fun e => PartialCode.joins_ne hy ?_) ?_
        · exact congrArg (fun z : Fin _ × Fin 4 => (Sum.inl (z.1.1, z.2) : Place))
            (Equiv.injective _ e).symm
        · exact (harc _).trans ((hd.keeps _ _ hy).symm.trans (harc x).symm)
      rw [show ((s.diagram h₁ h₂ hχ).toLinkDiagram (s.orientation h₁ h₂ hχ h₃)).edge x =
        (⟨c, hc⟩, q) from (Equiv.symm_apply_eq _).2 he]
      exact hy
    · exact absurd hpl (Nat.not_lt_zero _)

/-- The colours of the two strands at a crossing of the link diagram that a closed sweep draws, the
upper strand first, are the labels at the same crossing of its slices. -/
theorem Sweep.crossingLabels_sliced (S : Sweep C [] []) {P : Diagram.PD} {o : P.Orientation}
    {c : P.Component → C} (h : S.diagram.linkCode = some ⟨P, o, c⟩) (x : P.Crossing) :
    S.sliced.crossingLabels[x.1]? = some (c (P.componentOf (P.slotDart o (x, 1))),
      c (P.componentOf (P.slotDart o (x, 0)))) := by
  obtain ⟨k, hk, hspec⟩ := S.exists_crossings h
  obtain ⟨hodd, -, hc⟩ := hspec x
  rw [S.crossingLabels_eq_map, ← hk, List.map_ofFn, List.getElem?_ofFn, dif_pos x.2]
  have key : ∀ (w w' : C) (b u v : Bool),
      (if b then (w', w) else (w, w')) =
        (quad (w, w', w, w') ((bif b then (bif u then (2 : ZMod 4) else 0) else
          (bif v then 3 else 1)) + ZMod.finEquiv 4 1),
        quad (w, w', w, w') ((bif b then (bif u then (2 : ZMod 4) else 0) else
          (bif v then 3 else 1)) + ZMod.finEquiv 4 0)) := fun w w' b u v => by
    cases b <;> cases u <;> cases v <;> rfl
  exact congrArg some ((key _ _ _ (o.out (x, 0)) (o.out (x, 1))).trans
    (hodd ▸ congrArg₂ Prod.mk (hc _).symm (hc _).symm))

end RibbonDiagramB

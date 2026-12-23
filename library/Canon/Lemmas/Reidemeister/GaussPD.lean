/-
From moves on signed Gauss codes to Reidemeister moves on their diagram codes.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Reidemeister.GaussCodePD
import Canon.Lemmas.Reidemeister.GaussMoves

/-!
# Moves on signed Gauss codes are Reidemeister moves on their diagrams

The diagram code `Reidemeister.GaussCode.toPD` of a planar signed Gauss code turns the removal of a
crossing into pulling the two strands straight through it, and the local configurations of
`Canon.Lemmas.Reidemeister.GaussMoves` into the faces by which the Reidemeister moves of
`Diagram.PD` are recognised.

* `Reidemeister.GaussCode.toPD_straightened`, `Reidemeister.GaussCode.toPD_closedStrands`: pulling
  strands straight in the diagram is the removal of crossings from the code.
* `Reidemeister.GaussCode.Embeds.erases`: a code read on a part of the crossings of another one,
  the others being removed, gives a diagram with these crossings erased.
* `Reidemeister.GaussCode.IsKink.isOmega1`, `Reidemeister.GaussCode.IsBigon.isOmega2`,
  `Reidemeister.GaussCode.IsTriangle.isOmega3`: removing a kink, removing a bigon and the triangle
  move are moves of the first, second and third kind on the diagrams.
* `Reidemeister.GaussCode.trianglePerm_edge_toPD`: moving a strand across a face with three sides
  of the diagram of a signed Gauss code gives the arcs of the code with the passages at the ends
  of each side exchanged.
-/

namespace Reidemeister

namespace GaussCode

variable {n : ℕ}

/-- Different passages have different arrival darts. -/
theorem inDart_injective (G : GaussCode (Fin n)) : Function.Injective G.inDart := by
  intro p p' h
  have h' := congrArg dartPassage h
  simpa using h'

/-- Different passages have different departure darts. -/
theorem outDart_injective (G : GaussCode (Fin n)) : Function.Injective G.outDart := by
  intro p p' h
  have h' := congrArg dartPassage h
  simpa using h'

/-- Every dart is the arrival dart or the departure dart of a passage. -/
theorem exists_inDart_or_outDart (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) :
    (∃ p, d = G.inDart p) ∨ ∃ p, d = G.outDart p := by
  cases h : G.dartOut d
  · exact Or.inl ⟨_, (G.inDart_dartPassage d h).symm⟩
  · exact Or.inr ⟨_, (G.outDart_dartPassage d h).symm⟩

/-- The arcs of a signed Gauss code are determined by the signs and the successor permutation. -/
theorem edge_congr {G G' : GaussCode (Fin n)} (hs : G'.sgn = G.sgn) (hn : G'.nxt = G.nxt) :
    G'.edge = G.edge := by
  funext d
  unfold edge dartOut inDart outDart
  rw [hs, hn]

/-- Cutting out of the arcs of a signed Gauss code the arrival dart and the departure dart of a
passage `q` gives the arcs of the code in which `q` is skipped. -/
theorem detach_edge_inDart_outDart (G G' : GaussCode (Fin n)) (q : Fin n × Bool)
    (hs : G'.sgn = G.sgn) (hn : G'.nxt = skipPoint G.nxt q) :
    Diagram.detach G.edge (G.inDart q) (G.outDart q) = G'.edge := by
  have hin : ∀ p, G'.inDart p = G.inDart p := fun p => by simp [inDart, hs]
  have hout : ∀ p, G'.outDart p = G.outDart p := fun p => by simp [outDart, hs]
  have hsymm : ∀ p, (skipPoint G.nxt q).symm p = G.nxt.symm (Equiv.swap q (G.nxt q) p) := by
    intro p
    rw [Equiv.symm_apply_eq]
    simp [skipPoint]
  funext d
  unfold Diagram.detach
  rw [edge_outDart]
  rcases G.exists_inDart_or_outDart d with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [G.inDart_injective.swap_apply, edge_inDart,
      Equiv.swap_apply_of_ne_of_ne (G.inDart_ne_outDart _ _).symm (G.inDart_ne_outDart _ _).symm,
      ← hin p, edge_inDart, hout, hn, hsymm]
  · rw [Equiv.swap_apply_of_ne_of_ne (G.inDart_ne_outDart _ _).symm (G.inDart_ne_outDart _ _).symm,
      edge_outDart, G.inDart_injective.swap_apply, ← hout p, edge_outDart, hin, hn]
    rfl

/-- Cutting out of the arcs of a signed Gauss code the departure dart and the arrival dart of a
passage `q`, in this order, also gives the arcs of the code in which `q` is skipped. -/
theorem detach_edge_outDart_inDart (G G' : GaussCode (Fin n)) (q : Fin n × Bool)
    (hs : G'.sgn = G.sgn) (hn : G'.nxt = skipPoint G.nxt q) :
    Diagram.detach G.edge (G.outDart q) (G.inDart q) = G'.edge := by
  have hin : ∀ p, G'.inDart p = G.inDart p := fun p => by simp [inDart, hs]
  have hout : ∀ p, G'.outDart p = G.outDart p := fun p => by simp [outDart, hs]
  have hsymm : ∀ p, (skipPoint G.nxt q).symm p = G.nxt.symm (Equiv.swap q (G.nxt q) p) := by
    intro p
    rw [Equiv.symm_apply_eq]
    simp [skipPoint]
  funext d
  unfold Diagram.detach
  rw [edge_inDart]
  rcases G.exists_inDart_or_outDart d with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [Equiv.swap_apply_of_ne_of_ne (G.inDart_ne_outDart _ _) (G.inDart_ne_outDart _ _),
      edge_inDart, G.outDart_injective.swap_apply, ← hin p, edge_inDart, hout, hn, hsymm,
      ← G.nxt.symm.injective.swap_apply, Equiv.symm_apply_apply, Equiv.swap_comm]
  · rw [G.outDart_injective.swap_apply, edge_outDart,
      Equiv.swap_apply_of_ne_of_ne (G.inDart_ne_outDart _ _) (G.inDart_ne_outDart _ _),
      ← hout p, edge_outDart, hin, hn, ← G.nxt.injective.swap_apply, Equiv.apply_symm_apply,
      Equiv.swap_comm]
    rfl

/-- The arcs of a signed Gauss code with the strands pulled straight through the crossing `x` are
the arcs of the code with `x` removed. -/
theorem detach_detach_edge (G : GaussCode (Fin n)) (x : Fin n) :
    Diagram.detach (Diagram.detach G.edge (x, 0) (x, 2)) (x, 1) (x, 3) = (G.kill x).edge := by
  have h1 : Diagram.detach G.edge (x, 0) (x, 2) =
      ({ G with nxt := skipPoint G.nxt (x, false) } : GaussCode (Fin n)).edge :=
    detach_edge_inDart_outDart G _ (x, false) rfl rfl
  rw [h1]
  cases hx : G.sgn x
  · have e1 : ((x, 1) : Fin n × ZMod 4) =
        ({ G with nxt := skipPoint G.nxt (x, false) } : GaussCode (Fin n)).inDart (x, true) := by
      simp [inDart, inSlot, hx]
    have e3 : ((x, 3) : Fin n × ZMod 4) =
        ({ G with nxt := skipPoint G.nxt (x, false) } : GaussCode (Fin n)).outDart (x, true) := by
      simp [outDart, outSlot, hx]
    rw [e1, e3]
    exact detach_edge_inDart_outDart _ _ (x, true) rfl rfl
  · have e1 : ((x, 1) : Fin n × ZMod 4) =
        ({ G with nxt := skipPoint G.nxt (x, false) } : GaussCode (Fin n)).outDart (x, true) := by
      simp [outDart, outSlot, hx]
    have e3 : ((x, 3) : Fin n × ZMod 4) =
        ({ G with nxt := skipPoint G.nxt (x, false) } : GaussCode (Fin n)).inDart (x, true) := by
      simp [inDart, inSlot, hx]
    rw [e1, e3]
    exact detach_edge_outDart_inDart _ _ (x, true) rfl rfl

/-- The arc arriving along a passage leaves along the same passage exactly when the passage is
alone on its component. -/
theorem edge_inDart_eq_outDart_iff (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    G.edge (G.inDart p) = G.outDart p ↔ G.nxt p = p := by
  rw [edge_inDart, G.outDart_injective.eq_iff, Equiv.symm_apply_eq, eq_comm]

/-- The arc leaving along a passage arrives along the same passage exactly when the passage is
alone on its component. -/
theorem edge_outDart_eq_inDart_iff (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    G.edge (G.outDart p) = G.inDart p ↔ G.nxt p = p := by
  rw [edge_outDart, G.inDart_injective.eq_iff]

/-- The two ends of the lower strand at a crossing are joined by an arc exactly when the lower
passage is alone on its component. -/
theorem edge_zero_eq_two_iff (G : GaussCode (Fin n)) (c : Fin n) :
    G.edge (c, 0) = (c, 2) ↔ G.nxt (c, false) = (c, false) :=
  G.edge_inDart_eq_outDart_iff (c, false)

/-- The two ends of the upper strand at a crossing are joined by an arc exactly when the upper
passage is alone on its component. -/
theorem edge_one_eq_three_iff (G : GaussCode (Fin n)) (c : Fin n) :
    G.edge (c, 1) = (c, 3) ↔ G.nxt (c, true) = (c, true) := by
  cases hc : G.sgn c
  · have e1 : ((c, 1) : Fin n × ZMod 4) = G.inDart (c, true) := by simp [inDart, inSlot, hc]
    have e3 : ((c, 3) : Fin n × ZMod 4) = G.outDart (c, true) := by simp [outDart, outSlot, hc]
    rw [e1, e3]
    exact G.edge_inDart_eq_outDart_iff (c, true)
  · have e1 : ((c, 1) : Fin n × ZMod 4) = G.outDart (c, true) := by simp [outDart, outSlot, hc]
    have e3 : ((c, 3) : Fin n × ZMod 4) = G.inDart (c, true) := by simp [inDart, inSlot, hc]
    rw [e1, e3]
    exact G.edge_outDart_eq_inDart_iff (c, true)

/-- The diagram code of a planar signed Gauss code satisfies Euler's formula. -/
theorem isPlanar_toPD (G : GaussCode (Fin n)) [G.Planar] : G.toPD.IsPlanar :=
  Diagram.PD.isPlanar_of_flows_coboundaries _ fun z hz hc =>
    Diagram.exists_flow_potential G.edge G.edge_edge G.edge_ne Planar.faceCount_edge z hz hc

/-- Pulling the strands of the diagram of a signed Gauss code straight through the crossings of a
list gives the arcs of the code with these crossings removed. -/
theorem toPD_straightened (G : GaussCode (Fin n)) [G.Planar] (cs : List (Fin n)) :
    G.toPD.straightened cs = (G.killList cs).edge := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : G.toPD.straightened (c :: cs) =
        Diagram.detach (Diagram.detach (G.toPD.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3) := rfl
    rw [h, ih, killList_cons]
    exact detach_detach_edge _ c

/-- The strands of the diagram of a signed Gauss code that close up when the strands are pulled
straight through the crossings of a list are the components without crossings gained by the
removal of these crossings from the code. -/
theorem toPD_closedStrands (G : GaussCode (Fin n)) [G.Planar] (cs : List (Fin n)) :
    G.loops + G.toPD.closedStrands cs = (G.killList cs).loops := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : G.toPD.closedStrands (c :: cs) = G.toPD.closedStrands cs
        + (if G.toPD.straightened cs (c, 0) = (c, 2) then 1 else 0)
        + (if Diagram.detach (G.toPD.straightened cs) (c, 0) (c, 2) (c, 1) = (c, 3)
            then 1 else 0) := rfl
    have h1 : Diagram.detach (G.killList cs).edge (c, 0) (c, 2) =
        ({ G.killList cs with nxt := skipPoint (G.killList cs).nxt (c, false) } :
          GaussCode (Fin n)).edge :=
      detach_edge_inDart_outDart (G.killList cs) _ (c, false) rfl rfl
    rw [h, toPD_straightened, killList_cons, h1]
    simp only [edge_zero_eq_two_iff, edge_one_eq_three_iff, kill]
    rw [← ih]
    ring

/-- Arcs correspond under an embedding of signed Gauss codes. -/
theorem Embeds.edge {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} {G : GaussCode (Fin n)}
    {f : Fin n₀ → Fin n} (h : G₀.Embeds G f) (c : Fin n₀) (i : ZMod 4) :
    G.edge (f c, i) = (f (G₀.edge (c, i)).1, (G₀.edge (c, i)).2) := by
  have hout : G.dartOut (f c, i) = G₀.dartOut (c, i) := by
    simp [dartOut, h.2.2.1]
  have h1 := h.2.1 (c, slotUpper i)
  have h2 := h.nxt_symm (c, slotUpper i)
  unfold GaussCode.edge
  rw [hout]
  cases G₀.dartOut (c, i)
  · simp [outDart, dartPassage, h2, h.2.2.1]
  · simp [inDart, dartPassage, h1, h.2.2.1]

/-- If the signed Gauss code `G₀` is the code `G` with the crossings of the list `cs` removed,
read on the remaining crossings by `f`, then the diagram of `G₀` is the diagram of `G` with the
crossings of `cs` erased, the crossings being matched by `f` and the darts keeping their
labels. -/
theorem Embeds.erasesVia {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {cs : List (Fin n)} (h : G₀.Embeds (G.killList cs) f)
    (hf : ∀ b, b ∈ cs ↔ ∀ c, f c ≠ b) : G.toPD.ErasesVia cs G₀.toPD f fun _ => 0 := by
  refine ⟨?_, h.1, hf, ?_, ?_⟩
  · rw [toPD_loops, toPD_loops, toPD_closedStrands]
    exact h.2.2.2
  · intro x i
    rw [toPD_straightened, add_zero, add_zero]
    exact h.edge x i
  · intro x i
    rw [add_zero, toPD_isOver, toPD_isOver]

/-- If the signed Gauss code `G₀` is the code `G` with the crossings of the list `cs` removed,
read on the remaining crossings, then the diagram of `G₀` is the diagram of `G` with the crossings
of `cs` erased. -/
theorem Embeds.erases {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {cs : List (Fin n)} (h : G₀.Embeds (G.killList cs) f)
    (hf : ∀ b, b ∈ cs ↔ ∀ c, f c ≠ b) : G.toPD.Erases cs G₀.toPD :=
  ⟨f, fun _ => 0, h.erasesVia hf⟩

/-- Erasing crossings of the diagram of a signed Gauss code keeps the directions of the
strands. -/
theorem Embeds.erasesCarrying {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {cs : List (Fin n)} (h : G₀.Embeds (G.killList cs) f)
    (hf : ∀ b, b ∈ cs ↔ ∀ c, f c ≠ b) :
    G.toPD.ErasesCarrying cs G₀.toPD G.orientation.out G₀.orientation.out := by
  refine ⟨f, fun _ => 0, h.erasesVia hf, fun x i => ?_⟩
  have hs : G.sgn (f x) = G₀.sgn x := by
    have h' := h.2.2.1 x
    rw [killList_sgn] at h'
    exact h'
  rw [add_zero]
  change slotOut (G.sgn (f x)) i = slotOut (G₀.sgn x) i
  rw [hs]

/-- Erasing two different crossings of the diagram of a signed Gauss code, listed in either
order. -/
theorem Embeds.erasesCarrying_pair {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {x y : Fin n} (hxy : x ≠ y) (h : G₀.Embeds ((G.kill y).kill x) f)
    (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) {c c' : Fin n}
    (hc : (c = x ∧ c' = y) ∨ (c = y ∧ c' = x)) :
    G.toPD.ErasesCarrying [c, c'] G₀.toPD G.orientation.out G₀.orientation.out := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Embeds.erasesCarrying (cs := [c, c']) h (fun b => by
      rw [List.mem_cons, List.mem_singleton]
      exact hf b)
  · have h' : G₀.Embeds ((G.kill c').kill c) f := by
      rw [G.kill_comm hxy]
      exact h
    exact Embeds.erasesCarrying (cs := [c, c']) h' (fun b => by
      rw [List.mem_cons, List.mem_singleton, or_comm]
      exact hf b)

/-! ### Kinks and bigons -/

/-- The arc between two passages that follow each other, read from its first end. -/
theorem edge_outDart_of_nxt (G : GaussCode (Fin n)) {p q : Fin n × Bool} (h : G.nxt p = q) :
    G.edge (G.outDart p) = G.inDart q := by
  rw [edge_outDart, h]

/-- The arc between two passages that follow each other, read from its second end. -/
theorem edge_inDart_of_nxt (G : GaussCode (Fin n)) {p q : Fin n × Bool} (h : G.nxt p = q) :
    G.edge (G.inDart q) = G.outDart p := by
  rw [edge_inDart, ← h, Equiv.symm_apply_apply]

/-- Whether the strand leaves a crossing at a dart is read off the sign of the crossing and the
slot of the dart. -/
theorem dartOut_mk (G : GaussCode (Fin n)) (c : Fin n) (i : ZMod 4) :
    G.dartOut (c, i) = slotOut (G.sgn c) i := rfl

/-- The slots of a curl: of the departure slot of a passage and the arrival slot of the other
passage at a crossing, one follows the other counterclockwise; the first of the two lies on the
lower strand exactly if the crossing is positive, it is a departure slot exactly if `u` differs
from the sign, and the departure slot lies on the upper strand exactly if `u` is true. -/
theorem curl_slots (u s : Bool) :
    ∃ i : ZMod 4, ((i = outSlot s u ∧ i + 1 = inSlot s (!u)) ∨
        (i = inSlot s (!u) ∧ i + 1 = outSlot s u)) ∧
      slotUpper i = !s ∧ slotOut s i = (u != s) ∧
      slotUpper (if slotOut s i then i else i + 1) = u := by
  revert u s; decide

/-- The curl of a kink.  If the passage `(x, u)` is followed by the other passage of `x`, then an
arc joins a dart `i` at `x` to the next dart; this dart lies on the lower strand exactly if the
crossing is positive, the strand leaves the crossing at it exactly if `u` differs from the sign,
and the dart at which the strand leaves lies on the upper strand exactly if `u` is true. -/
theorem exists_curl_of_nxt (G : GaussCode (Fin n)) {x : Fin n} {u : Bool}
    (hk : G.nxt (x, u) = (x, !u)) :
    ∃ i : ZMod 4, G.edge (x, i) = (x, i + 1) ∧ slotUpper i = !G.sgn x ∧
      slotOut (G.sgn x) i = (u != G.sgn x) ∧
      slotUpper (if slotOut (G.sgn x) i then i else i + 1) = u := by
  have he : G.edge (x, outSlot (G.sgn x) u) = (x, inSlot (G.sgn x) (!u)) :=
    G.edge_outDart_of_nxt hk
  have he' : G.edge (x, inSlot (G.sgn x) (!u)) = (x, outSlot (G.sgn x) u) :=
    G.edge_inDart_of_nxt hk
  obtain ⟨i, hi, h2, h3, h4⟩ := curl_slots u (G.sgn x)
  refine ⟨i, ?_, h2, h3, h4⟩
  rcases hi with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2, e1]
    exact he
  · rw [e2, e1]
    exact he'

/-- A kink of a signed Gauss code is a curl of its diagram, whose sign is the sign of the
crossing: if `G₀` is the code `G` with the kink `x` removed, then the diagram of `G` is the
diagram of `G₀` with a curl added. -/
theorem IsKink.addsCurl {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {x : Fin n} (hk : G.IsKink x) (h : G₀.Embeds (G.kill x) f)
    (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b) : G₀.toPD.AddsCurl (G.sgn x) G.toPD := by
  have hE : G.toPD.Erases [x] G₀.toPD :=
    Embeds.erases (cs := [x]) h (fun b => by rw [List.mem_singleton]; exact hf b)
  obtain ⟨u, hu⟩ : ∃ u : Bool, G.nxt (x, u) = (x, !u) :=
    hk.elim (fun h' => ⟨true, h'⟩) (fun h' => ⟨false, h'⟩)
  obtain ⟨i, h1, h2, -, -⟩ := G.exists_curl_of_nxt hu
  refine ⟨(x, i), h1, ?_, hE⟩
  rw [toPD_isOver]
  exact h2

/-- The face of a bigon.  If the upper strand passes the crossing `x` and then the crossing `y`,
of opposite signs, and the lower strand passes them in the same order (`par` true) or in the
opposite order (`par` false), with nothing in between, then the diagram has a face with two
sides: its corners are a dart `a` of the upper strand and a dart `b` of the lower strand at the
two crossings, the strands leave the crossings at exactly one of `a`, `b` exactly if `par` is
true, and the upper strand leaves at `a` exactly if `a` lies at `x`. -/
theorem exists_bigon_face (G : GaussCode (Fin n)) {x y : Fin n} {par : Bool}
    (hs : G.sgn x ≠ G.sgn y) (hu : G.nxt (x, true) = (y, true))
    (hl : if par then G.nxt (x, false) = (y, false) else G.nxt (y, false) = (x, false)) :
    ∃ a b : Fin n × ZMod 4, ((a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) ∧
      G.edge (a.1, a.2 + 1) = b ∧ G.edge (b.1, b.2 + 1) = a ∧
      slotUpper a.2 = true ∧ slotUpper b.2 = false ∧
      (par = true ↔ G.dartOut a ≠ G.dartOut b) ∧ (if G.dartOut a then a.1 else b.1) = x := by
  have r0 : (0 : ZMod 4) + 1 = 1 := by decide
  have r1 : (1 : ZMod 4) + 1 = 2 := by decide
  have r2 : (2 : ZMod 4) + 1 = 3 := by decide
  have r3 : (3 : ZMod 4) + 1 = 0 := by decide
  have hu1 := G.edge_outDart_of_nxt hu
  have hu2 := G.edge_inDart_of_nxt hu
  cases hx : G.sgn x <;> cases hy : G.sgn y <;> simp only [hx, hy, ne_eq, not_true_eq_false,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true] at hs
  · cases par
    · have hl' : G.nxt (y, false) = (x, false) := hl
      have hl1 := G.edge_outDart_of_nxt hl'
      have hl2 := G.edge_inDart_of_nxt hl'
      refine ⟨(x, 3), (y, 2), Or.inl ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r3] using hl2
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r2] using hu2
      · rw [dartOut_mk, dartOut_mk, hx, hy]
        decide
      · rw [dartOut_mk, hx]
        rfl
    · have hl' : G.nxt (x, false) = (y, false) := hl
      have hl1 := G.edge_outDart_of_nxt hl'
      have hl2 := G.edge_inDart_of_nxt hl'
      refine ⟨(y, 3), (x, 2), Or.inr ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r3] using hl2
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r2] using hu1
      · rw [dartOut_mk, dartOut_mk, hx, hy]
        decide
      · rw [dartOut_mk, hy]
        rfl
  · cases par
    · have hl' : G.nxt (y, false) = (x, false) := hl
      have hl1 := G.edge_outDart_of_nxt hl'
      have hl2 := G.edge_inDart_of_nxt hl'
      refine ⟨(y, 1), (x, 0), Or.inr ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r1] using hl1
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r0] using hu1
      · rw [dartOut_mk, dartOut_mk, hx, hy]
        decide
      · rw [dartOut_mk, hy]
        rfl
    · have hl' : G.nxt (x, false) = (y, false) := hl
      have hl1 := G.edge_outDart_of_nxt hl'
      have hl2 := G.edge_inDart_of_nxt hl'
      refine ⟨(x, 1), (y, 0), Or.inl ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r1] using hl1
      · simpa [outDart, outSlot, inDart, inSlot, hx, hy, r0] using hu2
      · rw [dartOut_mk, dartOut_mk, hx, hy]
        decide
      · rw [dartOut_mk, hx]
        rfl

/-- The two passages of the lower strand of a bigon follow each other in one of the two
orders. -/
theorem IsBigon.exists_par {C : Type*} {G : GaussCode C} {x y : C} (hb : G.IsBigon x y) :
    ∃ par : Bool,
      if par then G.nxt (x, false) = (y, false) else G.nxt (y, false) = (x, false) :=
  hb.2.2.2.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)

/-- A bigon of a signed Gauss code is a face with two sides of its diagram along which one strand
lies over the other: if `G₀` is the code `G` with the two crossings of a bigon removed, then the
diagram of `G` is the diagram of `G₀` with one strand pushed over another. -/
theorem IsBigon.addsBigon {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {x y : Fin n} (hb : G.IsBigon x y)
    (h : G₀.Embeds ((G.kill y).kill x) f) (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) :
    G₀.toPD.AddsBigon G.toPD := by
  obtain ⟨par, hl⟩ := hb.exists_par
  obtain ⟨a, b, hab, h1, h2, ha, hb', -, -⟩ := G.exists_bigon_face hb.2.1 hb.2.2.1 hl
  obtain ⟨f', r, hvia, -⟩ := Embeds.erasesCarrying_pair hb.1 h hf hab
  refine ⟨a, b, ?_, h1, h2, ?_, f', r, hvia⟩
  · rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hb.1
    · rw [e1, e2]
      exact Ne.symm hb.1
  · rw [toPD_isOver, toPD_isOver, ha, hb']
    decide

/-! ### Triangles -/

/-- The permutation of the darts induced by a permutation `ρ` of the passages: the arrival dart of
a passage goes to the arrival dart of its image, the departure dart to the departure dart. -/
def dartMap (G : GaussCode (Fin n)) (ρ : Equiv.Perm (Fin n × Bool)) (d : Fin n × ZMod 4) :
    Fin n × ZMod 4 :=
  if G.dartOut d then G.outDart (ρ (dartPassage d)) else G.inDart (ρ (dartPassage d))

/-- The induced permutation of the darts on an arrival dart. -/
@[simp] theorem dartMap_inDart (G : GaussCode (Fin n)) (ρ : Equiv.Perm (Fin n × Bool))
    (p : Fin n × Bool) : G.dartMap ρ (G.inDart p) = G.inDart (ρ p) := by
  simp [dartMap]

/-- The induced permutation of the darts on a departure dart. -/
@[simp] theorem dartMap_outDart (G : GaussCode (Fin n)) (ρ : Equiv.Perm (Fin n × Bool))
    (p : Fin n × Bool) : G.dartMap ρ (G.outDart p) = G.outDart (ρ p) := by
  simp [dartMap]

/-- The permutation of the darts induced by a product of permutations of the passages. -/
theorem dartMap_mul (G : GaussCode (Fin n)) (ρ ρ' : Equiv.Perm (Fin n × Bool))
    (d : Fin n × ZMod 4) : G.dartMap (ρ * ρ') d = G.dartMap ρ (G.dartMap ρ' d) := by
  rcases G.exists_inDart_or_outDart d with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp

/-- The identity on the passages induces the identity on the darts. -/
theorem dartMap_one (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) : G.dartMap 1 d = d := by
  rcases G.exists_inDart_or_outDart d with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp

/-- Across its crossing, the arrival dart of a passage faces its departure dart. -/
theorem opp_inDart (G : GaussCode (Fin n)) [G.Planar] (p : Fin n × Bool) :
    G.toPD.opp (G.inDart p) = G.outDart p := by
  simp [Diagram.PD.opp, inDart, outDart, outSlot_add_two]

/-- Across its crossing, the departure dart of a passage faces its arrival dart. -/
theorem opp_outDart (G : GaussCode (Fin n)) [G.Planar] (p : Fin n × Bool) :
    G.toPD.opp (G.outDart p) = G.inDart p := by
  simp only [Diagram.PD.opp, inDart, outDart]
  rw [← inSlot_add_two]

/-- For two darts `u`, `v` of which one is an arrival and the other a departure, exchanging `u`
with the dart opposite to `v` and `v` with the dart opposite to `u` is the permutation of darts
induced by the exchange of the passages of `u` and `v`. -/
theorem swap_opp_swap_opp (G : GaussCode (Fin n)) [G.Planar] (u v : Fin n × ZMod 4)
    (h : G.dartOut u ≠ G.dartOut v) (d : Fin n × ZMod 4) :
    Equiv.swap u (G.toPD.opp v) (Equiv.swap (G.toPD.opp u) v d) =
      G.dartMap (Equiv.swap (dartPassage u) (dartPassage v)) d := by
  have hio := G.inDart_ne_outDart
  cases hu : G.dartOut u <;> cases hv : G.dartOut v
  · exact absurd (hu.trans hv.symm) h
  · obtain ⟨P, rfl⟩ : ∃ P, u = G.inDart P := ⟨_, (G.inDart_dartPassage u hu).symm⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, v = G.outDart Q := ⟨_, (G.outDart_dartPassage v hv).symm⟩
    rw [opp_inDart, opp_outDart, dartPassage_inDart, dartPassage_outDart]
    rcases G.exists_inDart_or_outDart d with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (hio _ _) (hio _ _), G.inDart_injective.swap_apply,
        dartMap_inDart]
    · rw [G.outDart_injective.swap_apply,
        Equiv.swap_apply_of_ne_of_ne (hio _ _).symm (hio _ _).symm, dartMap_outDart]
  · obtain ⟨P, rfl⟩ : ∃ P, u = G.outDart P := ⟨_, (G.outDart_dartPassage u hu).symm⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, v = G.inDart Q := ⟨_, (G.inDart_dartPassage v hv).symm⟩
    rw [opp_inDart, opp_outDart, dartPassage_inDart, dartPassage_outDart]
    rcases G.exists_inDart_or_outDart d with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [G.inDart_injective.swap_apply,
        Equiv.swap_apply_of_ne_of_ne (hio _ _) (hio _ _), dartMap_inDart]
    · rw [Equiv.swap_apply_of_ne_of_ne (hio _ _).symm (hio _ _).symm,
        G.outDart_injective.swap_apply, dartMap_outDart]
  · exact absurd (hu.trans hv.symm) h

/-- The exchange of darts at a triangle of the diagram of a signed Gauss code is induced by the
exchange, along each of the three sides, of the two passages at its ends. -/
theorem trianglePerm_apply (G : GaussCode (Fin n)) [G.Planar] (a b c : Fin n × ZMod 4)
    (h1 : G.edge (G.toPD.rot a) = b) (h2 : G.edge (G.toPD.rot b) = c)
    (h3 : G.edge (G.toPD.rot c) = a) (d : Fin n × ZMod 4) :
    G.toPD.trianglePerm a b c d =
      G.dartMap (Equiv.swap (dartPassage (G.toPD.rot a)) (dartPassage b) *
        Equiv.swap (dartPassage (G.toPD.rot b)) (dartPassage c) *
        Equiv.swap (dartPassage (G.toPD.rot c)) (dartPassage a)) d := by
  have key : ∀ u : Fin n × ZMod 4, G.dartOut u ≠ G.dartOut (G.edge u) := by
    intro u
    rw [dartOut_edge]
    cases G.dartOut u <;> simp
  have o1 := key (G.toPD.rot a)
  have o2 := key (G.toPD.rot b)
  have o3 := key (G.toPD.rot c)
  rw [h1] at o1
  rw [h2] at o2
  rw [h3] at o3
  simp only [Diagram.PD.trianglePerm, Equiv.Perm.mul_apply]
  rw [swap_opp_swap_opp G _ _ o1, swap_opp_swap_opp G _ _ o2, swap_opp_swap_opp G _ _ o3,
    dartMap_mul, dartMap_mul]

/-- Renaming the passages of a signed Gauss code by a permutation `ρ` conjugates its arcs by the
permutation of the darts induced by `ρ`. -/
theorem dartMap_edge_dartMap (G G' : GaussCode (Fin n)) (ρ : Equiv.Perm (Fin n × Bool))
    (hs : G'.sgn = G.sgn) (hn : G'.nxt = ρ * G.nxt * ρ⁻¹) (d : Fin n × ZMod 4) :
    G.dartMap ρ (G.edge (G.dartMap ρ⁻¹ d)) = G'.edge d := by
  have hin : ∀ p, G'.inDart p = G.inDart p := fun p => by simp [inDart, hs]
  have hout : ∀ p, G'.outDart p = G.outDart p := fun p => by simp [outDart, hs]
  rcases G.exists_inDart_or_outDart d with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [dartMap_inDart, edge_inDart, dartMap_outDart, ← hin, edge_inDart, hout, hn]
    rfl
  · rw [dartMap_outDart, edge_outDart, dartMap_inDart, ← hout, edge_outDart, hin, hn]
    rfl

/-- Moving a strand across a face with three sides of the diagram of a signed Gauss code gives the
arcs of the code in which, along each side, the two passages at its ends have changed places. -/
theorem trianglePerm_edge_toPD (G G' : GaussCode (Fin n)) [G.Planar] (a b c : Fin n × ZMod 4)
    (h1 : G.edge (G.toPD.rot a) = b) (h2 : G.edge (G.toPD.rot b) = c)
    (h3 : G.edge (G.toPD.rot c) = a) (hs : G'.sgn = G.sgn)
    (hn : G'.nxt = (Equiv.swap (dartPassage (G.toPD.rot a)) (dartPassage b) *
        Equiv.swap (dartPassage (G.toPD.rot b)) (dartPassage c) *
        Equiv.swap (dartPassage (G.toPD.rot c)) (dartPassage a)) * G.nxt *
      (Equiv.swap (dartPassage (G.toPD.rot a)) (dartPassage b) *
        Equiv.swap (dartPassage (G.toPD.rot b)) (dartPassage c) *
        Equiv.swap (dartPassage (G.toPD.rot c)) (dartPassage a))⁻¹) :
    (fun d => G.toPD.trianglePerm a b c (G.toPD.edge ((G.toPD.trianglePerm a b c).symm d))) =
      G'.edge := by
  have hperm := trianglePerm_apply G a b c h1 h2 h3
  have hsymm : ∀ d, (G.toPD.trianglePerm a b c).symm d =
      G.dartMap (Equiv.swap (dartPassage (G.toPD.rot a)) (dartPassage b) *
        Equiv.swap (dartPassage (G.toPD.rot b)) (dartPassage c) *
        Equiv.swap (dartPassage (G.toPD.rot c)) (dartPassage a))⁻¹ d := by
    intro d
    rw [Equiv.symm_apply_eq, hperm, ← dartMap_mul, mul_inv_cancel, dartMap_one]
  funext d
  rw [hsymm, hperm]
  exact dartMap_edge_dartMap G G' _ hs hn d

/-- The slot of the end of a passage at a crossing of sign `s`: the arrival slot if `d` is true,
the departure slot otherwise. -/
def endSlot (s o d : Bool) : ZMod 4 := if d then inSlot s o else outSlot s o

/-- Both end slots of a strand lie on that strand. -/
theorem slotUpper_endSlot (s o d : Bool) : slotUpper (endSlot s o d) = o := by
  revert s o d; decide

/-- The six slots at the corners of a triangle of a signed Gauss code fit together around a face,
in one of the two senses of rotation. -/
theorem triangle_slots (dT dM dB sx sy sz : Bool) (h1 : (sx != sy) = (dM != dB))
    (h2 : (sx != sz) = (dT != dB)) :
    (endSlot sx false dM + 1 = endSlot sx true dT ∧
        endSlot sy true (!dT) + 1 = endSlot sy false dB ∧
        endSlot sz false (!dB) + 1 = endSlot sz true (!dM)) ∨
      (endSlot sx true dT + 1 = endSlot sx false dM ∧
        endSlot sz true (!dM) + 1 = endSlot sz false (!dB) ∧
        endSlot sy false dB + 1 = endSlot sy true (!dT)) := by
  revert dT dM dB sx sy sz; decide

/-- The dart of a passage `p` that points backwards along the component if `d` is true (the
arrival dart), forwards otherwise (the departure dart). -/
def endDart (G : GaussCode (Fin n)) (d : Bool) (p : Fin n × Bool) : Fin n × ZMod 4 :=
  (p.1, endSlot (G.sgn p.1) p.2 d)

/-- The backward end of a passage is its arrival dart. -/
theorem endDart_true (G : GaussCode (Fin n)) (p : Fin n × Bool) : G.endDart true p = G.inDart p :=
  rfl

/-- The forward end of a passage is its departure dart. -/
theorem endDart_false (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    G.endDart false p = G.outDart p :=
  rfl

/-- Both ends of a passage belong to this passage. -/
@[simp] theorem dartPassage_endDart (G : GaussCode (Fin n)) (d : Bool) (p : Fin n × Bool) :
    dartPassage (G.endDart d p) = p := by
  cases d
  · exact G.dartPassage_outDart p
  · exact G.dartPassage_inDart p

/-- The arc between two passages that follow each other, in the order told by the bit `d`, joins
their ends that point to each other. -/
theorem edge_endDart (G : GaussCode (Fin n)) (d : Bool) {p q : Fin n × Bool}
    (h : if d then G.nxt q = p else G.nxt p = q) :
    G.edge (G.endDart d p) = G.endDart (!d) q := by
  cases d
  · exact G.edge_outDart_of_nxt h
  · exact G.edge_inDart_of_nxt h

/-- The face of a triangle.  A triangle of a signed Gauss code is a face with three sides of its
diagram, with corners at darts `a`, `b`, `c` such that `a` lies on an upper strand and `c` on a
lower strand; the crossing of the top and middle strands is the one of `a` if `b` lies on an upper
strand and the one of `c` otherwise, the crossing of the top and bottom strands is the other one
of the two, and the crossing of the middle and bottom strands is the one of `b`.  Moving a
strand across this face gives the arcs of the code after the triangle move. -/
theorem IsTriangle.exists_face {G : GaussCode (Fin n)} [G.Planar] {x y z : Fin n}
    {dT dM dB : Bool} (h : G.IsTriangle x y z dT dM dB) :
    ∃ a b c : Fin n × ZMod 4, a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1 ∧
      G.edge (G.toPD.rot a) = b ∧ G.edge (G.toPD.rot b) = c ∧ G.edge (G.toPD.rot c) = a ∧
      slotUpper a.2 = true ∧ slotUpper c.2 = false ∧
      (if slotUpper b.2 then a.1 else c.1) = x ∧ (if slotUpper b.2 then c.1 else a.1) = y ∧
      b.1 = z ∧
      (fun d => G.toPD.trianglePerm a b c (G.toPD.edge ((G.toPD.trianglePerm a b c).symm d))) =
        (G.triangleFlip x y z).edge := by
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, hs1, hs2⟩ := h
  have eT := G.edge_endDart dT hT
  have eM := G.edge_endDart dM hM
  have eB := G.edge_endDart dB hB
  have eT' : G.edge (G.endDart (!dT) (y, true)) = G.endDart dT (x, true) := by
    rw [← eT, G.edge_edge]
  have eM' : G.edge (G.endDart (!dM) (z, true)) = G.endDart dM (x, false) := by
    rw [← eM, G.edge_edge]
  have eB' : G.edge (G.endDart (!dB) (z, false)) = G.endDart dB (y, false) := by
    rw [← eB, G.edge_edge]
  rcases triangle_slots dT dM dB (G.sgn x) (G.sgn y) (G.sgn z) hs1 hs2 with
    ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
  · have r1 : G.toPD.rot (G.endDart dM (x, false)) = G.endDart dT (x, true) :=
      congrArg (Prod.mk x) o1
    have r2 : G.toPD.rot (G.endDart (!dT) (y, true)) = G.endDart dB (y, false) :=
      congrArg (Prod.mk y) o2
    have r3 : G.toPD.rot (G.endDart (!dB) (z, false)) = G.endDart (!dM) (z, true) :=
      congrArg (Prod.mk z) o3
    have g1 : G.edge (G.toPD.rot (G.endDart (!dT) (y, true))) = G.endDart (!dB) (z, false) := by
      rw [r2]
      exact eB
    have g2 : G.edge (G.toPD.rot (G.endDart (!dB) (z, false))) = G.endDart dM (x, false) := by
      rw [r3]
      exact eM'
    have g3 : G.edge (G.toPD.rot (G.endDart dM (x, false))) = G.endDart (!dT) (y, true) := by
      rw [r1]
      exact eT
    have hb : ¬ slotUpper (G.endDart (!dB) (z, false)).2 = true := by
      have hb' : slotUpper (G.endDart (!dB) (z, false)).2 = false := slotUpper_endSlot _ _ _
      rw [hb']
      exact Bool.false_ne_true
    refine ⟨G.endDart (!dT) (y, true), G.endDart (!dB) (z, false), G.endDart dM (x, false), hyz,
      Ne.symm hxz, Ne.symm hxy, g1, g2, g3, slotUpper_endSlot _ _ _, slotUpper_endSlot _ _ _,
      ?_, ?_, rfl, ?_⟩
    · rw [if_neg hb]
      rfl
    · rw [if_neg hb]
      rfl
    · refine trianglePerm_edge_toPD G _ _ _ _ g1 g2 g3 rfl ?_
      rw [r1, r2, r3]
      simp only [dartPassage_endDart]
      rw [← triangleSwap_eq_bottom_middle_top hxy hxz hyz, triangleSwap_inv hxy hxz hyz]
      rfl
  · have r1 : G.toPD.rot (G.endDart dT (x, true)) = G.endDart dM (x, false) :=
      congrArg (Prod.mk x) o1
    have r2 : G.toPD.rot (G.endDart (!dM) (z, true)) = G.endDart (!dB) (z, false) :=
      congrArg (Prod.mk z) o2
    have r3 : G.toPD.rot (G.endDart dB (y, false)) = G.endDart (!dT) (y, true) :=
      congrArg (Prod.mk y) o3
    have g1 : G.edge (G.toPD.rot (G.endDart dT (x, true))) = G.endDart (!dM) (z, true) := by
      rw [r1]
      exact eM
    have g2 : G.edge (G.toPD.rot (G.endDart (!dM) (z, true))) = G.endDart dB (y, false) := by
      rw [r2]
      exact eB'
    have g3 : G.edge (G.toPD.rot (G.endDart dB (y, false))) = G.endDart dT (x, true) := by
      rw [r3]
      exact eT'
    have hb : slotUpper (G.endDart (!dM) (z, true)).2 = true := slotUpper_endSlot _ _ _
    refine ⟨G.endDart dT (x, true), G.endDart (!dM) (z, true), G.endDart dB (y, false), hxz,
      Ne.symm hyz, hxy, g1, g2, g3, slotUpper_endSlot _ _ _, slotUpper_endSlot _ _ _,
      ?_, ?_, rfl, ?_⟩
    · rw [if_pos hb]
      rfl
    · rw [if_pos hb]
      rfl
    · refine trianglePerm_edge_toPD G _ _ _ _ g1 g2 g3 rfl ?_
      rw [r1, r2, r3]
      simp only [dartPassage_endDart]
      rw [← triangleSwap_eq_middle_bottom_top hxy hxz hyz, triangleSwap_inv hxy hxz hyz]
      rfl

/-- A triangle of a signed Gauss code is a face with three sides of its diagram whose strands lie
in three layers, and the triangle move on the code is the move across this face: the diagram of
the code after the move is the diagram with a strand moved across the triangle. -/
theorem IsTriangle.flipsTriangle {G : GaussCode (Fin n)} [G.Planar] {x y z : Fin n}
    {dT dM dB : Bool} [(G.triangleFlip x y z).Planar] (h : G.IsTriangle x y z dT dM dB) :
    G.toPD.FlipsTriangle (G.triangleFlip x y z).toPD := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, ha, hc, -, -, -, hflip⟩ := h.exists_face
  refine ⟨a, b, c, hab, hbc, hac, h1, h2, h3, ?_, rfl, Equiv.refl _, fun _ => 0,
    fun w i => ?_, fun w i => ?_⟩
  · rw [toPD_isOver, toPD_isOver, toPD_isOver, ha, hc]
    intro hcon
    exact Bool.false_ne_true (hcon.2.symm.trans hcon.1.symm)
  · simp only [add_zero, Equiv.refl_apply, Prod.mk.eta]
    exact (congrFun hflip (w, i)).symm
  · rw [add_zero]
    exact (toPD_isOver (G.triangleFlip x y z) (w, i)).trans (toPD_isOver G (w, i)).symm

/-! ### The three moves -/

/-- Removing a kink from a signed Gauss code is a first Reidemeister move on the diagrams. -/
theorem IsKink.isOmega1 {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {x : Fin n} (hk : G.IsKink x) (h : G₀.Embeds (G.kill x) f)
    (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b) : G₀.toPD.IsOmega1 G.toPD :=
  Or.inl ⟨G.sgn x, hk.addsCurl h hf⟩

/-- Removing the two crossings of a bigon from a planar signed Gauss code is a second
Reidemeister move on the diagrams. -/
theorem IsBigon.isOmega2 {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar] {G : GaussCode (Fin n)}
    [G.Planar] {f : Fin n₀ → Fin n} {x y : Fin n} (hb : G.IsBigon x y)
    (h : G₀.Embeds ((G.kill y).kill x) f) (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) :
    G₀.toPD.IsOmega2 G.toPD :=
  Diagram.PD.isOmega2_iff.2 (Or.inl (hb.addsBigon h hf))

/-- The triangle move on a signed Gauss code is a third Reidemeister move on the diagrams. -/
theorem IsTriangle.isOmega3 {G : GaussCode (Fin n)} [G.Planar] {x y z : Fin n} {dT dM dB : Bool}
    [(G.triangleFlip x y z).Planar] (h : G.IsTriangle x y z dT dM dB) :
    G.toPD.IsOmega3 (G.triangleFlip x y z).toPD :=
  Or.inl h.flipsTriangle

end GaussCode

end Reidemeister

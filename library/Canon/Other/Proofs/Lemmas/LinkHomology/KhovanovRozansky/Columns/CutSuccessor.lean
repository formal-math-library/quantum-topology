import Canon.Other.Proofs.LinkHomology.BarNatan.Cut
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MarkSuccessor

/-!
# The successor of a mark in a cut diagram

A cut diagram whose arc diagram is directed as the pieces are gets marks from markings of the
pieces: theirs, one at each point where an arc meets a hole and one on each closed arc. Going on
to the next mark is going on inside a piece or along an arc. This permutes the marks and the edges
of the diagram, with one cycle for each edge and each free circle.

## Main definitions

* `CutMarking.successor`: the permutation.

## Main results

* `CutMarking.exists_marking`: the marking of the diagram with this successor.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.CutMarking

open ArcCode BarNatan Function Equiv

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}

/-- The places of the pieces and the points of the arc diagram. -/
abbrev PiecePlace (T : ∀ i, VirtualTangleDiagram (k i)) (l : ℕ) : Type :=
  GluePlace k l fun i => Fin (T i).numCrossings × Fin 4

/-- The slots of the pieces and the rim. -/
abbrev OuterPlace (T : ∀ i, VirtualTangleDiagram (k i)) (l : ℕ) : Type :=
  Remaining l fun i => Fin (T i).numCrossings × Fin 4

/-- The edges of the pieces, as the arc diagram joins them. -/
abbrev joined (A : ArcCode k l) (T : ∀ i, VirtualTangleDiagram (k i)) :
    PiecePlace T l → PiecePlace T l :=
  A.glueArc fun i => (T i).edge

/-- The classes of these places. -/
abbrev joinedSetoid (A : ArcCode k l) (T : ∀ i, VirtualTangleDiagram (k i)) :
    Setoid (PiecePlace T l) :=
  A.glueSetoid fun i => (T i).edge

variable (c : Cut A T D)

/-- The place of the diagram at a slot of a piece or at the rim. -/
def place : OuterPlace T l ≃ (Fin D.numCrossings × Fin 4) ⊕ Fin l :=
  ((Equiv.sigmaProdDistrib _ _).symm.trans (c.crossing.prodCongr (Equiv.refl _))).sumCongr
    (Equiv.refl _)

lemma edge_place (a : OuterPlace T l) :
    D.edge (place c a) = place c (A.pathPartner (fun i => (T i).edge_edge)
      (fun i => (T i).edge_ne) a) := by
  have key : ∀ a : OuterPlace T l, place c a =
      UnorientedVirtualTangleDiagram.renumberPlace
        (D := A.fill fun i => (T i).toUnorientedVirtualTangleDiagram)
        ((A.fillCrossing fun i => (T i).toUnorientedVirtualTangleDiagram).symm.trans c.crossing)
        (fillPlaceEquiv (fun i => (T i).numCrossings) l a) := by
    rintro (⟨i, x, s⟩ | o)
    · show Sum.inl (c.crossing ⟨i, x⟩, s) =
        Sum.inl (c.crossing (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, x⟩)), s)
      rw [Equiv.symm_apply_apply]
    · rfl
  rw [key, key, ← A.fillEdge_apply (fun i => (T i).toUnorientedVirtualTangleDiagram)]
  exact (c.isRenumbering _).symm

/-- An edge of a piece leaves at this place, or an arc at this point. -/
def leaves (D : VirtualTangleDiagram l) : PiecePlace T l → Bool :=
  Sum.elim (fun p => isSource (T p.1) p.2)
    (Sum.elim (fun y => !(T y.1).isInward y.2) D.isInward)

include c in
lemma leaves_remainingIncl (a : OuterPlace T l) :
    leaves D (remainingIncl k a) = isSource D (place c a) := by
  rcases a with ⟨i, x, s⟩ | o
  · show isSource (T i) (.inl (x, s)) = isSource D (.inl (c.crossing ⟨i, x⟩, s))
    simp [isSource, c.isPositive_eq]
  · rfl

variable (hdir : A.IsDirected (fun i => (T i).isInward) D.isInward)

include hdir in
lemma leaves_joined (g : PiecePlace T l) : leaves D (joined A T g) = !leaves D g := by
  rcases g with ⟨i, p⟩ | z
  · exact isSource_edge (T i) p
  · exact hdir z

/-- The edge of the diagram at a place. -/
def edgeAt (p : (Fin D.numCrossings × Fin 4) ⊕ Fin l) : DiagramEdge D :=
  if h : isSource D p = true then ⟨p, h⟩ else ⟨D.edge p, by rw [isSource_edge]; simpa using h⟩

/-- The edge or hole point at a place of a piece or a point of the arc diagram. -/
def itemAt : PiecePlace T l → DiagramEdge D ⊕ Σ i, Fin (k i)
  | .inl ⟨i, .inl y⟩ => .inl (edgeAt (place c (.inl ⟨i, y⟩)))
  | .inl ⟨i, .inr j⟩ => .inr ⟨i, j⟩
  | .inr (.inl y) => .inr y
  | .inr (.inr o) => .inl (edgeAt (place c (.inr o)))

lemma itemAt_remainingIncl (a : OuterPlace T l) :
    itemAt c (remainingIncl k a) = .inl (edgeAt (place c a)) := by
  rcases a with ⟨i, y⟩ | o <;> rfl

lemma itemAt_glueSwap (g : PiecePlace T l) : itemAt c (glueSwap g) = itemAt c g := by
  rcases g with ⟨i, y | j⟩ | ⟨i, j⟩ | o <;> rfl

lemma exists_remainingIncl_or_hole (g : PiecePlace T l) :
    (∃ a, g = remainingIncl k a) ∨ ∃ y : Σ i, Fin (k i), g = .inl ⟨y.1, .inr y.2⟩ ∨
      g = .inr (.inl y) := by
  rcases g with ⟨i, y | j⟩ | y | o
  exacts [.inl ⟨.inl ⟨i, y⟩, rfl⟩, .inr ⟨⟨i, j⟩, .inl rfl⟩, .inr ⟨y, .inr rfl⟩,
    .inl ⟨.inr o, rfl⟩]

lemma bijective_itemAt (v : Bool) :
    Bijective fun g : {g : PiecePlace T l // leaves D g = v} => itemAt c g.1 := by
  constructor
  · rintro ⟨g, hg⟩ ⟨g', hg'⟩ h
    change itemAt c g = itemAt c g' at h
    refine Subtype.ext ?_
    rcases exists_remainingIncl_or_hole g with ⟨a, rfl⟩ | ⟨y, hy⟩ <;>
      rcases exists_remainingIncl_or_hole g' with ⟨a', rfl⟩ | ⟨y', hy'⟩
    · rw [itemAt_remainingIncl, itemAt_remainingIncl] at h
      have h' := congrArg Subtype.val (Sum.inl_injective h)
      rw [leaves_remainingIncl c] at hg hg'
      have hv : isSource D (place c a) = isSource D (place c a') := hg.trans hg'.symm
      cases hs : isSource D (place c a) <;>
        simp only [edgeAt, hs, ← hv, dite_true, dite_false, Bool.false_eq_true] at h'
      · obtain rfl := (place c).injective (D.edge.injective h')
        rfl
      · obtain rfl := (place c).injective h'
        rfl
    · rw [itemAt_remainingIncl] at h
      rcases hy' with rfl | rfl <;> exact absurd h Sum.inl_ne_inr
    · rw [itemAt_remainingIncl] at h
      rcases hy with rfl | rfl <;> exact absurd h Sum.inr_ne_inl
    · rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;>
        obtain rfl : y = y' := Sum.inr_injective h
      · rfl
      · rw [← hg'] at hg
        exact absurd hg (by simp [leaves, isSource])
      · rw [← hg'] at hg
        exact absurd hg (by simp [leaves, isSource])
      · rfl
  · rintro (⟨p, hp⟩ | ⟨i, j⟩)
    · cases v
      · refine ⟨⟨remainingIncl k ((place c).symm (D.edge p)), ?_⟩, ?_⟩
        · rw [leaves_remainingIncl c, Equiv.apply_symm_apply, isSource_edge, hp]
          rfl
        · show itemAt c _ = _
          rw [itemAt_remainingIncl, Equiv.apply_symm_apply, edgeAt,
            dif_neg (by rw [isSource_edge, hp]; simp)]
          simp [D.edge_edge]
      · refine ⟨⟨remainingIncl k ((place c).symm p), ?_⟩, ?_⟩
        · rw [leaves_remainingIncl c, Equiv.apply_symm_apply, hp]
        · show itemAt c _ = _
          rw [itemAt_remainingIncl, Equiv.apply_symm_apply, edgeAt, dif_pos hp]
    · by_cases h : (T i).isInward j = v
      · exact ⟨⟨.inl ⟨i, .inr j⟩, h⟩, rfl⟩
      · exact ⟨⟨.inr (.inl ⟨i, j⟩), by
          cases v <;> simp [leaves] at h ⊢ <;> simp [h]⟩, rfl⟩

include hdir in
lemma bijective_itemAt_joined :
    Bijective fun g : {g : PiecePlace T l // leaves D g = true} => itemAt c (joined A T g.1) := by
  let φ : {g : PiecePlace T l // leaves D g = true} ≃ {g : PiecePlace T l // leaves D g = false} :=
    (Involutive.toPerm _ (A.glueArc_involutive fun i => (T i).edge_edge)).subtypeEquiv fun g => by
      show _ ↔ leaves D (joined A T g) = false
      rw [leaves_joined hdir]
      cases leaves D g <;> simp
  exact (bijective_itemAt c false).comp φ.bijective

variable (ν : ∀ i, Marking (T i))

/-- The marks of a cut diagram: the points at the holes, the closed arcs and the marks of the
pieces. -/
abbrev Name (A : ArcCode k l) (ν : ∀ i, Marking (T i)) : Type :=
  (Σ i, Fin (k i)) ⊕ Fin A.numFreeCircles ⊕ Σ i, (ν i).InternalMark

/-- The steps: from the items of the pieces, along the arcs and round the closed arcs. -/
abbrev Step (A : ArcCode k l) (D : VirtualTangleDiagram l) (ν : ∀ i, Marking (T i)) : Type :=
  (Σ i, (ν i).Item) ⊕ {z : Point k l // leaves (T := T) D (.inr z) = true} ⊕
    Fin A.numFreeCircles

/-- The item of a step at the place that `φ` takes from where the step leaves. -/
def itemOf (φ : PiecePlace T l → PiecePlace T l) : Step A D ν → DiagramEdge D ⊕ Name A ν
  | .inl ⟨i, .inl x⟩ => Sum.map id .inl (itemAt c (φ (.inl ⟨i, x.1⟩)))
  | .inl ⟨i, .inr m⟩ => .inr (.inr (.inr ⟨i, m⟩))
  | .inr (.inl z) => Sum.map id .inl (itemAt c (φ (.inr z.1)))
  | .inr (.inr a) => .inr (.inr (.inl a))

lemma bijective_itemOf {φ : PiecePlace T l → PiecePlace T l}
    (hφ : Bijective fun g : {g : PiecePlace T l // leaves D g = true} => itemAt c (φ g.1)) :
    Bijective (itemOf c ν φ) := by
  have hmap : Injective (Sum.map id .inl : DiagramEdge D ⊕ (Σ i, Fin (k i)) →
      DiagramEdge D ⊕ Name A ν) := Sum.map_injective.2 ⟨injective_id, Sum.inl_injective⟩
  have hne : ∀ (u : DiagramEdge D ⊕ Σ i, Fin (k i)) (v : Fin A.numFreeCircles ⊕
      Σ i, (ν i).InternalMark), Sum.map id .inl u ≠ (.inr (.inr v) : DiagramEdge D ⊕ Name A ν) := by
    rintro (u | u) v h <;> simp at h
  constructor
  · rintro (⟨i, x | m⟩ | z | a) (⟨i', x' | m'⟩ | z' | a') h <;> simp only [itemOf] at h
    all_goals first
      | exact absurd h (hne _ _)
      | exact absurd h.symm (hne _ _)
      | exact absurd (Sum.inr_injective (Sum.inr_injective h)) Sum.inl_ne_inr
      | exact absurd (Sum.inr_injective (Sum.inr_injective h)) Sum.inr_ne_inl
      | skip
    · have := congrArg Subtype.val (@hφ.1 ⟨.inl ⟨i, x.1⟩, x.2⟩ ⟨.inl ⟨i', x'.1⟩, x'.2⟩ (hmap h))
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective this)
      rw [Subtype.ext (eq_of_heq hx)]
    · exact absurd (congrArg Subtype.val
        (@hφ.1 ⟨.inl ⟨i, x.1⟩, x.2⟩ ⟨.inr z'.1, z'.2⟩ (hmap h))) Sum.inl_ne_inr
    · obtain ⟨rfl, hm⟩ := Sigma.mk.inj_iff.1
        (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
      rw [eq_of_heq hm]
    · exact absurd (congrArg Subtype.val
        (@hφ.1 ⟨.inr z.1, z.2⟩ ⟨.inl ⟨i', x'.1⟩, x'.2⟩ (hmap h))) Sum.inr_ne_inl
    · have := congrArg Subtype.val (@hφ.1 ⟨.inr z.1, z.2⟩ ⟨.inr z'.1, z'.2⟩ (hmap h))
      rw [Subtype.ext (Sum.inr_injective this)]
    · rw [Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))]
  · have key : ∀ u, ∃ w, itemOf c ν φ w = Sum.map id .inl u := fun u => by
      obtain ⟨⟨g, hg⟩, rfl⟩ := hφ.2 u
      rcases g with ⟨i, p⟩ | z
      · exact ⟨.inl ⟨i, .inl ⟨p, hg⟩⟩, rfl⟩
      · exact ⟨.inr (.inl ⟨z, hg⟩), rfl⟩
    rintro (x | y | a | ⟨i, m⟩)
    exacts [key (.inl x), key (.inr y), ⟨.inr (.inr a), rfl⟩, ⟨.inl ⟨i, .inr m⟩, rfl⟩]

/-- The item where a step begins. -/
def startEquiv : Step A D ν ≃ DiagramEdge D ⊕ Name A ν :=
  Equiv.ofBijective _ (bijective_itemOf c ν (φ := id) (bijective_itemAt c true))

/-- The item where a step ends. -/
def endEquiv : Step A D ν ≃ DiagramEdge D ⊕ Name A ν :=
  Equiv.ofBijective _ (bijective_itemOf c ν (bijective_itemAt_joined c hdir))

/-- A step inside a piece goes on to the successor there. -/
def stepNext : Perm (Step A D ν) :=
  (sigmaCongrRight fun i => (ν i).next).sumCongr (Equiv.refl _)

/-- Go on to the next item. -/
def successor : Perm (DiagramEdge D ⊕ Name A ν) :=
  (startEquiv c ν).symm.trans ((stepNext ν).trans (endEquiv c hdir ν))

lemma successor_startEquiv (u : Step A D ν) :
    successor c hdir ν (startEquiv c ν u) = endEquiv c hdir ν (stepNext ν u) := by
  simp [successor]

/-- The class of places, closed arc or free circle of a piece on which an item is. -/
def lineOf : DiagramEdge D ⊕ Name A ν →
    Quotient (joinedSetoid A T) ⊕ (Fin A.numFreeCircles ⊕ Σ i, Fin (T i).numFreeCircles)
  | .inl x => .inl (Quotient.mk _ (remainingIncl k ((place c).symm x.1)))
  | .inr (.inl y) => .inl (Quotient.mk _ (.inr (.inl y)))
  | .inr (.inr (.inl a)) => .inr (.inl a)
  | .inr (.inr (.inr ⟨i, .inl m⟩)) => .inl (Quotient.mk _ (.inl ⟨i, m.1.1⟩))
  | .inr (.inr (.inr ⟨i, .inr m⟩)) => .inr (.inr ⟨i, m.1⟩)

lemma lineOf_itemAt (g : PiecePlace T l) :
    lineOf c ν (Sum.map id .inl (itemAt c g)) = .inl (Quotient.mk _ g) := by
  rcases exists_remainingIncl_or_hole g with ⟨a, rfl⟩ | ⟨y, rfl | rfl⟩
  · rw [itemAt_remainingIncl]
    show Sum.inl _ = Sum.inl _
    refine congrArg Sum.inl (Quotient.sound ?_)
    unfold edgeAt
    split
    · simp only [id, Equiv.symm_apply_apply]
      exact .refl _
    · show joinedSetoid A T (remainingIncl k ((place c).symm (D.edge (place c a)))) _
      rw [edge_place, Equiv.symm_apply_apply]
      exact .symm _ _ ((A.mem_glueClass_iff fun i => (T i).edge_edge).1
        (A.pathJoins_pathPartner (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) a).2)
  · exact congrArg Sum.inl (Quotient.sound (.rel _ _ (.inr rfl)))
  · rfl

/-- The line of a step. -/
def stepLine : Step A D ν →
    Quotient (joinedSetoid A T) ⊕ (Fin A.numFreeCircles ⊕ Σ i, Fin (T i).numFreeCircles)
  | .inl ⟨i, u⟩ => Sum.map (fun x => Quotient.mk _ (.inl ⟨i, x.1⟩)) (fun f => .inr ⟨i, f⟩)
      ((ν i).itemLine u)
  | .inr (.inl z) => .inl (Quotient.mk _ (.inr z.1))
  | .inr (.inr a) => .inr (.inl a)

lemma lineOf_startEquiv (u : Step A D ν) :
    lineOf c ν (startEquiv c ν u) = stepLine ν u := by
  rcases u with ⟨i, x | m | m⟩ | z | a
  exacts [lineOf_itemAt c ν _, rfl, rfl, lineOf_itemAt c ν _, rfl]

lemma lineOf_endEquiv (u : Step A D ν) :
    lineOf c ν (endEquiv c hdir ν u) = stepLine ν u := by
  have hq : ∀ g : PiecePlace T l,
      Quotient.mk (joinedSetoid A T) (joined A T g) = Quotient.mk _ g := fun g =>
    Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))
  rcases u with ⟨i, x | m | m⟩ | z | a
  exacts [(lineOf_itemAt c ν _).trans (congrArg Sum.inl (hq _)), rfl, rfl,
    (lineOf_itemAt c ν _).trans (congrArg Sum.inl (hq _)), rfl]

lemma lineOf_successor (z : DiagramEdge D ⊕ Name A ν) :
    lineOf c ν (successor c hdir ν z) = lineOf c ν z := by
  obtain ⟨u, rfl⟩ := (startEquiv c ν).surjective z
  rw [successor_startEquiv, lineOf_endEquiv, lineOf_startEquiv]
  rcases u with ⟨i, v⟩ | u
  · show stepLine ν (.inl ⟨i, (ν i).next v⟩) = _
    simp only [stepLine, (ν i).itemLine_next v]
  · rfl

lemma lineOf_eq_of_sameCycle {z z' : DiagramEdge D ⊕ Name A ν}
    (h : (successor c hdir ν).SameCycle z z') : lineOf c ν z = lineOf c ν z' := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, lineOf_successor]
    exact ih ⟨n, by rw [zpow_natCast]⟩

/-- A mark after an item of a piece is in its cycle. -/
lemma sameCycle_next_mark (i : Fin d) (u : (ν i).Item) {m : (ν i).InternalMark}
    (h : (ν i).next u = .inr m) :
    (successor c hdir ν).SameCycle (startEquiv c ν (.inl ⟨i, u⟩))
      (.inr (.inr (.inr ⟨i, m⟩))) := by
  refine ⟨1, ?_⟩
  rw [zpow_one, successor_startEquiv]
  show endEquiv c hdir ν (.inl ⟨i, (ν i).next u⟩) = _
  rw [h]
  rfl

/-- The marks on an edge of a piece are in the cycle of its beginning. -/
lemma sameCycle_station (i : Fin d) (x : DiagramEdge (T i)) :
    ∀ j : Fin ((ν i).edgeMarks x + 1), (successor c hdir ν).SameCycle
      (startEquiv c ν (.inl ⟨i, .inl x⟩))
      (startEquiv c ν (.inl ⟨i, (ν i).stationEquiv.symm (.inl ⟨x, j⟩)⟩)) := by
  intro j
  induction j using Fin.induction with
  | zero => exact .refl _ _
  | succ j ih =>
    refine ih.trans (sameCycle_next_mark c hdir ν i _ ?_)
    rw [Marking.next_station]
    simp [Fin.coeSucc_eq_succ]
    rfl

lemma sameCycle_itemAt_joined (g : PiecePlace T l) :
    (successor c hdir ν).SameCycle (Sum.map id .inl (itemAt c g))
      (Sum.map id .inl (itemAt c (joined A T g))) := by
  have key : ∀ g : PiecePlace T l, leaves D g = true →
      (successor c hdir ν).SameCycle (Sum.map id .inl (itemAt c g))
        (Sum.map id .inl (itemAt c (joined A T g))) := by
    rintro (⟨i, p⟩ | z) hg
    · refine (sameCycle_station c hdir ν i ⟨p, hg⟩ (Fin.last _)).trans ⟨1, ?_⟩
      rw [zpow_one, successor_startEquiv]
      show endEquiv c hdir ν (.inl ⟨i, (ν i).next _⟩) = _
      rw [Marking.next_station]
      simp
      rfl
    · refine ⟨1, ?_⟩
      rw [zpow_one]
      exact successor_startEquiv c hdir ν (.inr (.inl ⟨z, hg⟩))
  cases hg : leaves D g
  · have h := key (joined A T g) (by rw [leaves_joined hdir, hg]; rfl)
    rw [joined, A.glueArc_involutive (fun i => (T i).edge_edge) g] at h
    exact h.symm
  · exact key g hg

lemma sameCycle_itemAt {g g' : PiecePlace T l} (h : joinedSetoid A T g g') :
    (successor c hdir ν).SameCycle (Sum.map id .inl (itemAt c g))
      (Sum.map id .inl (itemAt c g')) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact sameCycle_itemAt_joined c hdir ν x
    · rw [itemAt_glueSwap]
  | refl x => exact .refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The marks on a free circle of a piece are in one cycle. -/
lemma sameCycle_circle (i : Fin d) (f : Fin (T i).numFreeCircles)
    (j : Fin ((ν i).circleMarks f)) :
    (successor c hdir ν).SameCycle (.inr (.inr (.inr ⟨i, .inr ⟨f, ⟨0, j.pos⟩⟩⟩)))
      (.inr (.inr (.inr ⟨i, .inr ⟨f, j⟩⟩))) := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact .refl _ _
  | succ j ih =>
    exact (ih (by omega)).trans (sameCycle_next_mark c hdir ν i
      (.inr (.inr ⟨f, ⟨j, by omega⟩⟩)) ((ν i).next_circle hj))

/-- The line that the free circle of a filling is. -/
def circleLine : A.FillFree (fun i => (T i).toUnorientedVirtualTangleDiagram) ⊕
      A.EdgeLoop (fun i => (T i).toUnorientedVirtualTangleDiagram) →
    Quotient (joinedSetoid A T) ⊕ (Fin A.numFreeCircles ⊕ Σ i, Fin (T i).numFreeCircles) :=
  Sum.elim .inr fun S => .inl (Quotient.mk _ S.point)

/-- The lines of two edges are two paths. -/
lemma lineOf_inl_injective : Injective fun x : DiagramEdge D => lineOf c ν (.inl x) := by
  intro x x' h
  have hj : joinedSetoid A T (remainingIncl k ((place c).symm x.1))
      (remainingIncl k ((place c).symm x'.1)) := Quotient.exact (Sum.inl_injective h)
  refine by_contra fun hne => ?_
  have hE : ∀ i z, (T i).edge ((T i).edge z) = z := fun i => (T i).edge_edge
  have hp := (A.pathPartner_eq_iff hE (fun i => (T i).edge_ne)).2
    ⟨fun e => hne (Subtype.ext ((place c).symm.injective e)), (A.mem_glueClass_iff hE).2 hj⟩
  have := congrArg (isSource D) (congrArg (place c) hp)
  rw [← edge_place, Equiv.apply_symm_apply, Equiv.apply_symm_apply, isSource_edge, x.2, x'.2]
    at this
  exact Bool.false_ne_true this

/-- No edge is on the line of a free circle. -/
lemma circleLine_ne_lineOf_inl (r : A.FillFree (fun i => (T i).toUnorientedVirtualTangleDiagram) ⊕
      A.EdgeLoop (fun i => (T i).toUnorientedVirtualTangleDiagram)) (x : DiagramEdge D) :
    circleLine r ≠ lineOf c ν (.inl x) := by
  rcases r with q | S
  · exact Sum.inr_ne_inl
  · intro h
    have hS : joinedSetoid A T S.point (remainingIncl k ((place c).symm x.1)) :=
      Quotient.exact (Sum.inl_injective h)
    have hoff := S.2
    simp only [ArcCode.loops, Finset.mem_filter] at hoff
    exact hoff.2 _ ((A.mem_loop_iff (fun i => (T i).edge_edge) S.2 S.point_mem).2 hS)

/-- The lines of two free circles are two loops. -/
lemma circleLine_injective : Injective (circleLine (A := A) (T := T)) := by
  rintro (q | S) (q' | S') h
  · rw [Sum.inr_injective (h : Sum.inr q = Sum.inr q')]
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · have hS : joinedSetoid A T S.point S'.point := Quotient.exact (Sum.inl_injective h)
    refine congrArg Sum.inr (Subtype.ext (Finset.ext fun z => ?_))
    rw [A.mem_loop_iff (fun i => (T i).edge_edge) S.2 S.point_mem,
      A.mem_loop_iff (fun i => (T i).edge_edge) S'.2 S'.point_mem]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ hS) h, fun h => .trans _ _ _ hS h⟩

/-- A cut diagram with markings of the pieces has the marking that their successor gives, the
marks on each free circle being on the line that the cut makes it. -/
theorem exists_marking (hν : ∀ i f, 0 < (ν i).circleMarks f) :
    ∃ (μ : Marking D) (e : Name A ν ≃ μ.InternalMark),
      (∀ z, μ.next (Sum.map id e z) = Sum.map id e (successor c hdir ν z)) ∧
        (∀ f, 0 < μ.circleMarks f) ∧ ∀ n p, e n = .inr p →
          lineOf c ν (.inr n) = circleLine (c.circle.symm p.1) := by
  let C : ∀ i, UnorientedVirtualTangleDiagram (k i) :=
    fun i => (T i).toUnorientedVirtualTangleDiagram
  have hE : ∀ i x, (T i).edge ((T i).edge x) = x := fun i => (T i).edge_edge
  have hoff : ∀ (S : A.EdgeLoop C) (a : OuterPlace T l), remainingIncl k a ∉ S.1 := fun S => by
    have h := S.2
    simp only [ArcCode.loops, Finset.mem_filter] at h
    exact h.2
  -- a point on each loop of edges is at a hole
  have hhole : ∀ S : A.EdgeLoop C, ∃ y, itemAt c S.point = .inr y := fun S => by
    rcases exists_remainingIncl_or_hole (S.point : PiecePlace T l) with ⟨a, ha⟩ | ⟨y, hy | hy⟩
    · exact absurd (ha ▸ S.point_mem) (hoff S a)
    · exact ⟨y, by rw [hy]; rfl⟩
    · exact ⟨y, by rw [hy]; rfl⟩
  choose hole hhole using hhole
  let ρ : A.FillFree C ⊕ A.EdgeLoop C → Name A ν :=
    Sum.elim (Sum.elim (fun a => .inr (.inl a))
      fun p => .inr (.inr ⟨p.1, .inr ⟨p.2, ⟨0, hν p.1 p.2⟩⟩⟩)) fun S => .inl (hole S)
  -- the lines of these names
  let lρ : A.FillFree C ⊕ A.EdgeLoop C →
      Quotient (joinedSetoid A T) ⊕ (Fin A.numFreeCircles ⊕ Σ i, Fin (T i).numFreeCircles) :=
    circleLine
  have hloop : ∀ (S : A.EdgeLoop C) (u : DiagramEdge D ⊕ Σ i, Fin (k i)),
      itemAt c S.point = u →
        Sum.map id .inl u = (.inr (ρ (.inr S)) : DiagramEdge D ⊕ Name A ν) := by
    rintro S u rfl
    rw [hhole]
    rfl
  have hlρ : ∀ r, lineOf c ν (.inr (ρ r)) = lρ r := by
    rintro ((a | p) | S)
    · rfl
    · rfl
    · rw [← hloop S _ rfl, lineOf_itemAt]
      rfl
  refine Exists.imp (fun μ => Exists.imp fun e he => ?_) (Marking.exists_marking_of_next
    (successor c hdir ν) (fun x y z hy hz h => ?_) (fun x x' h => ?_)
    (fun f => ρ (c.circle.symm f)) (fun f x h => ?_) (fun f f' h => ?_) fun n => ?_)
  · obtain ⟨he, hpos, hrep⟩ := he
    refine ⟨he, hpos, fun n p hn => ?_⟩
    obtain ⟨i, hi⟩ := hrep p.1
    -- the marks of one circle are in one cycle
    have hcyc : ∀ (f : Fin D.numFreeCircles) (j : Fin (μ.circleMarks f)) (n : Name A ν),
        e n = .inr ⟨f, j⟩ →
        lineOf c ν (.inr n) = lineOf c ν (.inr (e.symm (.inr ⟨f, ⟨0, j.pos⟩⟩))) := by
      rintro f ⟨j, hj⟩
      induction j with
      | zero => rintro n hn; rw [← hn, Equiv.symm_apply_apply]
      | succ j ih =>
        intro n hn
        refine Eq.trans ?_ (ih (by omega) (e.symm (.inr ⟨f, ⟨j, by omega⟩⟩))
          (e.apply_symm_apply _))
        rw [← lineOf_successor c hdir ν (.inr (e.symm (.inr ⟨f, ⟨j, by omega⟩⟩)))]
        refine congrArg _ ((Sum.map_injective.2 ⟨injective_id, e.injective⟩) ?_)
        rw [← he, Sum.map_inr, Sum.map_inr, Equiv.apply_symm_apply, hn, μ.next_circle hj]
    rw [hcyc p.1 p.2 n hn, ← hcyc p.1 i _ hi]
    exact hlρ _
  · -- an edge between two crossings gets a mark
    obtain ⟨u, hu⟩ := (startEquiv c ν).surjective (.inl x)
    rw [← hu, successor_startEquiv, hu] at h
    have hstart : ∀ u, startEquiv c ν u = .inl x →
        endEquiv c hdir ν (stepNext ν u) ≠ .inl x := by
      rintro (⟨i, v | m⟩ | w | a) hu he
      · have hx : ∀ g, leaves D g = true → Sum.map id .inl (itemAt c g) =
            (.inl x : DiagramEdge D ⊕ Name A ν) → g = remainingIncl k ((place c).symm x.1) := by
          intro g hg hgx
          have := @(bijective_itemAt c true).1 ⟨g, hg⟩ ⟨remainingIncl k ((place c).symm x.1), by
            rw [leaves_remainingIncl c, Equiv.apply_symm_apply]; exact x.2⟩ (by
            show itemAt c g = itemAt c _
            rw [itemAt_remainingIncl, Equiv.apply_symm_apply, edgeAt, dif_pos x.2]
            rcases hv : itemAt c g with w | w <;> rw [hv] at hgx
            · exact congrArg Sum.inl (Sum.inl_injective hgx)
            · exact absurd hgx Sum.inr_ne_inl)
          exact congrArg Subtype.val this
        have hg := hx (.inl ⟨i, v.1⟩) v.2 hu
        obtain ⟨w, hw⟩ : ∃ w, v.1 = .inl w := by
          rcases hv : v.1 with w | j
          · exact ⟨w, rfl⟩
          · exfalso
            rw [hv] at hg
            generalize (place c).symm x.1 = q at hg
            rcases q with ⟨i', w⟩ | o
            · change (Sum.inl _ : PiecePlace T l) = Sum.inl _ at hg
              obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective hg)
              exact Sum.inr_ne_inl (eq_of_heq hh)
            · exact Sum.inl_ne_inr hg
        change endEquiv c hdir ν (.inl ⟨i, (ν i).next (.inl v)⟩) = _ at he
        rcases hn : (ν i).next (.inl v) with v' | m
        · rw [hn] at he
          have hv' : v' = v := by
            have := (ν i).itemLine_next (.inl v)
            rw [hn] at this
            exact Sum.inl_injective this
          subst hv'
          have hend := congrArg (Marking.itemHead (ν i)) hn
          rw [(ν i).itemHead_next_inl hw] at hend
          obtain ⟨o, ho⟩ : ∃ o, (T i).edge v'.1 = .inr o := by
            rcases ho : (T i).edge v'.1 with o | o
            · simp [Marking.itemHead, Marking.endPoint, ho] at hend
            · exact ⟨o, rfl⟩
          have : endEquiv c hdir ν (.inl ⟨i, .inl v'⟩) = .inr (.inl ⟨i, o⟩) := by
            show (Sum.map id Sum.inl (itemAt c (Sum.inl ⟨i, (T i).edge v'.1⟩)) :
              DiagramEdge D ⊕ Name A ν) = _
            rw [ho]
            rfl
          exact Sum.inr_ne_inl (this.symm.trans he)
        · rw [hn] at he
          exact Sum.inr_ne_inl he
      · exact Sum.inr_ne_inl hu
      · obtain ⟨w, hw⟩ := w
        rcases w with w | o
        · exact Sum.inr_ne_inl hu
        · have := congrArg Subtype.val
            (Sum.inl_injective (hu : (Sum.inl _ : DiagramEdge D ⊕ Name A ν) = Sum.inl x))
          change (edgeAt (place c (.inr o))).1 = x.1 at this
          rw [edgeAt, dif_pos (show isSource D (place c (.inr o)) = true from hw), hy] at this
          exact Sum.inr_ne_inl this
      · exact Sum.inr_ne_inl hu
    exact hstart u hu h
  · -- two edges in one cycle are one path
    exact lineOf_inl_injective c ν (lineOf_eq_of_sameCycle c hdir ν h)
  · -- no edge passes a free circle
    exact circleLine_ne_lineOf_inl c ν _ x
      ((hlρ _).symm.trans (lineOf_eq_of_sameCycle c hdir ν h))
  · exact c.circle.symm.injective (circleLine_injective
      ((hlρ _).symm.trans ((lineOf_eq_of_sameCycle c hdir ν h).trans (hlρ _))))
  · -- every name is on an edge or a free circle
    have hcases : ∀ g : PiecePlace T l, (∃ x, (successor c hdir ν).SameCycle (.inl x)
          (Sum.map id .inl (itemAt c g))) ∨
        ∃ f, (successor c hdir ν).SameCycle (.inr (ρ (c.circle.symm f)))
          (Sum.map id .inl (itemAt c g)) := fun g => by
      rcases A.exists_glueSetoid_or_mem_loops (e := fun i => (T i).edge) hE g with ⟨a, ha⟩ | hS
      · refine .inl ⟨edgeAt (place c a), ?_⟩
        have := (sameCycle_itemAt c hdir ν ha).symm
        rwa [itemAt_remainingIncl] at this
      · refine .inr ⟨c.circle (.inr ⟨_, hS⟩), ?_⟩
        rw [Equiv.symm_apply_apply, ← hloop ⟨_, hS⟩ _ rfl]
        exact sameCycle_itemAt c hdir ν ((A.mem_loop_iff hE hS
          (ArcCode.EdgeLoop.point_mem (C := C) ⟨_, hS⟩)).1 ((A.mem_glueClass_iff hE).2 (.refl _)))
    rcases n with y | a | ⟨i, ⟨x, j⟩ | ⟨f, j⟩⟩
    · exact hcases (.inr (.inl y))
    · refine .inr ⟨c.circle (.inl (.inl a)), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact .refl _ _
    · have hm : (successor c hdir ν).SameCycle
          (Sum.map id .inl (itemAt c (.inl ⟨i, x.1⟩)))
          (.inr (.inr (.inr ⟨i, .inl ⟨x, j⟩⟩))) := sameCycle_station c hdir ν i x j.succ
      rcases hcases (.inl ⟨i, x.1⟩) with ⟨x', h⟩ | ⟨f', h⟩
      exacts [.inl ⟨x', h.trans hm⟩, .inr ⟨f', h.trans hm⟩]
    · refine .inr ⟨c.circle (.inl (.inr ⟨i, f⟩)), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact sameCycle_circle c hdir ν i f j

end Canon.LinkHomology.KhovanovRozansky.CutMarking

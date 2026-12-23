/-
Joining end points of tangle diagrams outside the strip.
-/
import Canon.Lemmas.Diagram.CutPairs
import Canon.Lemmas.Links3.Tangle.TriangleExchange

/-!
# Joining end points of tangle diagrams

End points of a tangle diagram can be joined in pairs by arcs that run outside the strip and meet
each other, if at all, in virtual crossings.  The remaining end points become the end points of the
new diagram, in any order.  On raw codes this is `Published3.Links.TangleMoves.JoinsEnds`.

## Main definition

* `Published3.Links.TangleMoves.JoinsEnds`: a code with some end points joined in pairs.

## Main results

* `Published3.Links.TangleMoves.JoinsEnds.isoCarrying`: the result is determined up to relabelling.
* `Published3.Links.TangleMoves.JoinsVia.flipTriangle`: moving a strand across a triangle before
  and after end points are joined.
-/

open TangleB RawPD Diagram

namespace Published3.Links.TangleMoves

variable {a b c d : ℕ}

/-- The ends of arcs of a code `E` as ends of arcs of a code `D` whose crossings correspond to those
of `E` by the map `e` and the turns `r` of their ends, and whose end points include those of `E` by
the map `g`. -/
def placeDart {D : RawPD c d} {E : RawPD a b} (e : E.Crossing → D.Crossing)
    (r : E.Crossing → ZMod 4) (g : Fin a ⊕ Fin b → Fin c ⊕ Fin d) : E.Dart → D.Dart :=
  Sum.map (fun x => (e x.1, x.2 + r x.1)) g

/-- The pairs of end points of a list, as pairs of ends of arcs. -/
def endPairs (D : RawPD c d) (L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d))) :
    List (D.Dart × D.Dart) :=
  L.map (Prod.map Sum.inr Sum.inr)

/-- The code `E` is the code `D` with the two end points of every pair of the list `L` joined, by
the correspondence `e`, `r` of the crossings and of their ends: the arcs of `D` that stopped at the
two end points of a pair become one arc, or a closed component if it was one arc.  The map `g` is to
number the end points of `D` that are in no pair, which are those of `E`: this condition does not
require it, but `JoinsEnds` does. -/
def JoinsVia (D : RawPD c d) (L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d)))
    (g : Fin a ⊕ Fin b → Fin c ⊕ Fin d) (E : RawPD a b) (e : E.Crossing ≃ D.Crossing)
    (r : E.Crossing → ZMod 4) : Prop :=
  E.loops = D.loops + cutCount D.edge (endPairs D L) ∧
    (∀ u, cutPairs D.edge (endPairs D L) (placeDart e r g u) = placeDart e r g (E.edge u)) ∧
    ∀ x : E.Crossing × ZMod 4, D.isOver (e x.1, x.2 + r x.1) = E.isOver x

/-- **End points joined in pairs.**  The diagram `E` with the directions `dir'` is the diagram `D`
with the directions `dir` after the two end points of every pair of the list `L` have been joined by
an arc outside the strip, through virtual crossings if necessary.  The pairs of `L` have no end
point in common, and `g` numbers the end points of `D` that are in no pair: they are the end points
of `E`. -/
def JoinsEnds (D : RawPD c d) (L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d)))
    (g : Fin a ⊕ Fin b → Fin c ⊕ Fin d) (E : RawPD a b) (dir : D.Dart → Bool)
    (dir' : E.Dart → Bool) : Prop :=
  (pairPoints L).Nodup ∧ Function.Injective g ∧ (∀ q, q ∈ pairPoints L ↔ ∀ p, g p ≠ q) ∧
    ∃ e r, JoinsVia D L g E e r ∧ ∀ u, dir (placeDart e r g u) = dir' u

variable {D D' : RawPD c d} {E E' : RawPD a b} {L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d))}
  {g : Fin a ⊕ Fin b → Fin c ⊕ Fin d} {dir : D.Dart → Bool} {dir' : E.Dart → Bool}

/-- Different ends of arcs of the joined diagram are different ends of arcs of the first one. -/
theorem placeDart_injective (e : E.Crossing ≃ D.Crossing) (r : E.Crossing → ZMod 4)
    (hg : Function.Injective g) : Function.Injective (placeDart (D := D) (E := E) e r g) := by
  rintro (⟨k, i⟩ | p) (⟨k', i'⟩ | p') h
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl_injective h)
    obtain rfl : k = k' := e.injective h₁
    exact congrArg (fun i => Sum.inl (k, i)) (add_right_cancel (G := ZMod 4) h₂)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (hg (Sum.inr_injective h))

/-- **Relabelling the first diagram.** -/
theorem JoinsEnds.of_isoCarrying_left {dir₂ : D'.Dart → Bool} (h : JoinsEnds D L g E dir dir')
    (hD : IsoCarrying D D' dir dir₂) : JoinsEnds D' L g E dir₂ dir' := by
  obtain ⟨h₁, h₂, h₃, e, r, ⟨hl, he, ho⟩, hd⟩ := h
  obtain ⟨hl', e', r', he', ho', hd'⟩ := hD
  have hp (u : E.Dart) : placeDart (e.trans e') (fun k => r k + r' (e k)) g u =
      dartMap e' r' (placeDart e r g u) := by
    rcases u with ⟨k, i⟩ | p
    · exact congrArg Sum.inl (Prod.ext rfl (add_assoc i _ _).symm)
    · rfl
  have hL : endPairs D' L = (endPairs D L).map (Prod.map (dartMap e' r') (dartMap e' r')) := by
    rw [endPairs, endPairs, List.map_map]
    rfl
  obtain ⟨k₁, k₂⟩ := cutPairs_semiconj (dartMap_injective e' r') (endPairs D L) he'
  refine ⟨h₁, h₂, h₃, e.trans e', fun k => r k + r' (e k), ⟨?_, fun u => ?_, fun x => ?_⟩,
    fun u => ?_⟩
  · rw [hL, k₂, ← hl', hl]
  · rw [hL, hp, hp, k₁, he]
  · have h₀ : (e' (e x.1), x.2 + (r x.1 + r' (e x.1))) = (e' (e x.1), x.2 + r x.1 + r' (e x.1)) :=
      Prod.ext rfl (add_assoc x.2 _ _).symm
    exact (congrArg D'.isOver h₀).trans ((ho' (e x.1, x.2 + r x.1)).trans (ho x))
  · rw [hp, hd', hd]

/-- **Relabelling the joined diagram.** -/
theorem JoinsEnds.of_isoCarrying_right {dir₂ : E'.Dart → Bool} (h : JoinsEnds D L g E dir dir')
    (hE : IsoCarrying E E' dir' dir₂) : JoinsEnds D L g E' dir dir₂ := by
  obtain ⟨h₁, h₂, h₃, e, r, ⟨hl, he, ho⟩, hd⟩ := h
  obtain ⟨hl', e', r', he', ho', hd'⟩ := isoCarrying_symm hE
  have hp (u : E'.Dart) : placeDart (e'.trans e) (fun k => r' k + r (e' k)) g u =
      placeDart (D := D) e r g (dartMap e' r' u) := by
    rcases u with ⟨k, i⟩ | p
    · exact congrArg Sum.inl (Prod.ext rfl (add_assoc i _ _).symm)
    · rfl
  refine ⟨h₁, h₂, h₃, e'.trans e, fun k => r' k + r (e' k), ⟨?_, fun u => ?_, fun x => ?_⟩,
    fun u => ?_⟩
  · rw [hl', hl]
  · rw [hp, hp, he, he']
  · have h₀ : (e (e' x.1), x.2 + (r' x.1 + r (e' x.1))) = (e (e' x.1), x.2 + r' x.1 + r (e' x.1)) :=
      Prod.ext rfl (add_assoc x.2 _ _).symm
    exact (congrArg D.isOver h₀).trans ((ho (e' x.1, x.2 + r' x.1)).trans (ho' x))
  · rw [hp, hd, hd']

/-- **Joining end points determines the diagram** up to relabelling. -/
theorem JoinsEnds.isoCarrying {dir₂ : E'.Dart → Bool} (h : JoinsEnds D L g E dir dir')
    (h' : JoinsEnds D L g E' dir dir₂) : IsoCarrying E E' dir' dir₂ := by
  obtain ⟨-, hg, -, e, r, ⟨hl, he, ho⟩, hd⟩ := h
  obtain ⟨-, -, -, e', r', ⟨hl', he', ho'⟩, hd'⟩ := h'
  have hp (u : E.Dart) : placeDart (D := D) e' r' g
      (dartMap (D' := E') (e.trans e'.symm) (fun k => r k - r' (e'.symm (e k))) u) =
        placeDart e r g u := by
    rcases u with ⟨k, i⟩ | p
    · refine congrArg Sum.inl (Prod.ext (e'.apply_symm_apply _) ?_)
      exact (add_assoc i _ _).trans (congrArg (i + ·) (sub_add_cancel _ _))
    · rfl
  refine ⟨hl.trans hl'.symm, e.trans e'.symm, fun k => r k - r' (e'.symm (e k)), fun u => ?_,
    fun x => ?_, fun u => ?_⟩
  · apply placeDart_injective e' r' hg
    rw [← he', hp, hp, he]
  · rw [← ho', ← ho]
    exact congrArg D.isOver (Sum.inl_injective (hp (Sum.inl x)))
  · rw [← hd', hp, hd]

/-- Arcs without an end at one of the joined end points are kept. -/
theorem cutPairs_of_notMem {α : Type*} [DecidableEq α] {f : α → α} (h₂ : ∀ x, f (f x) = x) {x : α} :
    ∀ {l : List (α × α)}, x ∉ pairPoints l → f x ∉ pairPoints l → cutPairs f l x = f x
  | [], _, _ => rfl
  | (y, z) :: l, hx, hx' => by
    simp only [pairPoints, List.flatMap_cons, List.mem_append, List.mem_cons, not_or,
      List.not_mem_nil, not_false_eq_true, and_true] at hx hx'
    have h := detach_of_pair h₂ rfl hx.1.1 hx'.1.1 hx.1.2 hx'.1.2
    exact (cutPairs_of_notMem (detach_detach h₂ y z) hx.2 (h ▸ hx'.2)).trans h

/-- Every end at a crossing of the first diagram is one at a crossing of the joined diagram. -/
theorem exists_turn_eq (e : E.Crossing ≃ D.Crossing) (r : E.Crossing → ZMod 4)
    (x : D.Crossing × ZMod 4) : ∃ y : E.Crossing × ZMod 4, (e y.1, y.2 + r y.1) = x :=
  ⟨(e.symm x.1, x.2 - r (e.symm x.1)), Prod.ext (e.apply_symm_apply x.1) (sub_add_cancel _ _)⟩

/-- A side of a face between two crossings is kept. -/
theorem JoinsVia.edge_rot {e : E.Crossing ≃ D.Crossing} {r : E.Crossing → ZMod 4}
    (h : JoinsVia D L g E e r) (hg : Function.Injective g) {x y : E.Crossing × ZMod 4}
    (hxy : D.edge (Sum.inl (D.rot (e x.1, x.2 + r x.1))) = Sum.inl (e y.1, y.2 + r y.1)) :
    E.edge (Sum.inl (E.rot x)) = Sum.inl y := by
  have hL (z : D.Crossing × ZMod 4) : (Sum.inl z : D.Dart) ∉ pairPoints (endPairs D L) := by
    simp [pairPoints, endPairs]
  have hxy' : D.edge (Sum.inl (e x.1, x.2 + 1 + r x.1)) = Sum.inl (e y.1, y.2 + r y.1) :=
    (congrArg (fun i => D.edge (Sum.inl (e x.1, i))) (add_right_comm x.2 1 (r x.1))).trans hxy
  apply placeDart_injective (D := D) e r hg
  rw [← h.2.1]
  exact (cutPairs_of_notMem D.edge_edge (hL _) (hxy' ▸ hL _)).trans hxy'

/-- **Moving a strand across a triangle** before and after end points are joined. -/
theorem JoinsVia.flipTriangle {e : E.Crossing ≃ D.Crossing} {r : E.Crossing → ZMod 4}
    (h : JoinsVia D L g E e r) (hg : Function.Injective g) (p q s : E.Crossing × ZMod 4) :
    JoinsVia (D.flipTriangle (e p.1, p.2 + r p.1) (e q.1, q.2 + r q.1) (e s.1, s.2 + r s.1)) L g
      (E.flipTriangle p q s) e r := by
  obtain ⟨hl, he, ho⟩ := h
  set p' : D.Crossing × ZMod 4 := (e p.1, p.2 + r p.1)
  set q' : D.Crossing × ZMod 4 := (e q.1, q.2 + r q.1)
  set s' : D.Crossing × ZMod 4 := (e s.1, s.2 + r s.1)
  let τ : Equiv.Perm D.Dart := D.trianglePerm p' q' s'
  have hτ (u : E.Dart) : placeDart (D := D) e r g (E.trianglePerm p q s u) =
      τ (placeDart e r g u) :=
    map_trianglePerm (placeDart_injective e r hg) (ψ := fun x => (e x.1, x.2 + r x.1))
      (fun _ => rfl) (fun x => Prod.ext rfl (add_right_comm x.2 1 _))
      (fun x => Prod.ext rfl (add_right_comm x.2 2 _)) p q s u
  have hL : (endPairs D L).map (Prod.map τ τ) = endPairs D L := by
    have hq (q : Fin c ⊕ Fin d) : τ (Sum.inr q) = Sum.inr q := by
      simp [τ, trianglePerm, Equiv.swap_apply_of_ne_of_ne]
    simp [endPairs, hq]
  obtain ⟨k₁, k₂⟩ := cutPairs_semiconj τ.injective (endPairs D L)
    (e' := (D.flipTriangle p' q' s').edge) (e := D.edge)
    (fun x => congrArg (fun x => τ (D.edge x)) (τ.symm_apply_apply x))
  rw [hL] at k₁ k₂
  refine ⟨hl.trans (congrArg _ k₂.symm), fun u => ?_, ho⟩
  obtain ⟨u, rfl⟩ := (E.trianglePerm p q s).surjective u
  refine (congrArg (cutPairs (D.flipTriangle p' q' s').edge (endPairs D L)) (hτ u)).trans
    ((k₁ _).trans ((congrArg τ (he u)).trans ((hτ _).symm.trans ?_)))
  exact congrArg (fun v => placeDart (D := D) e r g (E.trianglePerm p q s (E.edge v)))
    ((E.trianglePerm p q s).symm_apply_apply u).symm

end Published3.Links.TangleMoves

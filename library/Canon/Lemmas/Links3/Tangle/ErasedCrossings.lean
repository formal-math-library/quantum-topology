/-
Erasing crossings of a tangle diagram before and after end points are joined.
-/
import Canon.Lemmas.Links3.Tangle.CodeMoves
import Canon.Lemmas.Links3.Tangle.CutOpen

/-!
# Erasing crossings and joining end points

The strands through some crossings of a tangle diagram are pulled straight, and end points are
joined in pairs outside the strip.  The result does not depend on the order.

## Main results

* `Published3.Links.TangleMoves.straightened_eq`: pulling strands straight means cutting out pairs
  of opposite ends.
* `Published3.Links.TangleMoves.JoinsVia.erasesCarrying`, `JoinsVia.joinsEnds`: crossings erased
  before and after end points are joined.
-/

open TangleB RawPD Diagram Published3.TangleCode

namespace Published3.Links.TangleMoves

variable {a b c d : ℕ}

/-- Pulling strands straight in a raw code means cutting out pairs of opposite ends. -/
theorem straightened_eq (D : RawPD a b) (cs : List D.Crossing) :
    D.straightened cs =
        cutPairs D.edge ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl)) ∧
      D.closedStrands cs =
        cutCount D.edge ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl)) := by
  induction cs with
  | nil => exact ⟨rfl, D.closedStrands_nil⟩
  | cons c cs ih =>
    have h := Diagram.cutPairs_append D.edge
      ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl))
      ((strandPairs [c]).map (Prod.map Sum.inl Sum.inl))
    rw [strandPairs, List.reverse_cons, List.flatMap_append, List.map_append, h.1, h.2, ← ih.1,
      ← ih.2]
    refine ⟨rfl, Eq.trans ?_ (Nat.add_assoc _ _ _)⟩
    exact RawPD.closedStrands.eq_2 D c cs

/-- Erasing crossings leaves fewer crossings. -/
theorem numCrossings_lt_of_erasesCarrying {D D' : RawPD a b} {x : D'.Crossing}
    {cs : List D'.Crossing} {dir' : D'.Dart → Bool} {dir : D.Dart → Bool}
    (h : D'.ErasesCarrying (x :: cs) D dir' dir) : D.numCrossings < D'.numCrossings := by
  obtain ⟨f, r, ⟨-, hf, hx, -⟩, -⟩ := h
  have := Fintype.card_lt_of_injective_of_notMem f hf (b := x)
    fun ⟨k, hk⟩ => (hx x).1 List.mem_cons_self k hk
  simpa using this

/-- The pairs of opposite ends after a map of the crossings. -/
theorem strandPairs_map {m n : ℕ} (f : Fin m → Fin n) (cs : List (Fin m)) :
    strandPairs (cs.map f) =
      (strandPairs cs).map (Prod.map (fun x => (f x.1, x.2)) fun x => (f x.1, x.2)) := by
  rw [strandPairs, List.flatMap_map, strandPairs, List.map_flatMap]
  rfl

section CutPairs

variable {α : Type*} [DecidableEq α] {f : α → α}

/-- A pairing with pairs cut out has no fixed points. -/
theorem cutPairs_ne (h : ∀ x, f x ≠ x) (l : List (α × α)) (x : α) : cutPairs f l x ≠ x := by
  induction l generalizing f with
  | nil => exact h x
  | cons p l ih => exact ih (detach_ne h p.1 p.2)

/-- The two points of the first pair may be exchanged. -/
theorem cutPairs_swap (h₂ : ∀ x, f (f x) = x) (h : ∀ x, f x ≠ x) {x y : α} (hxy : x ≠ y)
    (l : List (α × α)) : cutPairs f ((y, x) :: l) = cutPairs f ((x, y) :: l) ∧
      cutCount f ((y, x) :: l) = cutCount f ((x, y) :: l) := by
  have h' : f y = x ↔ f x = y := ⟨fun h => h ▸ h₂ y, fun h => h ▸ h₂ x⟩
  simp only [cutPairs, cutCount, detach_comm h₂ h hxy.symm, h', true_and]

/-- The first two pairs may be exchanged. -/
theorem cutPairs_comm (h₂ : ∀ x, f (f x) = x) (h : ∀ x, f x ≠ x) {x y z w : α} (hxy : x ≠ y)
    (hzw : z ≠ w) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (l : List (α × α)) :
    cutPairs f ((x, y) :: (z, w) :: l) = cutPairs f ((z, w) :: (x, y) :: l) ∧
      cutCount f ((x, y) :: (z, w) :: l) = cutCount f ((z, w) :: (x, y) :: l) := by
  have h₁ := detach_detach_comm h₂ h hxy hzw hxz hxw hyz hyw
  have h₃ := count_detach_comm h₂ h hxy hzw hxz hxw hyz hyw
  simp only [cutPairs, cutCount, h₁, true_and]
  rw [← Nat.add_assoc, h₃, Nat.add_assoc]

/-- The two strands through a crossing are the same when its ends are numbered from another one
on. -/
theorem cutPairs_turn (h₂ : ∀ x, f (f x) = x) (h : ∀ x, f x ≠ x) {ψ : ZMod 4 → α}
    (hψ : Function.Injective ψ) (t : ZMod 4) (l : List (α × α)) :
    cutPairs f ((ψ (0 + t), ψ (2 + t)) :: (ψ (1 + t), ψ (3 + t)) :: l) =
        cutPairs f ((ψ 0, ψ 2) :: (ψ 1, ψ 3) :: l) ∧
      cutCount f ((ψ (0 + t), ψ (2 + t)) :: (ψ (1 + t), ψ (3 + t)) :: l) =
        cutCount f ((ψ 0, ψ 2) :: (ψ 1, ψ 3) :: l) := by
  have hne {i j : ZMod 4} (hij : i ≠ j) : ψ i ≠ ψ j := fun h => hij (hψ h)
  have h₁ := cutPairs_swap h₂ h (hne (show (0 : ZMod 4) ≠ 2 by decide)) ((ψ 1, ψ 3) :: l)
  have h₃ := cutPairs_swap h₂ h (hne (show (1 : ZMod 4) ≠ 3 by decide)) ((ψ 0, ψ 2) :: l)
  have hc {i j k m : ZMod 4} (hij : i ≠ j) (hkm : k ≠ m) (hik : i ≠ k) (him : i ≠ m) (hjk : j ≠ k)
      (hjm : j ≠ m) := cutPairs_comm h₂ h (hne hij) (hne hkm) (hne hik) (hne him) (hne hjk)
    (hne hjm) l
  have ht : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases ht t with rfl | rfl | rfl | rfl
  · simp only [add_zero, and_self]
  · change cutPairs f ((ψ 1, ψ 3) :: (ψ 2, ψ 0) :: l) = _ ∧
      cutCount f ((ψ 1, ψ 3) :: (ψ 2, ψ 0) :: l) = _
    have h₄ := hc (i := 1) (j := 3) (k := 2) (m := 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    exact ⟨h₄.1.trans h₁.1, h₄.2.trans h₁.2⟩
  · change cutPairs f ((ψ 2, ψ 0) :: (ψ 3, ψ 1) :: l) = _ ∧
      cutCount f ((ψ 2, ψ 0) :: (ψ 3, ψ 1) :: l) = _
    have h₄ := hc (i := 2) (j := 0) (k := 3) (m := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have h₅ := cutPairs_swap h₂ h (hne (show (1 : ZMod 4) ≠ 3 by decide)) ((ψ 2, ψ 0) :: l)
    have h₆ := hc (i := 1) (j := 3) (k := 2) (m := 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    exact ⟨h₄.1.trans (h₅.1.trans (h₆.1.trans h₁.1)), h₄.2.trans (h₅.2.trans (h₆.2.trans h₁.2))⟩
  · change cutPairs f ((ψ 3, ψ 1) :: (ψ 0, ψ 2) :: l) = _ ∧
      cutCount f ((ψ 3, ψ 1) :: (ψ 0, ψ 2) :: l) = _
    have h₄ := hc (i := 1) (j := 3) (k := 0) (m := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    exact ⟨h₃.1.trans h₄.1, h₃.2.trans h₄.2⟩

/-- The strands through the crossings of a list are the same when the ends at each crossing are
numbered from another one on. -/
theorem cutPairs_strandPairs_turn {n : ℕ} {ψ : Fin n × ZMod 4 → α} (hψ : Function.Injective ψ)
    (t : Fin n → ZMod 4) (cs : List (Fin n)) {f : α → α} (h₂ : ∀ x, f (f x) = x)
    (h : ∀ x, f x ≠ x) :
    cutPairs f ((strandPairs cs).map
          (Prod.map (fun x => ψ (x.1, x.2 + t x.1)) fun x => ψ (x.1, x.2 + t x.1))) =
        cutPairs f ((strandPairs cs).map (Prod.map ψ ψ)) ∧
      cutCount f ((strandPairs cs).map
          (Prod.map (fun x => ψ (x.1, x.2 + t x.1)) fun x => ψ (x.1, x.2 + t x.1))) =
        cutCount f ((strandPairs cs).map (Prod.map ψ ψ)) := by
  induction cs generalizing f with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have h₁ := cutPairs_turn h₂ h (hψ.comp (Prod.mk_right_injective c)) (t c)
      ((strandPairs cs).map
        (Prod.map (fun x => ψ (x.1, x.2 + t x.1)) fun x => ψ (x.1, x.2 + t x.1)))
    have h₃ := ih (f := detach (detach f (ψ (c, 0)) (ψ (c, 2))) (ψ (c, 1)) (ψ (c, 3)))
      (detach_detach (detach_detach h₂ _ _) _ _) (detach_ne (detach_ne h _ _) _ _)
    refine ⟨h₁.1.trans h₃.1, h₁.2.trans ?_⟩
    exact congrArg (fun m => _ + (_ + m)) h₃.2

end CutPairs

/-- The pairs of opposite ends at the crossings of a list, as pairs of ends of arcs. -/
def crossingPairs (D : RawPD a b) (cs : List D.Crossing) : List (D.Dart × D.Dart) :=
  (strandPairs cs).map (Prod.map Sum.inl Sum.inl)

/-- The ends at crossings and the end points that are joined are different. -/
theorem nodup_crossingPairs_append (D : RawPD c d) {cs : List D.Crossing} (hcs : cs.Nodup)
    {L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d))} (hL : (pairPoints L).Nodup) :
    (pairPoints (crossingPairs D cs ++ endPairs D L)).Nodup := by
  have h₁ : pairPoints (crossingPairs D cs) = (pairPoints (strandPairs cs)).map Sum.inl :=
    pairPoints_map _ _
  have h₂ : pairPoints (endPairs D L) = (pairPoints L).map Sum.inr := pairPoints_map _ L
  have h₃ : pairPoints (crossingPairs D cs ++ endPairs D L) =
      pairPoints (crossingPairs D cs) ++ pairPoints (endPairs D L) := List.flatMap_append
  rw [h₃, h₁, h₂]
  refine ((nodup_strandPairs hcs).map Sum.inl_injective).append (hL.map Sum.inr_injective)
    fun u hu hu' => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
  obtain ⟨y, -, h⟩ := List.mem_map.1 hu'
  exact Sum.inr_ne_inl h

/-- **Strands pulled straight and end points joined**, in either order. -/
theorem JoinsVia.cutPairs_crossingPairs {D : RawPD c d} {E : RawPD a b}
    {L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d))} {g : Fin a ⊕ Fin b → Fin c ⊕ Fin d}
    {e : E.Crossing ≃ D.Crossing} {r : E.Crossing → ZMod 4} (h : JoinsVia D L g E e r)
    (hL : (pairPoints L).Nodup) (hg : Function.Injective g) {cs : List E.Crossing}
    (hcs : cs.Nodup) :
    (∀ u, cutPairs (cutPairs D.edge (crossingPairs D (cs.map e))) (endPairs D L)
        (placeDart e r g u) = placeDart e r g (cutPairs E.edge (crossingPairs E cs) u)) ∧
      cutCount D.edge (crossingPairs D (cs.map e)) +
          cutCount (cutPairs D.edge (crossingPairs D (cs.map e))) (endPairs D L) =
        cutCount D.edge (endPairs D L) + cutCount E.edge (crossingPairs E cs) := by
  have h₁ := cutPairs_perm_and (List.perm_append_comm (l₁ := crossingPairs D (cs.map e))
    (l₂ := endPairs D L)) D.edge_edge D.edge_ne
    (nodup_crossingPairs_append D (hcs.map e.injective) hL)
  have h₂ := Diagram.cutPairs_append D.edge (crossingPairs D (cs.map e)) (endPairs D L)
  have h₃ := Diagram.cutPairs_append D.edge (endPairs D L) (crossingPairs D (cs.map e))
  rw [h₂.1, h₂.2, h₃.1, h₃.2] at h₁
  have h₄ := cutPairs_semiconj (placeDart_injective (D := D) e r hg) (crossingPairs E cs) h.2.1
  have h₅ := cutPairs_strandPairs_turn (ψ := fun x => (Sum.inl (e x.1, x.2) : D.Dart))
    (fun x y hxy => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl_injective hxy)
      exact Prod.ext (e.injective h₁) h₂) r cs (cutPairs_cutPairs D.edge_edge (endPairs D L))
    (cutPairs_ne D.edge_ne (endPairs D L))
  have h₆ : (crossingPairs E cs).map (Prod.map (placeDart (D := D) e r g) (placeDart e r g)) =
      (strandPairs cs).map (Prod.map (fun x => (Sum.inl (e x.1, x.2 + r x.1) : D.Dart))
        fun x => Sum.inl (e x.1, x.2 + r x.1)) := by
    rw [crossingPairs, List.map_map]
    rfl
  have h₇ : crossingPairs D (cs.map e) = (strandPairs cs).map
      (Prod.map (fun x => (Sum.inl (e x.1, x.2) : D.Dart)) fun x => Sum.inl (e x.1, x.2)) := by
    rw [crossingPairs, strandPairs_map, List.map_map]
    rfl
  rw [h₆, h₅.1, h₅.2, ← h₇] at h₄
  exact ⟨fun u => (congrFun h₁.1 _).trans (h₄.1 u), h₁.2.trans (congrArg _ h₄.2)⟩

section Erases

variable {D D' : RawPD c d} {E E' : RawPD a b} {L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d))}
  {g : Fin a ⊕ Fin b → Fin c ⊕ Fin d} {e' : E'.Crossing ≃ D'.Crossing} {r' : E'.Crossing → ZMod 4}
  {cs : List E'.Crossing} {f : D.Crossing → D'.Crossing} {s : D.Crossing → ZMod 4}
  {f₁ : E.Crossing → E'.Crossing} {s₁ : E.Crossing → ZMod 4} {e : E.Crossing ≃ D.Crossing}
  {r : E.Crossing → ZMod 4}

/-- Two ways from the ends of arcs of the smallest diagram to those of the largest one. -/
theorem placeDart_dartMap (h₁ : ∀ k, e' (f₁ k) = f (e k))
    (h₂ : ∀ k, s₁ k + r' (f₁ k) = r k + s (e k)) (u : E.Dart) :
    placeDart (D := D') e' r' g (dartMap f₁ s₁ u) =
      dartMap f s (placeDart (D := D) e r g u) := by
  rcases u with ⟨k, i⟩ | p
  · exact congrArg Sum.inl (Prod.ext (h₁ k)
      ((add_assoc i _ _).trans ((congrArg (i + ·) (h₂ k)).trans (add_assoc i _ _).symm)))
  · rfl

/-- A relabelling that need not hit all crossings keeps different ends of arcs different. -/
theorem dartMap_injective_of_injective (hf : Function.Injective f) :
    Function.Injective (dartMap (D := D) (D' := D') f s) := by
  rintro (⟨k, i⟩ | p) (⟨k', i'⟩ | p') h
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl_injective h)
    obtain rfl : k = k' := hf h₁
    exact congrArg (fun i => Sum.inl (k, i)) (add_right_cancel (G := ZMod 4) h₂)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Sum.inr_injective h)

/-- **Erasing crossings and joining end points.**  Let `D` be `D'` with crossings erased, and let
`E'` be `D'` with end points joined.  Then `E` is `D` with the same end points joined exactly when
it is `E'` with the same crossings erased. -/
theorem JoinsVia.edge_iff (hj : JoinsVia D' L g E' e' r') (hL : (pairPoints L).Nodup)
    (hg : Function.Injective g) (hcs : cs.Nodup) (he : D'.ErasesVia (cs.map e') D f s)
    (h₁ : ∀ k, e' (f₁ k) = f (e k)) (h₂ : ∀ k, s₁ k + r' (f₁ k) = r k + s (e k)) :
    ((∀ u, cutPairs D.edge (endPairs D L) (placeDart e r g u) = placeDart e r g (E.edge u)) ↔
      ∀ u, E'.straightened cs (dartMap f₁ s₁ u) = dartMap f₁ s₁ (E.edge u)) ∧
      D.loops + cutCount D.edge (endPairs D L) = E'.loops + E'.closedStrands cs := by
  obtain ⟨hl, hf, -, hedge, -⟩ := he
  have hι := dartMap_injective_of_injective (D := D) (D' := D') (s := s) hf
  have hs := straightened_eq D' (cs.map e')
  have hs' := straightened_eq E' cs
  have hr : (cs.map e').reverse = cs.reverse.map e' := List.map_reverse.symm
  obtain ⟨k₁, k₂⟩ := hj.cutPairs_crossingPairs hL hg (List.nodup_reverse.2 hcs)
  rw [← hr] at k₁ k₂
  have hL' : (endPairs D L).map (Prod.map (dartMap f s) (dartMap f s)) = endPairs D' L := by
    rw [endPairs, List.map_map]
    rfl
  obtain ⟨k₃, k₄⟩ := cutPairs_semiconj hι (endPairs D L)
    (e' := cutPairs D'.edge (crossingPairs D' (cs.map e').reverse)) (e := D.edge)
    (fun u => (congrFun hs.1 _).symm.trans (hedge u))
  rw [hL'] at k₃ k₄
  refine ⟨forall_congr' fun u => ?_, ?_⟩
  · rw [← hι.eq_iff, ← k₃, ← placeDart_dartMap h₁ h₂, ← placeDart_dartMap h₁ h₂, k₁,
      (placeDart_injective e' r' hg).eq_iff]
    exact Eq.congr_left (congrFun hs'.1 _).symm
  · rw [← k₄, hl, hj.1, Nat.add_assoc, Nat.add_assoc, hs.2, hs'.2]
    exact congrArg (D'.loops + ·) k₂

variable {dirD : D.Dart → Bool} {dirD' : D'.Dart → Bool} {dirE : E.Dart → Bool}
  {dirE' : E'.Dart → Bool}

/-- **Crossings erased before end points are joined** are crossings erased afterwards. -/
theorem JoinsVia.erasesCarrying (hj : JoinsVia D' L g E' e' r')
    (hd' : ∀ u, dirD' (placeDart e' r' g u) = dirE' u) (hcs : cs.Nodup)
    (he : D'.ErasesCarrying (cs.map e') D dirD' dirD) (h : JoinsEnds D L g E dirD dirE) :
    E'.ErasesCarrying cs E dirE' dirE := by
  obtain ⟨f, s, he, hd⟩ := he
  obtain ⟨hL, hg, -, e, r, hjD, hdD⟩ := h
  have h₁ (k : E.Crossing) : e' (e'.symm (f (e k))) = f (e k) := e'.apply_symm_apply _
  have h₂ (k : E.Crossing) : r k + s (e k) - r' (e'.symm (f (e k))) + r' (e'.symm (f (e k))) =
      r k + s (e k) := sub_add_cancel _ _
  have key := hj.edge_iff hL hg hcs he h₁ h₂
  have hp := placeDart_dartMap (g := g) h₁ h₂
  refine ⟨fun k => e'.symm (f (e k)), fun k => r k + s (e k) - r' (e'.symm (f (e k))),
    ⟨hjD.1.trans key.2, (e'.symm.injective.comp he.2.1).comp e.injective, fun c => ?_,
      key.1.1 hjD.2.1, fun x => ?_⟩, fun u => ?_⟩
  · rw [← List.mem_map_of_injective e'.injective, he.2.2.1, e.surjective.forall]
    exact forall_congr' fun k => not_congr (Equiv.symm_apply_eq e').symm
  · rw [← hj.2.2, ← hjD.2.2, ← he.2.2.2.2]
    exact congrArg D'.isOver (Sum.inl_injective (hp (Sum.inl x)))
  · rw [← hd', hp, hd, hdD]

/-- **Crossings erased after end points have been joined** may be erased before. -/
theorem JoinsVia.joinsEnds (hj : JoinsVia D' L g E' e' r') (hL : (pairPoints L).Nodup)
    (hg : Function.Injective g) (hLg : ∀ q, q ∈ pairPoints L ↔ ∀ p, g p ≠ q)
    (hd' : ∀ u, dirD' (placeDart e' r' g u) = dirE' u) (hcs : cs.Nodup)
    (he : D'.ErasesCarrying (cs.map e') D dirD' dirD) (h : E'.ErasesCarrying cs E dirE' dirE) :
    JoinsEnds D L g E dirD dirE := by
  obtain ⟨f, s, he, hd⟩ := he
  obtain ⟨f₁, s₁, hE, hdE⟩ := h
  have hmem (c : E'.Crossing) : (∃ j, f j = e' c) ↔ ∃ k, f₁ k = c := by
    have h := (List.mem_map_of_injective e'.injective (a := c)).symm.trans (he.2.2.1 (e' c))
    have h' := h.symm.trans (hE.2.2.1 c)
    rw [← not_iff_not, not_exists, not_exists]
    exact h'
  choose e₀ h₀ using fun k => (hmem (f₁ k)).2 ⟨k, rfl⟩
  have hbij : Function.Bijective e₀ := by
    refine ⟨fun k k' hk => hE.2.1 (e'.injective ?_), fun j => ?_⟩
    · rw [← h₀, ← h₀, hk]
    · obtain ⟨k, hk⟩ := (hmem (e'.symm (f j))).1 ⟨j, (e'.apply_symm_apply _).symm⟩
      exact ⟨k, he.2.1 ((h₀ k).trans ((congrArg e' hk).trans (e'.apply_symm_apply _)))⟩
  let e : E.Crossing ≃ D.Crossing := Equiv.ofBijective e₀ hbij
  have h₁ (k : E.Crossing) : e' (f₁ k) = f (e k) := (h₀ k).symm
  have h₂ (k : E.Crossing) : s₁ k + r' (f₁ k) = s₁ k + r' (f₁ k) - s (e k) + s (e k) :=
    (sub_add_cancel _ _).symm
  have key := hj.edge_iff hL hg hcs he h₁ h₂
  have hp := placeDart_dartMap (g := g) h₁ h₂
  refine ⟨hL, hg, hLg, e, fun k => s₁ k + r' (f₁ k) - s (e k),
    ⟨hE.1.trans key.2.symm, key.1.2 hE.2.2.2.1, fun x => ?_⟩, fun u => ?_⟩
  · rw [← hE.2.2.2.2, ← hj.2.2, ← he.2.2.2.2]
    exact congrArg D'.isOver (Sum.inl_injective (hp (Sum.inl x))).symm
  · rw [← hd, ← hp, hd', hdE]

end Erases

end Published3.Links.TangleMoves

import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group

/-!
# Colourings of a closed braid

A colouring of the top ends of a braid word by elements of a group travels down the word: at a
crossing the strand that passes under is conjugated by the one over it. The labellings of the
edges of the closed-up word that obey the Wirtinger relations are exactly the colourings that
come back to themselves at the bottom, so a homomorphism from the Wirtinger group of the closure
is given by such a colouring and a value for each free circle.

## Main results

* `Canon.BraidWord.isWirtingerLabelling_slotColour`
* `Canon.BraidWord.slotColour_topValue`
* `Canon.BraidWord.colourThrough_topValue`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ} {G : Type*} [Group G]

/-- The colours just below a crossing of downward strands, from those just above it. -/
def letterColour (l : Fin (n - 1) × Bool) (x : Fin n → G) : Fin n → G := fun p =>
  if p = left l.1 then
    (if l.2 then x (right l.1) else (x (left l.1))⁻¹ * x (right l.1) * x (left l.1))
  else if p = right l.1 then
    (if l.2 then x (right l.1) * x (left l.1) * (x (right l.1))⁻¹ else x (left l.1))
  else x p

theorem letterColour_of_ne {l : Fin (n - 1) × Bool} {x : Fin n → G} {p : Fin n}
    (h₁ : p ≠ left l.1) (h₂ : p ≠ right l.1) : letterColour l x p = x p := by
  simp [letterColour, h₁, h₂]

/-- A homomorphism commutes with the passage of colours through a crossing. -/
theorem map_letterColour {H : Type*} [Group H] (φ : G →* H) (l : Fin (n - 1) × Bool)
    (x : Fin n → G) : φ ∘ letterColour l x = letterColour l (φ ∘ x) := by
  funext p
  simp only [Function.comp_apply, letterColour]
  split_ifs <;> simp

/-- The colours below a whole word, from those on top. -/
def colourThrough : BraidWord n → (Fin n → G) → Fin n → G
  | [], x => x
  | l :: w, x => colourThrough w (letterColour l x)

theorem colourThrough_append : ∀ (u v : BraidWord n) (x : Fin n → G),
    colourThrough (u ++ v : BraidWord n) x = colourThrough v (colourThrough u x)
  | [], _, _ => rfl
  | l :: u, v, x => colourThrough_append u v (letterColour l x)

/-- A homomorphism commutes with the passage of colours through a word. -/
theorem map_colourThrough {H : Type*} [Group H] (φ : G →* H) :
    ∀ (w : BraidWord n) (x : Fin n → G), φ ∘ colourThrough w x = colourThrough w (φ ∘ x)
  | [], _ => rfl
  | l :: w, x => by rw [colourThrough, map_colourThrough φ w, map_letterColour, colourThrough]

variable (w : BraidWord n)

/-- The colours just above the crossing number `k`. -/
def colourAt (x : Fin n → G) (k : ℕ) : Fin n → G := colourThrough (w.take k) x

theorem colourAt_zero (x : Fin n → G) : colourAt w x 0 = x := by simp [colourAt, colourThrough]

theorem colourAt_length (x : Fin n → G) : colourAt w x w.length = colourThrough w x := by
  simp [colourAt]

theorem colourAt_succ (x : Fin n → G) (c : Fin w.length) :
    colourAt w x (c + 1) = letterColour (w.get c) (colourAt w x c) := by
  unfold colourAt
  rw [List.take_succ_eq_append_getElem c.isLt, colourThrough_append]
  rfl

variable {w}

/-- A position that no crossing touches on the way keeps its colour. -/
theorem colourAt_eq_of_untouched (x : Fin n → G) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ w.length)
    (p : Fin n) (h : ∀ c : Fin w.length, k ≤ c → (c : ℕ) < m → ¬ w.Touches c p) :
    colourAt w x m p = colourAt w x k p := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hc := h ⟨m, hm⟩ hkm (Nat.lt_succ_self m)
    rw [show m + 1 = ((⟨m, hm⟩ : Fin w.length) : ℕ) + 1 from rfl, colourAt_succ,
      letterColour_of_ne (fun e => hc (.inl e)) (fun e => hc (.inr e))]
    exact ih (by omega) fun c h₁ h₂ => h c h₁ (by omega)

variable (w)

/-- The colour of an edge-end of the closed-up word. -/
def slotColour (x : Fin n → G) (s : Fin w.length × Fin 4) : G :=
  colourAt w x ((s.1 : ℕ) + if w.slotIsOut s then 1 else 0) (w.slotPos s)

/-- The colour of a slot by the sign of its crossing. -/
theorem slotColour_mk (x : Fin n → G) (c : Fin w.length) (s : Fin 4) {b : Bool}
    (hb : (w.get c).2 = b) :
    slotColour w x (c, s) = colourAt w x ((c : ℕ) + if ![false, b, true, !b] s then 1 else 0)
      (if slotIsRight b s then right (w.get c).1 else left (w.get c).1) := by
  subst hb; rfl

theorem slotColour_slotOf (x : Fin n → G) {c : Fin w.length} {p : Fin n} (h : w.Touches c p)
    (out : Bool) :
    slotColour w x (slotOf w c out p) = colourAt w x ((c : ℕ) + if out then 1 else 0) p := by
  simp only [slotColour, slotPos_slotOf h, slotIsOut_slotOf]
  rfl

variable {w}

/-- The edge from a bottom slot goes to the top slot of the next crossing in its position. -/
theorem closureEdge_slotOf_out {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.closureEdge (slotOf w c true p) = slotOf w (w.nextCrossing p c) false p :=
  edge_slotOf_out h

/-- The colours at the two ends of an edge agree. -/
theorem slotColour_edge_out {x : Fin n → G} (hx : colourThrough w x = x) {c : Fin w.length}
    {p : Fin n} (h : w.Touches c p) :
    slotColour w x (w.closureEdge (slotOf w c true p)) =
      slotColour w x (slotOf w c true p) := by
  rw [closureEdge_slotOf_out h, slotColour_slotOf w x (w.touches_nextCrossing h),
    slotColour_slotOf w x h]
  simp only [Bool.false_eq_true, if_false, if_true, add_zero]
  rcases nextCrossing_spec h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact colourAt_eq_of_untouched x (Nat.succ_le_of_lt h₁) (w.nextCrossing p c).isLt.le p
      fun j hj hj' => h₂ j hj hj'
  · rw [colourAt_eq_of_untouched x (Nat.zero_le _) (w.nextCrossing p c).isLt.le p
      fun j _ hj' => h₂ j hj', colourAt_zero,
      ← colourAt_eq_of_untouched x (Nat.succ_le_of_lt c.isLt) le_rfl p fun j hj _ => h₁ j hj,
      colourAt_length, hx]

/-- A colouring that comes back to itself labels the edges by the Wirtinger relations. -/
theorem isWirtingerLabelling_slotColour {x : Fin n → G} (hx : colourThrough w x = x) :
    w.closureDiagram.IsWirtingerLabelling (slotColour w x) where
  edge := fun (s : Fin w.length × Fin 4) => by
    change slotColour w x (w.closureEdge s) = slotColour w x s
    cases ho : w.slotIsOut s
    · have he : w.slotIsOut (w.closureEdge s) = true := by simp [slotIsOut_closureEdge, ho]
      have h' := slotColour_edge_out hx (w.touches_slotPos (w.closureEdge s))
      rw [← he, slotOf_slotPos, closureEdge_closureEdge] at h'
      exact h'.symm
    · have h' := slotColour_edge_out hx (w.touches_slotPos s)
      rw [← ho, slotOf_slotPos] at h'
      exact h'
  upper := fun (c : Fin w.length) => by
    change slotColour w x ((c, 1) : Fin w.length × Fin 4) =
      slotColour w x ((c, 3) : Fin w.length × Fin 4)
    have hne := (left_ne_right (w.get c).1).symm
    rcases Bool.eq_false_or_eq_true (w.get c).2 with hb | hb <;>
      simp only [slotColour_mk w x c _ hb] <;>
      simp [slotIsRight, colourAt_succ w x c, letterColour, hb, hne, -List.get_eq_getElem]
  lower := fun (c : Fin w.length) => by
    change slotColour w x ((c, 2) : Fin w.length × Fin 4) =
      if (w.get c).2 then slotColour w x ((c, 1) : Fin w.length × Fin 4) *
          slotColour w x ((c, 0) : Fin w.length × Fin 4) *
          (slotColour w x ((c, 1) : Fin w.length × Fin 4))⁻¹
      else (slotColour w x ((c, 1) : Fin w.length × Fin 4))⁻¹ *
          slotColour w x ((c, 0) : Fin w.length × Fin 4) *
          slotColour w x ((c, 1) : Fin w.length × Fin 4)
    have hne := (left_ne_right (w.get c).1).symm
    rcases Bool.eq_false_or_eq_true (w.get c).2 with hb | hb <;>
      simp only [slotColour_mk w x c _ hb] <;>
      simp [slotIsRight, colourAt_succ w x c, letterColour, hb, hne, -List.get_eq_getElem]

variable (w)

/-- The value at the top of each position: that of the highest edge-end there, or the given one
for a free circle. -/
def topValue (g : Fin w.length × Fin 4 → G)
    (t : {p : Fin n // ¬ IsTouched w p} → G) (p : Fin n) : G :=
  open Classical in
  if h : IsTouched w p then g (slotOf w (exists_isFirst h).choose false p) else t ⟨p, h⟩

variable {w}

omit [Group G] in
theorem topValue_of_isFirst (g : Fin w.length × Fin 4 → G)
    (t : {p : Fin n // ¬ IsTouched w p} → G) {c : Fin w.length} {p : Fin n}
    (h : IsFirst w c p) : topValue w g t p = g (slotOf w c false p) := by
  rw [topValue, dif_pos ⟨c, h.1⟩, (exists_isFirst (w := w) ⟨c, h.1⟩).choose_spec.unique h]

omit [Group G] in
theorem topValue_of_not_isTouched (g : Fin w.length × Fin 4 → G)
    (t : {p : Fin n // ¬ IsTouched w p} → G) {p : Fin n} (h : ¬ IsTouched w p) :
    topValue w g t p = t ⟨p, h⟩ := dif_neg h

theorem topValue_slotColour {x : Fin n → G} :
    topValue w (slotColour w x) (fun p => x p.1) = x := by
  funext p
  by_cases h : IsTouched w p
  · obtain ⟨c, hc⟩ := exists_isFirst h
    rw [topValue_of_isFirst _ _ hc, slotColour_slotOf w x hc.1]
    simp only [Bool.false_eq_true, if_false, add_zero]
    rw [colourAt_eq_of_untouched x (Nat.zero_le _) c.isLt.le p fun j _ hj => hc.2 j hj,
      colourAt_zero]
  · rw [topValue_of_not_isTouched _ _ h]

/-- A labelling takes one value at the two ends of an edge. -/
theorem edgeEq {g : Fin w.length × Fin 4 → G} (hg : w.closureDiagram.IsWirtingerLabelling g)
    (s : Fin w.length × Fin 4) : g (w.closureEdge s) = g s :=
  hg.edge s

/-- Going down from the top values one meets the labels: next in each position is the label of
the next edge-end, or the top value if there is none. -/
theorem colourAt_topValue_spec {g : Fin w.length × Fin 4 → G}
    (hg : w.closureDiagram.IsWirtingerLabelling g) (t : {p : Fin n // ¬ IsTouched w p} → G) :
    ∀ k ≤ w.length, ∀ p,
      (∀ c : Fin w.length, k ≤ c → w.Touches c p →
        (∀ j : Fin w.length, k ≤ j → j < c → ¬ w.Touches j p) →
          colourAt w (topValue w g t) k p = g (slotOf w c false p)) ∧
      ((∀ c : Fin w.length, k ≤ c → ¬ w.Touches c p) →
        colourAt w (topValue w g t) k p = topValue w g t p) := by
  intro k hk
  induction k with
  | zero =>
    intro p
    simp only [colourAt_zero]
    exact ⟨fun c _ hc hmin => topValue_of_isFirst _ _ ⟨hc, fun j hj => hmin j (Nat.zero_le _) hj⟩,
      fun _ => trivial⟩
  | succ k ih =>
    intro p
    let d : Fin w.length := ⟨k, hk⟩
    have ih' := fun q => ih (by omega) q
    rw [show k + 1 = (d : ℕ) + 1 from rfl, colourAt_succ]
    by_cases hp : w.Touches d p
    · -- the colour just below the crossing is the label of the edge-end there
      have hin : ∀ q, w.Touches d q →
          colourAt w (topValue w g t) d q = g (slotOf w d false q) := fun q hq =>
        (ih' q).1 d le_rfl hq fun j h₁ h₂ _ => absurd h₂ (not_lt.2 h₁)
      have hout : letterColour (w.get d) (colourAt w (topValue w g t) d) p =
          g (slotOf w d true p) := by
        have hne := left_ne_right (w.get d).1
        have hl := hin _ (.inl rfl)
        have hr := hin _ (.inr rfl)
        have hu := hg.upper d
        have hlo := hg.lower d
        rw [show w.closureDiagram.isPositive d = (w.get d).2 from rfl] at hlo
        change g ((d, 1) : Fin w.length × Fin 4) = g ((d, 3) : Fin w.length × Fin 4) at hu
        change g ((d, 2) : Fin w.length × Fin 4) =
          if (w.get d).2 then g ((d, 1) : Fin w.length × Fin 4) *
            g ((d, 0) : Fin w.length × Fin 4) * (g ((d, 1) : Fin w.length × Fin 4))⁻¹
          else (g ((d, 1) : Fin w.length × Fin 4))⁻¹ * g ((d, 0) : Fin w.length × Fin 4) *
            g ((d, 1) : Fin w.length × Fin 4) at hlo
        rcases hp with rfl | rfl <;>
          rcases Bool.eq_false_or_eq_true (w.get d).2 with hb | hb <;>
          simp only [slotOf, slotAt, hb, Bool.false_eq_true, if_false, if_true, decide_true,
            decide_false, hne] at hl hr hu hlo ⊢ <;>
          simp [letterColour, hb, hl, hr, hu, hlo, hne.symm, -List.get_eq_getElem]
      rw [hout]
      have hnext := nextCrossing_spec hp
      refine ⟨fun c hc hcp hmin => ?_, fun hnone => ?_⟩
      · have hdc : d < c := hc
        have hcc : w.nextCrossing p d = c := by
          rcases hnext with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
          · rcases lt_trichotomy (w.nextCrossing p d) c with e | e | e
            · exact absurd (w.touches_nextCrossing hp) (hmin _ h₁ e)
            · exact e
            · exact absurd hcp (h₂ c hdc e)
          · exact absurd hcp (h₁ c hdc)
        rw [← edgeEq hg (slotOf w d true p), closureEdge_slotOf_out hp, hcc]
      · rcases hnext with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · exact absurd (w.touches_nextCrossing hp) (hnone _ h₁)
        · rw [topValue_of_isFirst g t ⟨w.touches_nextCrossing hp, h₂⟩,
            ← edgeEq hg (slotOf w d true p), closureEdge_slotOf_out hp]
    · rw [letterColour_of_ne (fun e => hp (.inl e)) (fun e => hp (.inr e))]
      refine ⟨fun c hc hcp hmin => (ih' p).1 c (Nat.le_of_succ_le hc) hcp fun j h₁ h₂ => ?_,
        fun hnone => (ih' p).2 fun c hc => ?_⟩
      · rcases eq_or_lt_of_le (show (d : ℕ) ≤ j from h₁) with e | e
        · exact (Fin.ext e : d = j) ▸ hp
        · exact hmin j e h₂
      · rcases eq_or_lt_of_le (show (d : ℕ) ≤ c from hc) with e | e
        · exact (Fin.ext e : d = c) ▸ hp
        · exact hnone c e

/-- The top values of a labelling come back to themselves. -/
theorem colourThrough_topValue {g : Fin w.length × Fin 4 → G}
    (hg : w.closureDiagram.IsWirtingerLabelling g) (t : {p : Fin n // ¬ IsTouched w p} → G) :
    colourThrough w (topValue w g t) = topValue w g t := by
  funext p
  rw [← colourAt_length]
  exact (colourAt_topValue_spec hg t _ le_rfl p).2 fun c hc => absurd c.isLt (not_lt.2 hc)

/-- A labelling is the colouring given by its top values. -/
theorem slotColour_topValue {g : Fin w.length × Fin 4 → G}
    (hg : w.closureDiagram.IsWirtingerLabelling g) (t : {p : Fin n // ¬ IsTouched w p} → G) :
    slotColour w (topValue w g t) = g := by
  have key : ∀ (c : Fin w.length) (p : Fin n), w.Touches c p →
      slotColour w (topValue w g t) (slotOf w c false p) = g (slotOf w c false p) := by
    intro c p h
    rw [slotColour_slotOf w _ h]
    exact (colourAt_topValue_spec hg t c c.isLt.le p).1 c le_rfl h
      fun j h₁ h₂ _ => absurd h₂ (not_lt.2 h₁)
  have hl := isWirtingerLabelling_slotColour (colourThrough_topValue hg t)
  refine funext fun (s : Fin w.length × Fin 4) => ?_
  cases ho : w.slotIsOut s
  · have hs : slotOf w s.1 false (w.slotPos s) = s := ho ▸ slotOf_slotPos s
    rw [← hs]
    exact key _ _ (w.touches_slotPos s)
  · have hs : slotOf w s.1 true (w.slotPos s) = s := ho ▸ slotOf_slotPos s
    rw [← hs, ← edgeEq hl (slotOf w s.1 true (w.slotPos s)),
        ← edgeEq hg (slotOf w s.1 true (w.slotPos s)),
      closureEdge_slotOf_out (w.touches_slotPos s)]
    exact key _ _ (w.touches_nextCrossing (w.touches_slotPos s))

end Canon.BraidWord

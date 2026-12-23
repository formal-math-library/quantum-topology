/-
Shortcuts carried by maps given by walks.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMap
import Canon.Lemmas.LowDimensionalTopology.Tower.Shortcuts

/-!
# Shortcuts along maps given by walks

A map given by walks that runs backwards on reversed edges carries a path backwards to the image
backwards.  If the nodes of a graph over the vertices of the source have tracks into a graph over
the target along which every step has a shortcut, then every shortcut has one.

## Main results

* `LowDimensionalTopology.Tower.IsWalkMap.walkImage_join`, `LowDimensionalTopology.Tower.IsWalkMap.walkImage_reverse`.
* `LowDimensionalTopology.Tower.IsShortcut.bind_map`: shortcuts along a map.
* `LowDimensionalTopology.Tower.exists_slideWalk_of_chain`: chains of slides are walks in the surface.
-/

namespace LowDimensionalTopology.Tower

variable {U V α β : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop} {L A B B' : ℕ}
  {f : U → V} {π : U → U → List V}

namespace IsWalkMap

/-- A face relation gives the steps of tracks from the edges. -/
theorem track_step {a b : V} (hF : IsFaceRel F) (h : F a a b) : F a b a ∧ F b a b :=
  ⟨hF.rot h, hF.rot (hF.dup (hF.swap (hF.rot h)))⟩

/-- The image of two paths in a row. -/
theorem walkImage_join (h : IsWalkMap G F L A f π) {u v : List U} {a b : U}
    (hu : u.getLast? = some a) (hv : v.head? = some b) :
    walkImage f π (u ++ v) =
      walkImage f π u ++ ((π a b).tail ++ (walkImage f π v).tail) := by
  obtain ⟨u, rfl⟩ := exists_eq_concat hu
  obtain ⟨v, rfl⟩ := exists_eq_cons hv
  rw [List.append_assoc, List.singleton_append, h.walkImage_append u a (b :: v), walkImage]
  obtain ⟨p, hp⟩ := exists_eq_cons (h.ends a b).1
  rw [hp]
  rfl

/-- The image of a path backwards is the image backwards. -/
theorem walkImage_reverse (h : IsWalkMap G F L A f π) (hrev : ∀ a b, π b a = (π a b).reverse) :
    ∀ w : List U, walkImage f π w.reverse = (walkImage f π w).reverse
  | [] => rfl
  | [a] => rfl
  | a :: b :: w => by
    have ih := walkImage_reverse h hrev (b :: w)
    obtain ⟨t, ht⟩ := exists_eq_cons (h.head?_walkImage b w)
    obtain ⟨p, hp⟩ := exists_eq_cons (h.ends b a).1
    have hab : (π a b).reverse = f b :: p := by rw [← hrev a b, hp]
    rw [show (a :: b :: w).reverse = w.reverse ++ b :: [a] by simp, h.walkImage_append,
      show w.reverse ++ [b] = (b :: w).reverse by simp, ih]
    simp only [walkImage, List.reverse_append, List.tail_cons, List.append_nil, hp, hab, ht,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The image of a track is a track. -/
theorem isTrack_walkImage (h : IsWalkMap G F L A f π) (hF : IsFaceRel F) {w : List U} {a b : U}
    (ha : w.head? = some a) (hb : w.getLast? = some b) (hw : w.IsChain fun x y => G x x y)
    (hlen : w.length ≤ B) : IsTrack F (L * B + 1) (walkImage f π w) (f a) (f b) := by
  obtain ⟨v, hv⟩ := exists_eq_cons ha
  obtain ⟨u, hu⟩ := exists_eq_concat hb
  refine ⟨?_, ?_, (h.isChain_walkImage w hw).imp fun x y e => track_step hF e, ?_⟩
  · rw [hv]
    exact h.head?_walkImage a v
  · rw [hu]
    exact h.getLast?_walkImage u b
  · have := h.length_walkImage w hw
    have := Nat.mul_le_mul_left L (show w.length - 1 ≤ B by omega)
    omega

end IsWalkMap

namespace IsShortcut

variable {R : α → α → Prop} {p : α → V} {R' : β → β → Prop} {ν : β → U} {r : β → α}
  {τ : β → List V}

/-- A walk of the first graph, taken step by step through the map. -/
theorem exists_walk_map (h : IsWalkMap G F L A f π)
    (hτ : ∀ x, IsTrack F B (τ x) (p (r x)) (f (ν x)))
    (hR : ∀ x y, R' x y →
      IsShortcut F R p B (τ x ++ (π (ν x) (ν y) ++ (τ y).reverse)) (r x) (r y)) :
    ∀ {l : List β} {x y : β}, l.head? = some x → l.getLast? = some y → l.IsChain R' →
      ∃ m : List α, m.head? = some (r x) ∧ m.getLast? = some (r y) ∧ m.IsChain R ∧
        m.length ≤ B * l.length + 1 ∧
        MovesWithin F ((5 * B + 5) * l.length) (m.map p)
          (τ x ++ (walkImage f π (l.map ν) ++ (τ y).reverse))
  | [], x, y, hx, _, _ => by simp at hx
  | [z], x, y, hx, hy, _ => by
    obtain rfl : z = x := by simpa using hx
    obtain rfl : z = y := by simpa using hy
    refine ⟨[r z], rfl, rfl, List.isChain_singleton _, by simp, ?_⟩
    have h₁ := (hτ z).moves_append_reverse.symm
    have h₂ := MovesWithin.repeat_join (F := F) (hτ z).last (τ z).reverse
    exact (h₁.trans h₂).mono (by simp only [List.length_singleton]; omega)
  | z :: z' :: l, x, y, hx, hy, hl => by
    obtain rfl : z = x := by simpa using hx
    obtain ⟨hstep, hl'⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨s, hs₀, hs₁, hs, hslen, hsmove⟩ := hR _ _ hstep
    obtain ⟨m, hm₀, hm₁, hm, hmlen, hmmove⟩ := exists_walk_map h hτ hR (l := z' :: l) (x := z')
      rfl (by simpa [List.getLast?_cons_cons] using hy) hl'
    obtain ⟨t, rfl⟩ := exists_eq_cons hm₀
    refine ⟨s ++ t, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append, hs₀]
      rfl
    · cases t with
      | nil => simpa using hs₁.trans (by simpa using hm₁)
      | cons c t' =>
        rw [List.getLast?_append, show (c :: t').getLast? = some (r y) by
          simpa [List.getLast?_cons_cons] using hm₁]
        rfl
    · refine hs.append (List.IsChain.of_cons hm) fun a ha c hc => ?_
      rw [hs₁, Option.mem_def, Option.some.injEq] at ha
      subst ha
      cases t with
      | nil => simp at hc
      | cons d t' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        exact hc ▸ (List.isChain_cons_cons.1 hm).1
    · simp only [List.length_append, List.length_cons, Nat.mul_succ] at hmlen ⊢
      omega
    · obtain ⟨e, he⟩ := exists_eq_cons (h.head?_walkImage (ν z') (l.map ν))
      have e₁ : MovesWithin F 1 ((s ++ t).map p) (s.map p ++ (r z' :: t).map p) := by
        simpa using MovesWithin.repeat_join (F := F) (w := s.map p) (b := p (r z'))
          (by rw [List.getLast?_map, hs₁]; rfl) (t.map p)
      have e₂ := (hsmove.append_right ((r z' :: t).map p)).trans
        (hmmove.append_left (τ z ++ (π (ν z) (ν z') ++ (τ z').reverse)))
      set rest := e ++ (τ y).reverse with hrest
      set P := π (ν z) (ν z')
      have hI : walkImage f π (List.map ν (z' :: l)) = f (ν z') :: e := he
      have e₃ : MovesWithin F (2 * B)
          (τ z ++ (P ++ (τ z').reverse) ++
            (τ z' ++ (walkImage f π ((z' :: l).map ν) ++ (τ y).reverse)))
          (τ z ++ P ++ (f (ν z') :: f (ν z') :: rest)) := by
        rw [hI]
        simpa [hrest, List.append_assoc] using
          (hτ z').moves_reverse_append.congr (τ z ++ P) (f (ν z') :: rest)
      have e₄ : MovesWithin F 1 (τ z ++ P ++ (f (ν z') :: f (ν z') :: rest))
          (τ z ++ P ++ (f (ν z') :: rest)) :=
        MovesWithin.of_move (PathMove.repeated (F := F) (τ z ++ P) rest (f (ν z')))
      have e₅ : MovesWithin F 1 (τ z ++ P ++ (f (ν z') :: rest))
          (τ z ++ (walkImage f π ((z :: z' :: l).map ν) ++ (τ y).reverse)) := by
        have := (MovesWithin.repeat_join (F := F) (h.ends (ν z) (ν z')).2 rest).symm.append_left
          (τ z)
        simpa [P, walkImage, he, hrest, List.append_assoc] using this
      refine ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅).mono ?_
      simp only [List.length_cons, Nat.mul_succ]
      omega

/-- **Shortcuts are carried along a map**, through the tracks. -/
theorem bind_map (h : IsWalkMap G F L A f π)
    (hτ : ∀ x, IsTrack F B (τ x) (p (r x)) (f (ν x)))
    (hR : ∀ x y, R' x y →
      IsShortcut F R p B (τ x ++ (π (ν x) (ν y) ++ (τ y).reverse)) (r x) (r y))
    {w : List U} {x y : β} (hw : IsShortcut G R' ν B' w x y) :
    IsShortcut F R p (6 * (B + 1) * (B' + 1) + B' * A)
      (τ x ++ (walkImage f π w ++ (τ y).reverse)) (r x) (r y) := by
  obtain ⟨l, hx, hy, hl, hlen, hmove⟩ := hw
  obtain ⟨m, hm₀, hm₁, hm, hmlen, hmmove⟩ := exists_walk_map h hτ hR hx hy hl
  have hB := Nat.mul_le_mul_left B hlen
  have hB' := Nat.mul_le_mul_left (5 * B + 5) hlen
  refine ⟨m, hm₀, hm₁, hm, hmlen.trans ?_,
    (hmmove.trans (((h.movesWithin hmove).append_right (τ y).reverse).append_left (τ x))).mono ?_⟩
  · nlinarith [Nat.zero_le (B' * A)]
  · nlinarith

end IsShortcut

variable {X : V → V → Prop}

/-- A chain of slides is a walk in the surface. -/
theorem exists_slideWalk_of_chain :
    ∀ {l : List (V × V)} {p q : V × V}, l.head? = some p → l.getLast? = some q →
      l.IsChain (IsSlide F X) → X p.1 p.2 →
      SlideWalk F X p q (l.length - 1) (l.map Prod.fst) (l.map Prod.snd)
  | [], _, _, h, _, _, _ => by simp at h
  | [z], p, q, hp, hq, _, hX => by
    obtain rfl : z = p := by simpa using hp
    obtain rfl : z = q := by simpa using hq
    exact .single z.1 z.2 hX
  | z :: z' :: l, p, q, hp, hq, hl, _ => by
    obtain rfl : z = p := by simpa using hp
    obtain ⟨hs, hl'⟩ := List.isChain_cons_cons.1 hl
    exact .cons hs (exists_slideWalk_of_chain (l := z' :: l) rfl
      (by simpa [List.getLast?_cons_cons] using hq) hl' hs.2.1)

/-- A walk in the surface is a chain of slides. -/
theorem SlideWalk.exists_chain {p q : V × V} {k : ℕ} {L R : List V}
    (h : SlideWalk F X p q k L R) :
    ∃ l : List (V × V), l.head? = some p ∧ l.getLast? = some q ∧ l.IsChain (IsSlide F X) ∧
      l.length = k + 1 ∧ l.map Prod.fst = L ∧ l.map Prod.snd = R := by
  induction h with
  | single a b _ => exact ⟨[(a, b)], rfl, rfl, List.isChain_singleton _, rfl, rfl, rfl⟩
  | @cons a b p q k L R hs _ ih =>
    obtain ⟨l, h₀, h₁, h₂, h₃, h₄, h₅⟩ := ih
    refine ⟨(a, b) :: l, rfl, by rw [List.getLast?_cons, h₁]; rfl,
      List.isChain_cons.2 ⟨fun y hy => ?_, h₂⟩, by simp [h₃], by simp [h₄], by simp [h₅]⟩
    rw [h₀, Option.mem_def, Option.some.injEq] at hy
    exact hy ▸ hs

end LowDimensionalTopology.Tower

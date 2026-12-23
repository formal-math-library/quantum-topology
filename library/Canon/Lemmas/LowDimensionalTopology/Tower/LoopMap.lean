/-
Maps of complexes given by walks on the edges.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopSplitting

/-!
# Maps given by walks

A map of two complexes is given on the vertices, by a walk of at most `L` steps for each edge and
by at most `A` moves from the two walks round each face to the third.  Such a map carries moves of
paths to boundedly many moves, composes with multiplicative counts and restricts to the parts off
a marked surface.

## Main definitions

* `LowDimensionalTopology.Tower.IsWalk`, `LowDimensionalTopology.Tower.walkImage`, `LowDimensionalTopology.Tower.IsWalkMap`.

## Main results

* `LowDimensionalTopology.Tower.IsWalkMap.movesWithin`: images of paths within `n` moves are within `n * A`.
* `LowDimensionalTopology.Tower.IsWalkMap.comp`: composition.
* `LowDimensionalTopology.Tower.IsWalkMap.restrict`: the part off a surface.
-/

namespace LowDimensionalTopology.Tower

variable {U V W : Type*}

/-- Faces are closed under permutations and repetitions. -/
structure IsFaceRel (F : V → V → V → Prop) : Prop where
  swap : ∀ {a b c}, F a b c → F b a c
  rot : ∀ {a b c}, F a b c → F a c b
  dup : ∀ {a b c}, F a b c → F a a b

/-- The image of a path: the walks of its edges in a row. -/
def walkImage (f : U → V) (π : U → U → List V) : List U → List V
  | [] => []
  | [a] => [f a]
  | a :: b :: w => π a b ++ (walkImage f π (b :: w)).tail

/-- A map by walks of at most `L` steps on the edges, with at most `A` moves on every face. -/
structure IsWalkMap (G : U → U → U → Prop) (F : V → V → V → Prop) (L A : ℕ) (f : U → V)
    (π : U → U → List V) : Prop where
  self : ∀ a, π a a = [f a]
  ends : ∀ a b, (π a b).head? = some (f a) ∧ (π a b).getLast? = some (f b)
  walk : ∀ a b, G a a b → (π a b).IsChain (fun x y => F x x y) ∧ (π a b).length ≤ L + 1
  face : ∀ a b c, G a b c → MovesWithin F A (π a b ++ (π b c).tail) (π a c)

variable {G : U → U → U → Prop} {F : V → V → V → Prop} {H : W → W → W → Prop}
  {L L' A A' : ℕ} {f : U → V} {π : U → U → List V}

namespace IsWalkMap

/-- The first vertex of the image of a path. -/
theorem head?_walkImage (h : IsWalkMap G F L A f π) :
    ∀ (a : U) (w : List U), (walkImage f π (a :: w)).head? = some (f a)
  | a, [] => rfl
  | a, b :: w => by
    rw [walkImage, List.head?_append, (h.ends a b).1]
    rfl

/-- The image of a path in two parts. -/
theorem walkImage_append (h : IsWalkMap G F L A f π) :
    ∀ (u : List U) (x : U) (v : List U),
      walkImage f π (u ++ x :: v) = walkImage f π (u ++ [x]) ++ (walkImage f π (x :: v)).tail
  | [], x, v => by
    obtain ⟨l, hl⟩ := exists_eq_cons (h.head?_walkImage x v)
    rw [List.nil_append, List.nil_append, walkImage, hl]
    rfl
  | [a], x, v => by
    simp only [List.cons_append, List.nil_append, walkImage, List.tail_cons, List.append_nil]
  | a :: b :: u, x, v => by
    have ih := walkImage_append h (b :: u) x v
    obtain ⟨l, hl⟩ := exists_eq_cons (h.head?_walkImage b (u ++ [x]))
    simp only [List.cons_append, walkImage] at ih ⊢
    rw [ih, List.tail_append_of_ne_nil (by rw [hl]; simp)]
    simp [List.append_assoc]

/-- The last vertex of the image of a path. -/
theorem getLast?_walkImage (h : IsWalkMap G F L A f π) :
    ∀ (u : List U) (x : U), (walkImage f π (u ++ [x])).getLast? = some (f x)
  | [], x => rfl
  | [a], x => by
    simp only [List.cons_append, List.nil_append, walkImage, List.tail_cons, List.append_nil]
    exact (h.ends a x).2
  | a :: b :: u, x => by
    have ih := getLast?_walkImage h (b :: u) x
    obtain ⟨l, hl⟩ := exists_eq_cons (h.head?_walkImage b (u ++ [x]))
    simp only [List.cons_append] at ih hl ⊢
    rw [walkImage, hl, List.tail_cons, List.getLast?_append, (h.ends a b).2]
    rw [hl] at ih
    cases l with
    | nil => simpa using ih
    | cons y l => rw [List.getLast?_cons_cons] at ih; simp [ih]

/-- The image of a path along edges is a path along edges. -/
theorem isChain_walkImage (h : IsWalkMap G F L A f π) :
    ∀ w : List U, w.IsChain (fun a b => G a a b) →
      (walkImage f π w).IsChain fun a b => F a a b
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton _
  | a :: b :: w, hc => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.1 hc
    have ih := isChain_walkImage h (b :: w) hrest
    obtain ⟨l, hl⟩ := exists_eq_cons (h.head?_walkImage b w)
    rw [hl] at ih
    simp only [walkImage, hl, List.tail_cons]
    refine List.isChain_append.2 ⟨(h.walk a b hab).1, ?_, ?_⟩
    · cases l with
      | nil => exact List.isChain_nil
      | cons y l => exact (List.isChain_cons_cons.1 ih).2
    · intro x hx y hy
      rw [(h.ends a b).2, Option.mem_def, Option.some.injEq] at hx
      subst hx
      cases l with
      | nil => simp at hy
      | cons z l =>
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ (List.isChain_cons_cons.1 ih).1

/-- The length of the image of a path. -/
theorem length_walkImage (h : IsWalkMap G F L A f π) :
    ∀ w : List U, w.IsChain (fun a b => G a a b) →
      (walkImage f π w).length ≤ L * (w.length - 1) + 1
  | [], _ => Nat.zero_le _
  | [a], _ => by simp [walkImage]
  | a :: b :: w, hc => by
    have ih := length_walkImage h (b :: w) (List.isChain_cons_cons.1 hc).2
    have h₁ := (h.walk a b (List.isChain_cons_cons.1 hc).1).2
    simp only [walkImage, List.length_append, List.length_tail, List.length_cons,
      Nat.add_sub_cancel, Nat.mul_succ] at ih ⊢
    omega

/-- One move becomes at most `A` moves. -/
theorem movesWithin_of_move (h : IsWalkMap G F L A f π) {w w' : List U} (hm : PathMove G w w') :
    MovesWithin F A (walkImage f π w) (walkImage f π w') := by
  cases hm with
  | repeated u v a =>
    rw [h.walkImage_append u a (a :: v), h.walkImage_append u a v]
    obtain ⟨l, hl⟩ := exists_eq_cons (h.head?_walkImage a v)
    simp only [walkImage, h.self, hl, List.tail_cons, List.singleton_append]
    exact .refl _ _
  | face u v a b c hF =>
    rw [h.walkImage_append u a (b :: c :: v), h.walkImage_append u a (c :: v)]
    obtain ⟨p, hp⟩ := exists_eq_cons (h.ends a b).1
    obtain ⟨q, hq⟩ := exists_eq_cons (h.ends a c).1
    obtain ⟨r, hr⟩ := exists_eq_cons (h.ends b c).1
    obtain ⟨P, hP⟩ := exists_eq_concat (h.getLast?_walkImage u a)
    have hface := (h.face a b c hF).congr P (walkImage f π (c :: v)).tail
    simp only [walkImage, hp, hq, hr, List.cons_append, List.tail_cons] at hface ⊢
    rw [hP]
    simpa [List.append_assoc] using hface

/-- **Images of moves.** -/
theorem movesWithin (h : IsWalkMap G F L A f π) {n : ℕ} {w w' : List U}
    (hm : MovesWithin G n w w') : MovesWithin F (n * A) (walkImage f π w) (walkImage f π w') := by
  induction hm with
  | refl => exact .refl _ _
  | head hs _ ih =>
    exact ((hs.elim h.movesWithin_of_move fun hs => (h.movesWithin_of_move hs).symm).trans ih).mono
      (by rw [Nat.succ_mul, Nat.add_comm])

/-- **Composition.** -/
theorem comp (h : IsWalkMap G F L A f π) {g : V → W} {ρ : V → V → List W}
    (h' : IsWalkMap F H L' A' g ρ) :
    IsWalkMap G H (L' * L) (A * A') (g ∘ f) fun a b => walkImage g ρ (π a b) := by
  refine ⟨fun a => by rw [h.self, walkImage]; rfl, fun a b => ?_, fun a b hab => ?_,
    fun a b c habc => ?_⟩
  · obtain ⟨p, hp⟩ := exists_eq_cons (h.ends a b).1
    obtain ⟨q, hq⟩ := exists_eq_concat (h.ends a b).2
    refine ⟨hp ▸ h'.head?_walkImage (f a) p, ?_⟩
    rw [hq, h'.getLast?_walkImage q (f b)]
    rfl
  · refine ⟨h'.isChain_walkImage _ (h.walk a b hab).1,
      (h'.length_walkImage _ (h.walk a b hab).1).trans ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_left L' (by
      have := (h.walk a b hab).2; omega)) 1
  · have := h'.movesWithin (h.face a b c habc)
    obtain ⟨p, hp⟩ := exists_eq_concat (h.ends a b).2
    obtain ⟨q, hq⟩ := exists_eq_cons (h.ends b c).1
    rw [hp, hq, List.tail_cons, List.append_assoc, List.singleton_append,
      h'.walkImage_append p (f b) q] at this
    show MovesWithin H (A * A')
      (walkImage g ρ (π a b) ++ (walkImage g ρ (π b c)).tail) (walkImage g ρ (π a c))
    rw [hp, hq]
    exact this

/-- **The part off a surface.**  When the walks are off the surface, the faces are filled off it
with at most `A * (Φ A + 5 * A + 6)` moves. -/
theorem restrict (h : IsWalkMap G F L A f π) {X : V → V → Prop} (hX : IsMarking F X)
    {G' : U → U → U → Prop} (hsub : ∀ a b c, G' a b c → G a b c) (hG' : IsFaceRel G')
    {Φ : ℕ → ℕ} (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
      SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
      MovesWithin (offFaces F X) (Φ (k + k')) L L')
    (hflat : ∀ a b, G' a a b → IsFlat X (π a b)) :
    IsWalkMap G' (offFaces F X) L (A * (Φ A + 5 * A + 6)) f π := by
  refine ⟨h.self, h.ends, fun a b hab => ⟨?_, (h.walk a b (hsub a a b hab)).2⟩,
    fun a b c habc => ?_⟩
  · have h₁ := List.isChain_iff_getElem.1 (h.walk a b (hsub a a b hab)).1
    have h₂ := List.isChain_iff_getElem.1 (hflat a b hab)
    exact List.isChain_iff_getElem.2 fun i hi => ⟨h₁ i hi, hX.irrefl _, h₂ i hi⟩
  · have hab := hflat a b (hG'.dup habc)
    have hbc := hflat b c (hG'.dup (hG'.rot (hG'.swap habc)))
    have hac := hflat a c (hG'.dup (hG'.rot habc))
    refine movesWithin_off hX hmono hfill ?_ hac (h.face a b c (hsub a b c habc))
    obtain ⟨q, hq⟩ := exists_eq_cons (h.ends b c).1
    rw [hq] at hbc ⊢
    refine List.isChain_append.2 ⟨hab, ?_, fun x hx y hy => ?_⟩
    · cases q with
      | nil => exact List.isChain_nil
      | cons y q => exact (List.isChain_cons_cons.1 hbc).2
    · rw [(h.ends a b).2, Option.mem_def, Option.some.injEq] at hx
      subst hx
      cases q with
      | nil => simp at hy
      | cons z q =>
        rw [List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ (List.isChain_cons_cons.1 hbc).1

end IsWalkMap

end LowDimensionalTopology.Tower

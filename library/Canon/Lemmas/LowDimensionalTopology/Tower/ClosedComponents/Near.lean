/-
Paths whose images under a map by walks are near, and loops on a dropped component.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Jumps

/-!
# Near paths

Two paths with the same ends are near when their images under a map by walks differ by few moves.
A loop on a closed component of an inside is near a point: its lift to the marked surface is null
on both sides, so it is filled off the surface.

## Main definitions

* `LowDimensionalTopology.Tower.IsNear`.

## Main results

* `PatternedComplex.Pattern.IsSplitMap.near_surface`: walks along a dropped component.
-/

namespace LowDimensionalTopology.Tower

variable {U V : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop} {L A n m : ℕ}
  {f : U → V} {π : U → U → List V}

/-- The paths have the same ends, and their images are within `n` moves. -/
structure IsNear (F : V → V → V → Prop) (f : U → V) (π : U → U → List V) (n : ℕ)
    (l l' : List U) : Prop where
  head : ∃ a, l.head? = some a ∧ l'.head? = some a
  last : ∃ b, l.getLast? = some b ∧ l'.getLast? = some b
  moves : MovesWithin F n (walkImage f π l) (walkImage f π l')

namespace IsNear

variable {l l' l'' : List U}

/-- A path is near itself. -/
theorem refl {a b : U} (ha : l.head? = some a) (hb : l.getLast? = some b) :
    IsNear F f π 0 l l :=
  ⟨⟨a, ha, ha⟩, ⟨b, hb, hb⟩, .refl _ _⟩

/-- More moves may be allowed. -/
theorem mono (h : IsNear F f π n l l') (hn : n ≤ m) : IsNear F f π m l l' :=
  ⟨h.head, h.last, h.moves.mono hn⟩

/-- Nearness is symmetric. -/
theorem symm (h : IsNear F f π n l l') : IsNear F f π n l' l :=
  ⟨h.head.imp fun _ e => e.symm, h.last.imp fun _ e => e.symm, h.moves.symm⟩

/-- Nearness is transitive, with bounds that add. -/
theorem trans (h : IsNear F f π n l l') (h' : IsNear F f π m l' l'') :
    IsNear F f π (n + m) l l'' := by
  obtain ⟨a, ha, ha'⟩ := h.head
  obtain ⟨b, hb, hb'⟩ := h.last
  obtain ⟨c, hc, hc'⟩ := h'.head
  obtain ⟨d, hd, hd'⟩ := h'.last
  obtain rfl : a = c := Option.some.inj (ha'.symm.trans hc)
  obtain rfl : b = d := Option.some.inj (hb'.symm.trans hd)
  exact ⟨⟨a, ha, hc'⟩, ⟨b, hb, hd'⟩, h.moves.trans h'.moves⟩

/-- Paths run backwards. -/
theorem reverse (h : IsNear F f π n l l') (hπ : IsWalkMap G F L A f π)
    (hrev : ∀ a b, π b a = (π a b).reverse) (hF : ∀ a b c, F a b c → F c b a) :
    IsNear F f π n l.reverse l'.reverse := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [List.head?_reverse] using h.last
  · simpa [List.getLast?_reverse] using h.head
  · rw [hπ.walkImage_reverse hrev, hπ.walkImage_reverse hrev]
    exact h.moves.reverse hF

/-- Paths follow one another. -/
theorem append {k k' : List U} (hπ : IsWalkMap G F L A f π) (h : IsNear F f π n l l')
    (h' : IsNear F f π m k k') : IsNear F f π (n + m) (l ++ k) (l' ++ k') := by
  obtain ⟨a, ha, ha'⟩ := h.head
  obtain ⟨b, hb, hb'⟩ := h.last
  obtain ⟨c, hc, hc'⟩ := h'.head
  obtain ⟨d, hd, hd'⟩ := h'.last
  have img : ∀ {l k : List U}, l.getLast? = some b → k.head? = some c →
      walkImage f π (l ++ k) =
        walkImage f π l ++ ((π b c).tail ++ (walkImage f π k).tail) := by
    intro l k hl hk
    obtain ⟨u, rfl⟩ := exists_eq_concat hl
    obtain ⟨v, rfl⟩ := exists_eq_cons hk
    rw [List.append_assoc, List.singleton_append, hπ.walkImage_append]
    obtain ⟨q, hq⟩ := exists_eq_cons (hπ.ends b c).1
    simp [walkImage, hq]
  have tl : ∀ {l : List U}, l.head? = some a → l.getLast? = some b →
      ∃ P, walkImage f π l ++ (π b c).tail = P ++ [f c] := by
    intro l hl₀ hl
    obtain ⟨u, rfl⟩ := exists_eq_concat hl
    obtain ⟨q, hq⟩ := exists_eq_cons (hπ.ends b c).1
    refine exists_eq_concat ?_
    have hlast := (hπ.ends b c).2
    rw [hq] at hlast
    rw [List.getLast?_append, hπ.getLast?_walkImage, hq, List.tail_cons]
    cases q with
    | nil => simpa using hlast
    | cons y q => rw [List.getLast?_cons_cons] at hlast; simp [hlast]
  refine ⟨⟨a, by simp [List.head?_append, ha], by simp [List.head?_append, ha']⟩,
    ⟨d, by simp [List.getLast?_append, hd], by simp [List.getLast?_append, hd']⟩, ?_⟩
  rw [img hb hc, img hb' hc']
  refine (h.moves.append_right _).trans ?_
  obtain ⟨P, hP⟩ := tl ha' hb'
  obtain ⟨v, rfl⟩ := exists_eq_cons hc
  obtain ⟨v', rfl⟩ := exists_eq_cons hc'
  obtain ⟨t, ht⟩ := exists_eq_cons (hπ.head?_walkImage c v)
  obtain ⟨t', ht'⟩ := exists_eq_cons (hπ.head?_walkImage c v')
  rw [← List.append_assoc, ← List.append_assoc, hP, ht, ht', List.tail_cons, List.tail_cons,
    List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append, ← ht,
    ← ht']
  exact h'.moves.append_left P

/-- Moves of paths give near paths. -/
theorem of_moves (hπ : IsWalkMap G F L A f π) {a b : U} (h : MovesWithin G n l l')
    (ha : l.head? = some a) (hb : l.getLast? = some b) (hb' : l'.getLast? = some b) :
    IsNear F f π (n * A) l l' :=
  ⟨⟨a, ha, h.head?_eq ▸ ha⟩, ⟨b, hb, hb'⟩, hπ.movesWithin h⟩

/-- Paths in a filled set with the same ends are near. -/
theorem of_filled (hπ : IsWalkMap G F L A f π) {S : Set U}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G a b c) {a b : U} (hl : ∀ x ∈ l, x ∈ S)
    (hl' : ∀ x ∈ l', x ∈ S) (ha : l.head? = some a) (ha' : l'.head? = some a)
    (hb : l.getLast? = some b) (hb' : l'.getLast? = some b) :
    IsNear F f π ((l.length + l'.length) * A) l l' :=
  .of_moves hπ ((MovesWithin.of_filled hS hl ha hb).trans
    (MovesWithin.of_filled hS hl' ha' hb').symm) ha hb hb'

/-- A vertex repeated at a joint may be left out. -/
theorem join (hπ : IsWalkMap G F L A f π) {a b : U} (hl : l.getLast? = some a)
    (ha : l'.head? = some a) (hb : l.head? = some b) :
    IsNear F f π 0 (l ++ l') (l ++ l'.tail) := by
  obtain ⟨u, rfl⟩ := exists_eq_concat hl
  obtain ⟨v, rfl⟩ := exists_eq_cons ha
  have hb' : u.head?.getD a = b := by
    simpa [List.head?_append] using hb
  refine ⟨⟨b, by simp [List.head?_append, hb'], by simp [List.head?_append, hb']⟩,
    ⟨((a :: v).getLast?).getD a, ?_, ?_⟩, ?_⟩
  · simp [List.getLast?_append, List.getLast?_cons]
  · cases v <;> simp [List.getLast?_append, List.getLast?_cons]
  · rw [List.tail_cons, List.append_assoc, List.append_assoc, List.singleton_append,
      List.singleton_append, hπ.walkImage_append u a (a :: v), hπ.walkImage_append u a v]
    obtain ⟨t, ht⟩ := exists_eq_cons (hπ.head?_walkImage a v)
    simp only [walkImage, hπ.self, ht, List.tail_cons, List.singleton_append]
    exact .refl _ _

/-- A path and back again is near its first vertex. -/
theorem backtrack (hπ : IsWalkMap G F L A f π) (hG : IsFaceRel G) {a : U}
    (hl : l.IsChain fun x y => G x x y) (ha : l.head? = some a) :
    IsNear F f π (2 * l.length * A) (l ++ l.reverse) [a] := by
  obtain ⟨t, rfl⟩ := exists_eq_cons ha
  obtain ⟨b, hb⟩ : ∃ b, (a :: t).getLast? = some b :=
    ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  have ht : IsTrack G (a :: t).length (a :: t) a b :=
    ⟨rfl, hb, hl.imp fun x y e => IsWalkMap.track_step hG e, le_rfl⟩
  exact .of_moves hπ ht.moves_append_reverse (b := a) rfl
    (by rw [List.getLast?_append, List.getLast?_reverse]; rfl) rfl

end IsNear

end LowDimensionalTopology.Tower

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {V : Type*} {F : V → V → V → Prop}
  {X : V → V → Prop} {pos : V → V → Prop} {L A B : ℕ} {f : C.Vertex → V}
  {π : C.Vertex → C.Vertex → List V} {s : Point P.count → Bool} {r : Point P.count → V × V}
  {τ : Point P.count → List V} {In : P.SplitNode → Prop} {Φ : ℕ → ℕ}

/-- **A loop on a dropped component is near a point.** -/
theorem IsSplitMap.near_loop (h : IsSplitMap F X pos f π B s r τ) (hIn : P.IsInside s In)
    (hπ : IsWalkMap C.CellFill F L A f π) (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
    (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {l r l' r' : List V}, SlideWalk F X p q k l r →
      SlideWalk F X p q k' l' r' → (∃ i, MovesWithin F i r r') →
      MovesWithin (offFaces F X) (Φ (k + k')) l l')
    {l : List (Point P.count)} {p : Point P.count} (hp : P.IsDropped In p)
    (h₀ : l.head? = some p) (h₁ : l.getLast? = some p) (hl : l.IsChain P.SurfaceStep) :
    IsNear F f π ((5 * B + 5) * l.length + Φ (B * l.length) + 6 * B + 8) (l.map pointVertex)
      [pointVertex p] := by
  obtain ⟨m, hm₀, hm₁, hm, hmlen, hmove⟩ := IsShortcut.exists_walk_map (p := Prod.fst)
    (R := IsSlide F X) hπ h.track h.surface h₀ h₁ hl
  have hw := exists_slideWalk_of_chain hm₀ hm₁ hm (h.cross p).1
  set v := pointVertex p
  set img := walkImage f π (l.map pointVertex) with himg
  obtain ⟨l₀, rfl⟩ := exists_eq_cons h₀
  -- the lift is null on both sides
  have hchain : ((p :: l₀).map fun x => (Sum.inl (x, true) : P.SplitNode)).IsChain
      (P.InsideStep s In) := by
    refine (List.isChain_map _).2 ?_
    refine List.IsChain.imp_of_mem_imp (fun x y hx _ e => ?_) hl
    exact Or.inr (Or.inl ⟨x, y, true, e, (hIn.surface_chain true rfl hl x hx).2.1 hp, rfl, rfl⟩)
  obtain ⟨n, hn⟩ := hIn.null (.inl (p, true)) (l₀.map fun x => Sum.inl (x, true))
    (by simpa using hchain)
    (by
      have := congrArg (Option.map fun x => (Sum.inl (x, true) : P.SplitNode)) h₁
      rwa [← List.getLast?_map, List.map_cons] at this)
  have hnull : MovesWithin F (n * A) img [f v] := by
    have := hπ.movesWithin hn
    simpa [himg, walkImage, nodeVertex, Function.comp_def] using this
  have hτ := h.track p
  have hleft : ∃ i, MovesWithin F i (m.map Prod.fst) [(r p).1] := by
    refine ⟨_, hmove.trans ((((hnull.append_right (τ p).reverse).append_left (τ p)).trans
      (?_ : MovesWithin F 1 _ (τ p ++ (τ p).reverse))).trans hτ.moves_append_reverse)⟩
    exact (MovesWithin.repeat_join hτ.last _).symm
  have hright : ∃ i, MovesWithin F i (m.map Prod.snd) [(r p).2] := by
    obtain ⟨i, hi⟩ := hleft
    refine ⟨_, ((hw.swap hX).moves_left hX hedge).trans ((?_ : MovesWithin F i _
      [(r p).2, (r p).1, (r p).2]).trans
      ((MovesWithin.of_move (.face [] [] _ _ _ (hX.rot (hedge _ _ (hX.symm (h.cross p).1))))).trans
        (MovesWithin.of_move (.repeated [] [] _))))⟩
    simpa using hi.congr [(r p).2] [(r p).2]
  have hfilled : MovesWithin F (Φ (B * (p :: l₀).length)) (m.map Prod.fst) [(r p).1] :=
    ((hfill hw (.single (r p).1 (r p).2 (h.cross p).1) hright).imp fun _ _ _ e => e.1).mono
      (hmono (by omega))
  -- move the tracks to the other side
  have h₂ := hmove.symm.trans hfilled
  have h₃ := (h₂.append_left (τ p).reverse).append_right (τ p)
  have h₄ : MovesWithin F (2 * B + 1) ((τ p).reverse ++ [(r p).1] ++ τ p) [f v] := by
    refine ((?_ : MovesWithin F 1 _ ((τ p).reverse ++ τ p)).trans hτ.moves_reverse_append).mono
      (by omega)
    rw [List.append_assoc, List.singleton_append]
    exact (MovesWithin.repeat_join (by rw [List.getLast?_reverse, hτ.head]) (τ p)).symm
  have h₅ : MovesWithin F (4 * B + 2) img
      ((τ p).reverse ++ (τ p ++ (img ++ (τ p).reverse)) ++ τ p) := by
    have e₁ : MovesWithin F (2 * B + (2 * B))
        ((τ p).reverse ++ τ p ++ (img ++ ((τ p).reverse ++ τ p))) ([f v] ++ (img ++ [f v])) :=
      (hτ.moves_reverse_append.append_right _).trans
        ((hτ.moves_reverse_append.append_left img).append_left [f v])
    have hhead : img.head? = some (f v) := hπ.head?_walkImage _ _
    obtain ⟨t, ht⟩ := exists_eq_cons hhead
    have hlast : img.getLast? = some (f v) := by
      obtain ⟨u, hu⟩ := exists_eq_concat h₁
      rw [himg, hu, List.map_append]
      exact hπ.getLast?_walkImage _ _
    have e₂ : MovesWithin F 1 img (img ++ [f v]) := MovesWithin.repeat_last hlast
    have e₃ : MovesWithin F 1 (img ++ [f v]) ([f v] ++ (img ++ [f v])) := by
      rw [ht]
      exact (MovesWithin.of_move (PathMove.repeated (F := F) [] (t ++ [f v]) (f v))).symm
    simpa [List.append_assoc] using ((e₂.trans e₃).trans e₁.symm).mono (n := 4 * B + 2) (by omega)
  refine ⟨⟨v, rfl, rfl⟩, ⟨v, by rw [List.getLast?_map, h₁]; rfl, rfl⟩,
    ((h₅.trans h₃).trans h₄).mono (by omega)⟩

/-- **Two walks on a dropped component with the same ends are near.** -/
theorem IsSplitMap.near_surface (h : IsSplitMap F X pos f π B s r τ) (hIn : P.IsInside s In)
    (hπ : IsWalkMap C.CellFill F L A f π) (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
    (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {l r l' r' : List V}, SlideWalk F X p q k l r →
      SlideWalk F X p q k' l' r' → (∃ i, MovesWithin F i r r') →
      MovesWithin (offFaces F X) (Φ (k + k')) l l')
    {l l' : List (Point P.count)} {p q : Point P.count} (hp : P.IsDropped In p)
    (h₀ : l.head? = some p) (h₁ : l.getLast? = some q) (hl : l.IsChain P.SurfaceStep)
    (h₀' : l'.head? = some p) (h₁' : l'.getLast? = some q) (hl' : l'.IsChain P.SurfaceStep) :
    IsNear F f π ((5 * B + 5) * (l.length + l'.length) + Φ (B * (l.length + l'.length)) +
      6 * B + 8 + 2 * (l'.length * A)) (l.map pointVertex) (l'.map pointVertex) := by
  obtain ⟨u, hu⟩ := exists_eq_cons (show l'.reverse.head? = some q by
    rw [List.head?_reverse, h₁'])
  have hrev : (q :: u).IsChain P.SurfaceStep :=
    hu ▸ List.isChain_reverse.2 (hl'.imp fun _ _ => SurfaceStep.symm)
  -- the loop
  have hloop := h.near_loop hIn hπ hX hedge hmono hfill hp (l := l ++ u)
    (by rw [List.head?_append, h₀]; rfl)
    (by
      have hlast : (q :: u).getLast? = some p := by rw [← hu, List.getLast?_reverse, h₀']
      cases u with
      | nil => simpa using h₁.trans hlast
      | cons y u =>
        rw [List.getLast?_cons_cons] at hlast
        simp [List.getLast?_append, hlast])
    (hl.append hrev.tail fun x hx y hy => by
      rw [h₁, Option.mem_def, Option.some.injEq] at hx
      cases u with
      | nil => simp at hy
      | cons z u =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hx ▸ hy ▸ (List.isChain_cons_cons.1 hrev).1)
  have hv₀ : (l.map pointVertex).head? = some (pointVertex p) := by rw [List.head?_map, h₀]; rfl
  have hv₁ : (l.map pointVertex).getLast? = some (pointVertex q) := by
    rw [List.getLast?_map, h₁]; rfl
  have hw₀ : (l'.map pointVertex).head? = some (pointVertex p) := by
    rw [List.head?_map, h₀']; rfl
  have hw₁ : (l'.map pointVertex).getLast? = some (pointVertex q) := by
    rw [List.getLast?_map, h₁']; rfl
  -- back along the second walk and forward again
  have hedges : (l'.reverse.map pointVertex).IsChain fun x y => C.CellFill x x y :=
    (List.isChain_map _).2 ((List.isChain_reverse.2 (hl'.imp fun _ _ => SurfaceStep.symm)).imp
      fun x y e => ⟨x.1, vertexOf_mem_cellVertices (Setoid.refl' _ _),
        vertexOf_mem_cellVertices (Setoid.refl' _ _), e.cellFill⟩)
  have hb := IsNear.backtrack (F := F) hπ isFaceRel_cellFill hedges (a := pointVertex q)
    (by rw [List.head?_map, List.head?_reverse, h₁']; rfl)
  rw [← List.map_reverse, List.reverse_reverse] at hb
  have e₁ := ((IsNear.refl (F := F) (f := f) (π := π) hv₀ hv₁).append hπ hb).symm
  have e₀ : IsNear F f π 0 (l.map pointVertex ++ [pointVertex q]) (l.map pointVertex) := by
    simpa using IsNear.join (F := F) hπ hv₁ (l' := [pointVertex q]) rfl hv₀
  have e₂ : IsNear F f π 0
      (l.map pointVertex ++ (l'.reverse.map pointVertex ++ l'.map pointVertex))
      ((l ++ u).map pointVertex ++ l'.map pointVertex) := by
    have := (IsNear.join (F := F) hπ hv₁ (l' := (q :: u).map pointVertex) rfl hv₀).append hπ
      (IsNear.refl (F := F) (f := f) (π := π) hw₀ hw₁)
    simpa [hu, List.append_assoc] using this
  have e₃ := hloop.append hπ (IsNear.refl (F := F) (f := f) (π := π) hw₀ hw₁)
  have e₄ : IsNear F f π 0 ([pointVertex p] ++ l'.map pointVertex) (l'.map pointVertex) := by
    obtain ⟨t, ht⟩ := exists_eq_cons hw₀
    rw [ht]
    exact IsNear.join (F := F) hπ (l := [pointVertex p]) rfl rfl rfl
  refine ((((e₀.symm.trans e₁).trans e₂).trans e₃).trans e₄).mono ?_
  have hlu : (l ++ u).length ≤ l.length + l'.length := by
    have := congrArg List.length hu
    simp at this ⊢
    omega
  have h1 := Nat.mul_le_mul_left (5 * B + 5) hlu
  have h2 := hmono (Nat.mul_le_mul_left B hlu)
  simp only [List.length_map, List.length_reverse, Nat.zero_add, Nat.add_zero]
  rw [Nat.mul_assoc]
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

/-
The map by walks that retracts the insides.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.InnerTracks

/-!
# The retracted map

A map by walks is redefined on the insides: a vertex goes to the value of its base and an edge to
the image of its retracted path, with the tracks of the bases at the two ends.  The new map is
homotopic to the old one and agrees with it on the boundary.

## Main definitions

* `PatternedComplex.Pattern.retractValue`, `PatternedComplex.Pattern.retractWalk`,
  `PatternedComplex.Pattern.retractTrack`.

## Main results

* `PatternedComplex.Pattern.IsSplitMap.isWalkMap_retract`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} (P : C.Pattern) {V : Type*} (f : C.Vertex → V)
  (π : C.Vertex → C.Vertex → List V) (s : Point P.count → Bool) (r : Point P.count → V × V)
  (τ : Point P.count → List V) (In : P.SplitNode → Prop)

/-- The new value of a vertex. -/
noncomputable def retractValue (a : C.Vertex) : V :=
  sideValue f r (base P s In (.inr a))

/-- The track of the base of a vertex. -/
noncomputable def baseTrack (a : C.Vertex) : List V :=
  sideTrack f r τ (base P s In (.inr a))

open Classical in
/-- The track of the base of an inner vertex, nothing outside. -/
noncomputable def headTrack (a : C.Vertex) : List V :=
  if In (.inr a) then baseTrack P f s r τ In a else []

open Classical in
/-- The new walk of an edge. -/
noncomputable def retractWalk (a b : C.Vertex) : List V :=
  if a = b then [retractValue P f s r In a]
  else headTrack P f s r τ In a ++
    (walkImage f π (edgePath P s In a b) ++ (headTrack P f s r τ In b).reverse)

open Classical in
/-- The track from the new value of a vertex to the old one. -/
noncomputable def retractTrack (a : C.Vertex) : List V :=
  if In (.inr a) then baseTrack P f s r τ In a ++
    walkImage f π ((innerPath P s In (.inr a)).map P.nodeVertex)
  else [f a]

variable {P f π s r τ In}

/-- Outside nothing changes. -/
theorem retract_of_not {a : C.Vertex} (h : ¬ In (.inr a)) :
    retractValue P f s r In a = f a ∧ baseTrack P f s r τ In a = [f a] ∧
      retract P s In (.inr a) = a := by
  rw [retractValue, baseTrack, retract, base_of_not h]
  exact ⟨rfl, rfl, rfl⟩

/-- The retracted walk backwards. -/
theorem retractWalk_swap {F : V → V → V → Prop} {L A : ℕ}
    (hπ : IsWalkMap C.CellFill F L A f π) (hrev : ∀ a b, π b a = (π a b).reverse)
    (a b : C.Vertex) :
    retractWalk P f π s r τ In b a = (retractWalk P f π s r τ In a b).reverse := by
  classical
  by_cases h : a = b
  · subst h
    simp [retractWalk]
  · rw [retractWalk, retractWalk, if_neg h, if_neg (Ne.symm h), edgePath_swap,
      hπ.walkImage_reverse hrev]
    simp [List.append_assoc]

variable {F : V → V → V → Prop} {X : V → V → Prop} {pos : V → V → Prop} {L A B K : ℕ}
  (h : IsSplitMap F X pos f π B s r τ) (hIn : P.IsInside s In)
  (hπ : IsWalkMap C.CellFill F L A f π) (hrev : ∀ a b, π b a = (π a b).reverse)
  (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) (hrefl : ∀ a, F a a a)

include h hX hedge

/-- The track of the base is short. -/
theorem IsSplitMap.isTrack_baseTrack (a : C.Vertex) :
    IsTrack F (B + 1) (baseTrack P f s r τ In a) (retractValue P f s r In a)
      (f (retract P s In (.inr a))) :=
  h.isTrack_node hX hedge _

include hπ

/-- The retracted walk with both tracks written out. -/
theorem IsSplitMap.moves_retractWalk (a b : C.Vertex) :
    MovesWithin F (2 * B + 6) (retractWalk P f π s r τ In a b)
      (baseTrack P f s r τ In a ++ (walkImage f π (edgePath P s In a b) ++
        (baseTrack P f s r τ In b).reverse)) := by
  classical
  by_cases e : a = b
  · subst e
    have ht := h.isTrack_baseTrack (In := In) hX hedge a
    rw [retractWalk, if_pos rfl, edgePath, if_pos rfl]
    exact (ht.moves_append_reverse.symm.trans
      (MovesWithin.repeat_join ht.last _)).mono (by omega)
  obtain ⟨h₀, h₁⟩ := ends_edgePath (P := P) (s := s) (In := In) a b
  obtain ⟨u, hu⟩ := exists_eq_cons h₀
  obtain ⟨v, hv⟩ := exists_eq_concat h₁
  set img := walkImage f π (edgePath P s In a b) with himg
  have i₀ : img.head? = some (f (retract P s In (.inr a))) := by
    rw [himg, hu]
    exact hπ.head?_walkImage _ _
  have i₁ : img.getLast? = some (f (retract P s In (.inr b))) := by
    rw [himg, hv]
    exact hπ.getLast?_walkImage _ _
  have e₁ : MovesWithin F 1 (headTrack P f s r τ In a ++ img)
      (baseTrack P f s r τ In a ++ img) := by
    by_cases ha : In (.inr a)
    · rw [headTrack, if_pos ha]
      exact .refl _ _
    · obtain ⟨-, h₂, h₃⟩ := retract_of_not (f := f) (r := r) (τ := τ) ha
      rw [headTrack, if_neg ha, h₂]
      rw [h₃] at i₀
      obtain ⟨t, ht⟩ := exists_eq_cons i₀
      rw [ht]
      exact (MovesWithin.of_move (PathMove.repeated (F := F) [] t (f a))).symm
  have e₂ : MovesWithin F 1 (img ++ (headTrack P f s r τ In b).reverse)
      (img ++ (baseTrack P f s r τ In b).reverse) := by
    by_cases hb : In (.inr b)
    · rw [headTrack, if_pos hb]
      exact .refl _ _
    · obtain ⟨-, h₂, h₃⟩ := retract_of_not (f := f) (r := r) (τ := τ) hb
      rw [headTrack, if_neg hb, h₂, List.reverse_nil, List.append_nil]
      rw [h₃] at i₁
      exact MovesWithin.repeat_last i₁
  rw [retractWalk, if_neg e]
  refine ((e₂.append_left _).trans ?_).mono (show 1 + 1 ≤ 2 * B + 6 by omega)
  simpa [List.append_assoc] using e₁.append_right (baseTrack P f s r τ In b).reverse

omit hedge in
/-- The retracted walk has the new values as ends. -/
theorem IsSplitMap.ends_retractWalk (hedge : ∀ a b, X a b → F a a b) (a b : C.Vertex) :
    (retractWalk P f π s r τ In a b).head? = some (retractValue P f s r In a) ∧
      (retractWalk P f π s r τ In a b).getLast? = some (retractValue P f s r In b) := by
  classical
  by_cases e : a = b
  · subst e
    simp [retractWalk]
  have h₁ := h.moves_retractWalk (In := In) hπ hX hedge a b
  have hw := h₁.head?_eq
  have hw' := (h₁.reverse hX.face_rev).head?_eq
  rw [List.head?_append, (h.isTrack_baseTrack hX hedge a).head] at hw
  rw [List.head?_reverse, List.head?_reverse, List.getLast?_append, List.getLast?_append,
    List.getLast?_reverse, (h.isTrack_baseTrack hX hedge b).head] at hw'
  exact ⟨hw, hw'⟩

include hrefl hIn

/-- **The retracted map is a map by walks**, with the filling of the edge paths. -/
theorem IsSplitMap.isWalkMap_retract (hC : C.IsTriangular)
    (hface : ∀ a b c, C.CellFill a b c →
      IsNear F f π K (edgePath P s In a b ++ edgePath P s In b c) (edgePath P s In a c)) :
    IsWalkMap C.CellFill F
      (2 * B + 3 + L * ((Fintype.card (Point P.count) + 2) ^ 2 + 2)) (K + 8 * B + 24)
      (retractValue P f s r In) (retractWalk P f π s r τ In) where
  self a := by simp [retractWalk]
  ends := h.ends_retractWalk hπ hX hedge
  walk a b hab := by
    classical
    by_cases e : a = b
    · subst e
      simp [retractWalk]
    obtain ⟨h₀, h₁⟩ := ends_edgePath (P := P) (s := s) (In := In) a b
    obtain ⟨hchain, hlen⟩ := hIn.edgePath_isTrack hC hab
    have himg := hπ.isTrack_walkImage hX.isFaceRel h₀ h₁ hchain hlen
    have hstep : ∀ {w : List V} {u v : V} {n : ℕ}, IsTrack F n w u v →
        w.IsChain fun x y => F x x y := fun ht => ht.chain.imp fun x y e => hX.rot e.1
    have hhead : ∀ c, ((headTrack P f s r τ In c).IsChain fun x y => F x x y) ∧
        (headTrack P f s r τ In c).length ≤ B + 1 ∧
        ((headTrack P f s r τ In c).reverse.IsChain fun x y => F x x y) ∧
        ∀ x ∈ (headTrack P f s r τ In c).getLast?, x = f (retract P s In (.inr c)) := fun c => by
      by_cases hc : In (.inr c)
      · have ht := h.isTrack_baseTrack (In := In) hX hedge c
        rw [headTrack, if_pos hc]
        refine ⟨hstep ht, ht.length_le, hstep ht.reverse, fun x hx => ?_⟩
        rw [ht.last, Option.mem_def, Option.some.injEq] at hx
        exact hx.symm
      · simp [headTrack, if_neg hc]
    obtain ⟨a₁, a₂, -, a₄⟩ := hhead a
    obtain ⟨-, b₂, b₃, b₄⟩ := hhead b
    rw [retractWalk, if_neg e]
    refine ⟨a₁.append ((hstep himg).append b₃ fun x hx y hy => ?_) fun x hx y hy => ?_, ?_⟩
    · rw [himg.last, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_reverse] at hy
      rw [b₄ y hy, ← hx]
      exact hrefl _
    · rw [List.head?_append, himg.head] at hy
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
      rw [a₄ x hx, ← hy]
      exact hrefl _
    · have := himg.length_le
      simp only [List.length_append, List.length_reverse]
      omega
  face a b c habc := by
    classical
    obtain ⟨ab₀, ab₁⟩ := ends_edgePath (P := P) (s := s) (In := In) a b
    obtain ⟨bc₀, -⟩ := ends_edgePath (P := P) (s := s) (In := In) b c
    obtain ⟨q, hq⟩ := exists_eq_cons (h.ends_retractWalk (In := In) hπ hX hedge b c).1
    have hTb := h.isTrack_baseTrack (In := In) hX hedge b
    have j₁ := (h.moves_retractWalk (In := In) hπ hX hedge a b)
    have j₂ := (h.moves_retractWalk (In := In) hπ hX hedge b c)
    have j₃ := (h.moves_retractWalk (In := In) hπ hX hedge a c)
    have e₀ : MovesWithin F 1
        (retractWalk P f π s r τ In a b ++ (retractWalk P f π s r τ In b c).tail)
        (retractWalk P f π s r τ In a b ++ retractWalk P f π s r τ In b c) := by
      rw [hq, List.tail_cons]
      exact MovesWithin.repeat_join (h.ends_retractWalk (In := In) hπ hX hedge a b).2 q
    set Ta := baseTrack P f s r τ In a
    set Tc := baseTrack P f s r τ In c
    set Tb := baseTrack P f s r τ In b
    set I₁ := walkImage f π (edgePath P s In a b)
    set I₂ := walkImage f π (edgePath P s In b c)
    set z := retract P s In (.inr b)
    have e₁ := (j₁.append_right (retractWalk P f π s r τ In b c)).trans (j₂.append_left _)
    have e₂ : MovesWithin F (2 * (B + 1))
        (Ta ++ (I₁ ++ Tb.reverse) ++ (Tb ++ (I₂ ++ Tc.reverse)))
        (Ta ++ (I₁ ++ [f z] ++ I₂) ++ Tc.reverse) := by
      simpa [List.append_assoc] using hTb.moves_reverse_append.congr (Ta ++ I₁) (I₂ ++ Tc.reverse)
    have e₃ : MovesWithin F 2 (Ta ++ (I₁ ++ [f z] ++ I₂) ++ Tc.reverse)
        (Ta ++ walkImage f π (edgePath P s In a b ++ edgePath P s In b c) ++ Tc.reverse) := by
      have := (IsSplitMap.moves_join hπ ab₁ bc₀).symm
      rw [hπ.self] at this
      simpa [List.append_assoc, z, I₁, I₂] using this.congr Ta Tc.reverse
    have e₄ := (hface a b c habc).moves.congr Ta Tc.reverse
    have e₅ : MovesWithin F (2 * B + 6) (Ta ++ walkImage f π (edgePath P s In a c) ++ Tc.reverse)
        (retractWalk P f π s r τ In a c) := by
      simpa [List.append_assoc] using j₃.symm
    exact (((((e₀.trans e₁).trans e₂).trans e₃).trans e₄).trans e₅).mono (by omega)

omit hrefl in
/-- The tracks to the old values are short. -/
theorem IsSplitMap.isTrack_retractTrack (hrefl : ∀ a, F a a a) (a : C.Vertex) :
    IsTrack F (B + 2 + L * (2 * Fintype.card (Point P.count) + C.size + 1))
      (retractTrack P f π s r τ In a) (retractValue P f s r In a) (f a) := by
  classical
  by_cases ha : In (.inr a)
  · obtain ⟨p₀, p₁, p₂, p₃⟩ := hIn.innerPath_spec (.inr a)
    rw [retractTrack, if_pos ha]
    refine ((h.isTrack_baseTrack hX hedge a).append (hπ.isTrack_walkImage hX.isFaceRel
      (B := 2 * Fintype.card (Point P.count) + C.size + 1) (a := retract P s In (.inr a)) (b := a)
      ?_ ?_ ?_ (by simpa using p₃)) (hrefl _)).mono (by omega)
    · rw [List.head?_map, p₀]
      rfl
    · rw [List.getLast?_map, p₁]
      rfl
    · exact (List.isChain_map _).2 (p₂.imp fun x y e => e.cellFill)
  · rw [retractTrack, if_neg ha, (retract_of_not (f := f) (r := r) (τ := τ) ha).1]
    exact (IsTrack.refl (f a)).mono (by omega)

include hrev
omit hrefl in
/-- **The retracted map is homotopic to the old one.** -/
theorem IsSplitMap.moves_homotopic (hC : C.IsTriangular) {a b : C.Vertex}
    (hab : C.CellFill a a b) :
    ∃ n, MovesWithin F n (retractWalk P f π s r τ In a b)
      (retractTrack P f π s r τ In a ++ (π a b ++ (retractTrack P f π s r τ In b).reverse)) := by
  classical
  obtain ⟨n, hn⟩ := hIn.moves_edgePath hC hab
  set th := fun c => (innerPath P s In (.inr c)).map P.nodeVertex with hth
  have hlast : ∀ c, (th c).getLast? = some c := fun c => by
    obtain ⟨-, p₁, -, -⟩ := hIn.innerPath_spec (.inr c)
    simp [hth, p₁, nodeVertex]
  have hθ : ∀ c, ∃ m, MovesWithin F m
      (baseTrack P f s r τ In c ++ walkImage f π (th c)) (retractTrack P f π s r τ In c) := by
    intro c
    by_cases hc : In (.inr c)
    · rw [retractTrack, if_pos hc]
      exact ⟨0, .refl _ _⟩
    · rw [retractTrack, if_neg hc, (retract_of_not (f := f) (r := r) (τ := τ) hc).2.1]
      have : th c = [c] := by simp [hth, innerPath_of_not hc, nodeVertex]
      rw [this, walkImage]
      exact ⟨_, MovesWithin.of_move (PathMove.repeated (F := F) [] [] (f c))⟩
  obtain ⟨ma, hma⟩ := hθ a
  obtain ⟨mb, hmb⟩ := hθ b
  have e₁ := h.moves_retractWalk (In := In) hπ hX hedge a b
  have e₂ := ((hπ.movesWithin hn).trans (IsSplitMap.moves_join hπ (hlast a)
    (v := (th b).reverse) (by rw [List.head?_reverse, hlast]))).congr
      (baseTrack P f s r τ In a) (baseTrack P f s r τ In b).reverse
  rw [hπ.walkImage_reverse hrev] at e₂
  have e₃ := (hma.append_right (π a b ++ (retractTrack P f π s r τ In b).reverse))
  have e₄ := ((hmb.reverse hX.face_rev).append_left
    (baseTrack P f s r τ In a ++ walkImage f π (th a) ++ π a b))
  simp only [List.append_assoc, List.reverse_append] at e₁ e₂ e₃ e₄
  exact ⟨_, ((e₁.trans e₂).trans e₄).trans e₃⟩

omit hrev hX hedge hrefl h hIn in
/-- The image of standing still and one step. -/
theorem walkImage_still (a b : C.Vertex) :
    ∀ l : List C.Vertex, (∀ x ∈ l, x = a) → walkImage f π (a :: l ++ [b]) = π a b
  | [], _ => by simp [walkImage]
  | x :: l, hl => by
    obtain rfl : x = a := hl x (by simp)
    have ih := walkImage_still x b l fun y hy => hl y (by simp [hy])
    obtain ⟨t, ht⟩ := exists_eq_cons (hπ.ends x b).1
    simp only [List.cons_append] at ih ⊢
    rw [walkImage, hπ.self, ih, ht]
    rfl

omit hX hedge hrefl h in
/-- **On the boundary nothing changes.** -/
theorem IsInside.retract_boundary (hC : C.IsTriangular) {d : Fin C.size}
    (hd : C.kind d ≠ .glued) :
    retractTrack P f π s r τ In (C.vertexOf d) = [f (C.vertexOf d)] ∧
      retractWalk P f π s r τ In (C.vertexOf d) (C.vertexOf (C.flip d)) =
        π (C.vertexOf d) (C.vertexOf (C.flip d)) := by
  classical
  -- the vertices of the boundary are outside, and so are all points on its edges
  have hclean : ∀ {x}, Relation.EqvGen (fun x y => C.kind x = .glued ∧ y = C.flip (C.glue x)) d x →
      ∀ i : Fin (P.count x), ¬ P.IsDropped In ⟨x, i⟩ := by
    have key : ∀ {x y : Fin C.size},
        Relation.EqvGen (fun x y => C.kind x = .glued ∧ y = C.flip (C.glue x)) x y →
          ((∀ i, ¬ P.IsDropped In ⟨x, i⟩) ↔ ∀ i, ¬ P.IsDropped In ⟨y, i⟩) := by
      intro x y hxy
      induction hxy with
      | rel x y e =>
        obtain ⟨hx, rfl⟩ := e
        have hmap : ∀ p : Point P.count, (P.IsDropped In (P.flipPoint (P.gluePoint p)) ↔
            P.IsDropped In p) := fun p =>
          (hIn.surface (Or.inr (Or.inl rfl)) true).2.symm.trans
            (hIn.surface (Or.inr (Or.inr rfl)) true).2.symm
        constructor
        · intro hall i hi
          set q : Point P.count := ⟨C.flip (C.glue x), i⟩
          have hq : P.flipPoint (P.gluePoint (P.gluePoint (P.flipPoint q))) = q := by
            rw [P.gluePoint_gluePoint, P.flipPoint_flipPoint]
          rw [← hq, hmap] at hi
          have e : (P.gluePoint (P.flipPoint q)).1 = x := by
            rw [P.fst_gluePoint, P.fst_flipPoint, C.flip_flip, C.glue_glue]
          exact hall ⟨(P.gluePoint (P.flipPoint q)).2.1, e ▸ (P.gluePoint (P.flipPoint q)).2.2⟩
            (by rwa [← Point.ext_val (q := ⟨x, _⟩) e rfl])
        · intro hall i hi
          set q : Point P.count := ⟨x, i⟩
          rw [← hmap] at hi
          have e : (P.flipPoint (P.gluePoint q)).1 = C.flip (C.glue x) := by
            rw [P.fst_flipPoint, P.fst_gluePoint]
          exact hall ⟨(P.flipPoint (P.gluePoint q)).2.1,
            e ▸ (P.flipPoint (P.gluePoint q)).2.2⟩
            (by rwa [← Point.ext_val (q := ⟨C.flip (C.glue x), _⟩) e rfl])
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    exact fun {_} e => (key e).1 fun i => hIn.point_lake ⟨d, i⟩ hd
  set a := C.vertexOf d with ha
  set b := C.vertexOf (C.flip d) with hb
  have houta : ¬ In (.inr a) := hIn.vertex_lake d hd
  have houtb : ¬ In (.inr b) := by
    have hk : C.kind (C.next d) ≠ .glued := by rwa [next_apply, C.kind_next]
    have := hIn.vertex_lake (C.next d) hk
    rwa [vertexOf_next] at this
  refine ⟨by rw [retractTrack, if_neg houta], ?_⟩
  rw [retractWalk, if_neg (hC.loopless d), headTrack, if_neg houta, headTrack, if_neg houtb,
    List.reverse_nil, List.append_nil, List.nil_append]
  have hab : C.CellFill a a b := by
    have := vertexOf_mem_cellVertices (C := C) (Setoid.refl' C.cellSetoid d)
    exact ⟨d, this, this, vertexOf_flip_mem_cellVertices (Setoid.refl' _ _)⟩
  -- a clean dart stands still to its last step
  have hrim : ∀ x, ¬ In (.inr (C.vertexOf x)) → ¬ In (.inr (C.vertexOf (C.flip x))) →
      (∀ i : Fin (P.count x), ¬ P.IsDropped In ⟨x, i⟩) →
      walkImage f π (rimPath P s In x) = π (C.vertexOf x) (C.vertexOf (C.flip x)) := by
    intro x hx hx' hall
    rw [rimPath, along, base_of_not hx, base_of_not hx', List.map_append, List.map_cons]
    refine walkImage_still hπ _ _ _ fun y hy => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    obtain ⟨m, hm, hum⟩ := List.mem_flatten.1 hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hm)
    have hc : ∀ c, ¬ In (.inl ((⟨x, i⟩ : Point P.count), c)) := fun c e => hall i ⟨c, e⟩
    rw [jump_of_iff (iff_of_false (hc _) (hc _)), base_of_not (hc _), base_of_not (hc _)] at hum
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hum
    rcases hum with rfl | rfl <;> rfl
  obtain ⟨d₀, ⟨h₁, h₂, e⟩ | ⟨h₁, h₂, e⟩⟩ :=
    edgePath_eq (P := P) (s := s) (In := In) hC hab (hC.loopless d)
  · rw [e, hrim d₀ (h₁ ▸ houta) (h₂ ▸ houtb) (hclean (hC.linked d d₀ h₁.symm h₂.symm)), h₁, h₂]
  · have hfl := hclean (hC.linked d (C.flip d₀) h₂.symm (by rw [C.flip_flip]; exact h₁.symm))
    have hall : ∀ i : Fin (P.count d₀), ¬ P.IsDropped In ⟨d₀, i⟩ := fun i hi => by
      rw [(hIn.surface (p := ⟨d₀, i⟩) (Or.inr (Or.inl rfl)) true).2] at hi
      have e := P.fst_flipPoint (⟨d₀, i⟩ : Point P.count)
      exact hfl ⟨(P.flipPoint ⟨d₀, i⟩).2.1, e ▸ (P.flipPoint ⟨d₀, i⟩).2.2⟩
        (by rwa [← Point.ext_val (q := ⟨C.flip d₀, _⟩) e rfl])
    rw [e, hπ.walkImage_reverse hrev, hrim d₀ (h₁ ▸ houtb) (h₂ ▸ houta) hall, h₁, h₂, ← hrev]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern

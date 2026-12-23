/-
The orientation of the link diagram of a directed closed planar word.
-/
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.RefinedNotions.Satellite.WordCode

/-!
# The orientation of a planar word

The strands of a closed diagram of labelled strands are directed.  They orient the link diagram
that its planar word draws, and the signs of the crossings are the same.

## Main definitions

* `RefinedNotions.IsDirection`: the directions of the arcs of a diagram with holes.

## Main results

* `RefinedNotions.exists_orientation_wordCode`: **the orientation of the link diagram**.
-/

open CategoryTheory BarNatan FoamCat Diagram Diagram.Layered

namespace RefinedNotions

/-! ### Directions of arcs -/

/-- Whether an arc starts at the point `q` of a square with `a` points below and `b` above, when
`s` and `t` tell which strands run up there. -/
def rim (a b : ℕ) (s t : ℕ → Bool) (q : ℕ) : Bool :=
  if q < a then s q else !t (a + b - 1 - q)

theorem rim_of_lt {a b : ℕ} {s t : ℕ → Bool} {q : ℕ} (h : q < a) : rim a b s t q = s q :=
  if_pos h

theorem rim_of_le {a b : ℕ} {s t : ℕ → Bool} {q j : ℕ} (h : a ≤ q) (hj : a + b - 1 - q = j) :
    rim a b s t q = !t j :=
  (if_neg (not_lt.2 h)).trans (by rw [hj])

/-- The arcs of a diagram between crossings in a square are directed: `f` tells whether an arc
starts at a marked point, `s` and `t` which strands run up below and above, and the strands run
straight through the crossings. -/
structure IsDirection {n a b : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) (a + b)) (s t : ℕ → Bool)
    (f : ArcEnd (Fin n) (fun _ => 4) (a + b) → Bool) : Prop where
  /-- An arc starts at one of its two ends. -/
  flip : ∀ x, f (A.pair x) = !f x
  /-- The directions at the edges of the square. -/
  edge : ∀ q, f (Sum.inl q) = rim a b s t q
  /-- The strand through the darts `0` and `2`. -/
  even : ∀ c, f (Sum.inr ⟨c, (2 : Fin 4)⟩) = !f (Sum.inr ⟨c, (0 : Fin 4)⟩)
  /-- The strand through the darts `1` and `3`. -/
  odd : ∀ c, f (Sum.inr ⟨c, (3 : Fin 4)⟩) = !f (Sum.inr ⟨c, (1 : Fin 4)⟩)

/-- The sign of a crossing whose arcs are directed by `f`. -/
def arcSign {n k : ℕ} (f : ArcEnd (Fin n) (fun _ => 4) k → Bool) (o : Fin n → Bool)
    (c : Fin n) : ℤ :=
  if (f (Sum.inr ⟨c, (0 : Fin 4)⟩) == f (Sum.inr ⟨c, (1 : Fin 4)⟩)) != o c then 1 else -1

theorem arcSign_congr {n n' k k' : ℕ} {f : ArcEnd (Fin n) (fun _ => 4) k → Bool}
    {f' : ArcEnd (Fin n') (fun _ => 4) k' → Bool} {o : Fin n → Bool} {o' : Fin n' → Bool}
    {c : Fin n} {c' : Fin n'} (h : ∀ d : Fin 4, f (Sum.inr ⟨c, d⟩) = f' (Sum.inr ⟨c', d⟩))
    (ho : o c = o' c') : arcSign f o c = arcSign f' o' c' := by
  rw [arcSign, h, h, ho]
  rfl

/-- The arcs of a flat diagram are directed when its strands are. -/
theorem isDirection_flatArcs {a b : ℕ} (D : TemperleyLiebB.Diagram a b) (s t : ℕ → Bool)
    (hD : ∀ x, Sum.elim (fun i : Fin a => s i) (fun j : Fin b => !t j) (D.1 x) =
      !Sum.elim (fun i : Fin a => s i) (fun j : Fin b => !t j) x) :
    IsDirection (flatArcs D) s t (Sum.elim (fun q => rim a b s t q) fun y => y.1.elim0) := by
  have key : ∀ x, rim a b s t (boundaryEquiv a b x) =
      Sum.elim (fun i : Fin a => s i) (fun j : Fin b => !t j) x := by
    rintro (i | j)
    · exact if_pos i.isLt
    · have h : ((boundaryEquiv a b (Sum.inr j) : Fin (a + b)) : ℕ) = a + (b - 1 - j) := by
        simp [boundaryEquiv, Fin.val_rev]
        omega
      rw [h]
      refine (if_neg (by omega)).trans (congrArg (fun m => !t m) ?_)
      have := j.isLt
      omega
  refine ⟨?_, fun _ => rfl, fun c => c.elim0, fun c => c.elim0⟩
  rintro (q | ⟨i, p⟩)
  · obtain ⟨x, rfl⟩ := (boundaryEquiv a b).surjective q
    have h : (flatArcs D).pair (Sum.inl (boundaryEquiv a b x)) =
        Sum.inl (boundaryEquiv a b (D.1 x)) := by
      show Sum.inl (boundaryEquiv a b (D.1 ((boundaryEquiv a b).symm (boundaryEquiv a b x)))) = _
      rw [Equiv.symm_apply_apply]
    rw [h]
    show rim a b s t _ = !rim a b s t _
    rw [key, key, hD]
  · exact i.elim0

/-! ### Directed strands -/

variable {r : ℕ}

/-- Whether the strand number `j` of a word runs up. -/
def up (u : List (TangleStrand r)) (j : ℕ) : Bool := (u[j]?).elim false Prod.snd

theorem up_left {u : List (TangleStrand r)} (v : List (TangleStrand r)) {j : ℕ}
    (h : j < u.length) : up (u ++ v) j = up u j := by
  rw [up, List.getElem?_append_left h, up]

theorem up_right (u v : List (TangleStrand r)) (j : ℕ) : up (u ++ v) (u.length + j) = up v j := by
  rw [up, List.getElem?_append_right (by omega), up, Nat.add_sub_cancel_left]

theorem up_pair_left (u v : List (TangleStrand r)) (x y : TangleStrand r) :
    up (u ++ [x, y] ++ v) u.length = x.2 := by
  rw [List.append_assoc]
  exact up_right u _ 0

theorem up_pair_right (u v : List (TangleStrand r)) (x y : TangleStrand r) :
    up (u ++ [x, y] ++ v) (u.length + 1) = y.2 := by
  rw [List.append_assoc]
  exact up_right u _ 1

theorem up_pair_of_lt (u v : List (TangleStrand r)) (x y : TangleStrand r) {j : ℕ}
    (h : j < u.length) : up (u ++ [x, y] ++ v) j = up u j := by
  rw [List.append_assoc, up_left _ h]

theorem up_pair_add (u v : List (TangleStrand r)) (x y : TangleStrand r) (j : ℕ) :
    up (u ++ [x, y] ++ v) (u.length + 2 + j) = up v j := by
  rw [List.append_assoc, Nat.add_assoc, up_right, Nat.add_comm 2]
  rfl

/-- The strands beside a pair are the same without it. -/
theorem up_skipTwo {n : ℕ} (u v : List (TangleStrand r)) (x y : TangleStrand r) (j : Fin n) :
    up (u ++ [x, y] ++ v) (TemperleyLiebB.skipTwo u.length j : ℕ) = up (u ++ v) j := by
  rw [TemperleyLiebB.skipTwo_val]
  split_ifs with h
  · rw [up_pair_of_lt _ _ _ _ h, up_left _ h]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [hm, up_right, show u.length + m + 2 = u.length + 2 + m by omega, up_pair_add]

/-- A cap on the strands `x` and `y` of opposite directions. -/
theorem directed_capAt {n : ℕ} (u v : List (TangleStrand r)) {x y : TangleStrand r}
    (hxy : x.2 = !y.2) (h : u.length ≤ n) (z : Fin (n + 2) ⊕ Fin n) :
    Sum.elim (fun i : Fin (n + 2) => up (u ++ [x, y] ++ v) i) (fun j : Fin n => !up (u ++ v) j)
        ((TemperleyLiebB.Diagram.capAt u.length h).1 z) =
      !Sum.elim (fun i : Fin (n + 2) => up (u ++ [x, y] ++ v) i)
        (fun j : Fin n => !up (u ++ v) j) z := by
  show Sum.elim _ _ (TemperleyLiebB.capAtPartner u.length h z) = _
  rcases z with k | j
  · rcases TemperleyLiebB.eq_or_eq_or_exists_skipTwo h k with rfl | rfl | ⟨j, rfl⟩
    · rw [TemperleyLiebB.capAtPartner_inl_left]
      show up _ (u.length + 1) = !up _ u.length
      rw [up_pair_left, up_pair_right, hxy, Bool.not_not]
    · rw [TemperleyLiebB.capAtPartner_inl_right]
      show up _ u.length = !up _ (u.length + 1)
      rw [up_pair_left, up_pair_right, hxy]
    · rw [TemperleyLiebB.capAtPartner_inl_skipTwo]
      exact congrArg (fun m => !m) (up_skipTwo u v x y j).symm
  · rw [TemperleyLiebB.capAtPartner_inr]
    exact (up_skipTwo u v x y j).trans (Bool.not_not _).symm

/-- The reflection of directed arcs. -/
theorem directed_flip {a b : ℕ} (D : TemperleyLiebB.Diagram a b) (s t : ℕ → Bool)
    (hD : ∀ x, Sum.elim (fun i : Fin a => s i) (fun j : Fin b => !t j) (D.1 x) =
      !Sum.elim (fun i : Fin a => s i) (fun j : Fin b => !t j) x) (x : Fin b ⊕ Fin a) :
    Sum.elim (fun i : Fin b => t i) (fun j : Fin a => !s j) (D.flip.1 x) =
      !Sum.elim (fun i : Fin b => t i) (fun j : Fin a => !s j) x := by
  have h : ∀ z, Sum.elim (fun i : Fin b => t i) (fun j : Fin a => !s j) (Sum.swap z) =
      !Sum.elim (fun i : Fin a => s i) (fun j : Fin b => !t j) z := by
    rintro (i | j)
    · rfl
    · exact (Bool.not_not _).symm
  obtain ⟨z, rfl⟩ : ∃ z, x = Sum.swap z := ⟨Sum.swap x, (Sum.swap_swap x).symm⟩
  show Sum.elim _ _ (Sum.swap (D.1 (Sum.swap (Sum.swap z)))) = _
  rw [Sum.swap_swap, h, h, hD]

/-- The directions of the arcs around a crossing. -/
theorem isDirection_crossingArcs {n : ℕ} (u v : List (TangleStrand r)) (x y : TangleStrand r)
    (h : u.length + 1 < n) (hn : (u ++ [x, y] ++ v).length = n) :
    IsDirection (crossingArcs (n := n) u.length h) (up (u ++ [x, y] ++ v)) (up (u ++ [y, x] ++ v))
      (Sum.elim (fun q => rim n n (up (u ++ [x, y] ++ v)) (up (u ++ [y, x] ++ v)) q)
        fun z => ![!x.2, !y.2, x.2, y.2] z.2) := by
  have hs : ∀ q, q ≠ u.length → q ≠ u.length + 1 →
      up (u ++ [x, y] ++ v) q = up (u ++ [y, x] ++ v) q := by
    intro q h0 h1
    rcases lt_or_ge q u.length with hq | hq
    · rw [up_pair_of_lt _ _ _ _ hq, up_pair_of_lt _ _ _ _ hq]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show u.length + 2 ≤ q by omega)
      rw [up_pair_add, up_pair_add]
  have r0 : rim n n (up (u ++ [x, y] ++ v)) (up (u ++ [y, x] ++ v)) u.length = x.2 := by
    rw [rim, if_pos (by omega), up_pair_left]
  have r1 : rim n n (up (u ++ [x, y] ++ v)) (up (u ++ [y, x] ++ v)) (u.length + 1) = y.2 := by
    rw [rim, if_pos (by omega), up_pair_right]
  have r2 : rim n n (up (u ++ [x, y] ++ v)) (up (u ++ [y, x] ++ v)) (n + n - 2 - u.length) =
      !x.2 := by
    rw [rim, if_neg (by omega), show n + n - 1 - (n + n - 2 - u.length) = u.length + 1 by omega,
      up_pair_right]
  have r3 : rim n n (up (u ++ [x, y] ++ v)) (up (u ++ [y, x] ++ v)) (n + n - 1 - u.length) =
      !y.2 := by
    rw [rim, if_neg (by omega), show n + n - 1 - (n + n - 1 - u.length) = u.length by omega,
      up_pair_left]
  refine ⟨?_, fun _ => rfl, fun _ => (Bool.not_not _).symm, fun _ => (Bool.not_not _).symm⟩
  rintro (q | ⟨c, d⟩)
  · show Sum.elim _ _ (crossingPair u.length h (Sum.inl q)) = !rim n n _ _ q
    simp only [crossingPair]
    split_ifs with h0 h1 h2 h3
    · rw [h0, r0]
      rfl
    · rw [h1, r1]
      rfl
    · rw [h2, r2, Bool.not_not]
      rfl
    · rw [h3, r3, Bool.not_not]
      rfl
    · show rim n n _ _ q.rev = _
      rw [Fin.val_rev]
      have hq := q.isLt
      rcases lt_or_ge (q : ℕ) n with h4 | h4
      · rw [rim, if_neg (by omega), rim, if_pos h4, hs q h0 h1]
        exact congrArg (fun m => !up _ m) (by omega)
      · rw [rim, if_pos (by omega), rim, if_neg (by omega), Bool.not_not,
          hs _ (by omega) (by omega)]
        exact congrArg (up _) (by omega)
  · fin_cases d
    · exact r0.trans (Bool.not_not _).symm
    · exact r1.trans (Bool.not_not _).symm
    · exact r2
    · exact r3

/-- The directions of the arcs of a layer, with the sign of its crossing. -/
theorem exists_isDirection_pieceArcs (l : TangleLayer r) {n : ℕ}
    (hn : (l.dom TangleStrand.reverse PEmpty.elim).length = n)
    (h : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤ n) :
    ∃ f, IsDirection (pieceArcs (PlanarPiece.ofLayer l) h)
        (up (l.dom TangleStrand.reverse PEmpty.elim))
        (up (l.cod TangleStrand.reverse PEmpty.elim)) f ∧
      ∀ ε : ℤ, (∑ c, if arcSign f (fun _ => pieceOver (PlanarPiece.ofLayer l)) c = ε
        then 1 else 0) = crossingCount ε [l] := by
  obtain ⟨u, p, v⟩ := l
  rcases p with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      refine ⟨n - 2, ?_⟩
      have h' : u.length + 2 ≤ n := h
      omega
    have hu : u.length ≤ m := by
      have h' : u.length + 2 ≤ m + 2 := h
      omega
    refine ⟨_, isDirection_flatArcs (TemperleyLiebB.Diagram.capAt u.length hu) _ _ fun z => ?_,
      fun ε => rfl⟩
    have := directed_capAt u v (x := x.reverse) (y := x) rfl hu z
    simpa [Layer.dom, Layer.cod, Piece.dom, Piece.cod] using this
  · refine ⟨_, isDirection_flatArcs (TemperleyLiebB.Diagram.cupAt u.length h) _ _ fun z => ?_,
      fun ε => rfl⟩
    have := directed_flip _ _ _ (directed_capAt u v (x := x) (y := x.reverse)
      (Bool.not_not _).symm h) z
    simpa [Layer.dom, Layer.cod, Piece.dom, Piece.cod, TemperleyLiebB.Diagram.cupAt] using this
  · refine ⟨_, isDirection_crossingArcs u v x y h hn, fun ε => ?_⟩
    have hs : (if ((!x.2) == !y.2) != !o then (1 : ℤ) else -1) = crossingSign x y o := by
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      cases a <;> cases b <;> cases o <;> rfl
    refine (Fin.sum_univ_one _).trans ?_
    show (if (if ((!x.2) == !y.2) != !o then (1 : ℤ) else -1) = ε then 1 else 0) = _
    rw [hs, crossingCount, List.countP_cons, List.countP_nil, Nat.zero_add]
    simp

/-! ### Stacks of directed arcs -/

/-- The directions at the marked points of a stack, where `s`, `t` and `w` tell which strands run
up below, between and above its two parts. -/
def stackRim (a b c : ℕ) (s t w : ℕ → Bool) (k : ℕ × ℕ) : Bool :=
  if k.1 = 0 then rim a c s w k.2 else if k.1 = 1 then !rim b c t w k.2 else !rim a b s t k.2

theorem stackRim_stackPair {a b c : ℕ} (s t w : ℕ → Bool)
    (x : ArcEnd (Fin 2) (stackSizes a b c) (a + c)) :
    stackRim a b c s t w (stackKey a b c (stackPair a b c x)) =
      !stackRim a b c s t w (stackKey a b c x) := by
  rw [stackKey_stackPair]
  generalize stackKey a b c x = k, stackKey_bounds a b c x = hk
  obtain ⟨i, q⟩ := k
  rcases hk with ⟨hi, hq⟩ | ⟨hi, hq⟩ | ⟨hi, hq⟩ <;> simp only at hi hq <;> subst hi
  · rcases lt_or_ge q a with h | h
    · have e : stackRim a b c s t w (2, q) = !rim a c s w q := by
        rw [rim_of_lt h]
        exact congrArg (fun m => !m) (rim_of_lt h)
      simpa [h, stackRim] using e
    · have e : stackRim a b c s t w (1, b + (q - a)) = !rim a c s w q := by
        rw [rim_of_le h rfl]
        exact congrArg (fun m => !m) (rim_of_le (by omega) (by omega))
      simpa [not_lt.2 h, stackRim] using e
  · rcases lt_or_ge q b with h | h
    · have e : stackRim a b c s t w (2, a + (b - 1 - q)) = rim b c t w q := by
        rw [rim_of_lt h]
        exact (congrArg (fun m => !m) (rim_of_le (j := q) (by omega) (by omega))).trans
          (Bool.not_not _)
      simpa [h, stackRim] using e
    · have e : stackRim a b c s t w (0, a + (q - b)) = rim b c t w q := by
        rw [rim_of_le h rfl]
        exact rim_of_le (by omega) (by omega)
      simpa [not_lt.2 h, stackRim] using e
  · rcases lt_or_ge q a with h | h
    · have e : stackRim a b c s t w (0, q) = rim a b s t q := by
        rw [rim_of_lt h]
        exact rim_of_lt h
      simpa [h, stackRim] using e
    · have e : stackRim a b c s t w (1, a + b - 1 - q) = rim a b s t q := by
        rw [rim_of_le h rfl]
        exact congrArg (fun m => !m) (rim_of_lt (by omega))
      simpa [not_lt.2 h, stackRim] using e

/-- The directions at the marked points of the two parts of a stack. -/
def partRim {a b c m l : ℕ} (g : ArcEnd (Fin m) (fun _ => 4) (b + c) → Bool)
    (g' : ArcEnd (Fin l) (fun _ => 4) (a + b) → Bool) :
    ∀ i : Fin 2, ArcEnd (Fin (![m, l] i)) (fun _ => 4) (stackSizes a b c i) → Bool
  | ⟨0, _⟩ => g
  | ⟨1, _⟩ => g'

/-- Directed arcs on top of directed arcs. -/
theorem exists_isDirection_stack {a b c m l : ℕ} {W : ArcDiagram (Fin m) (fun _ => 4) (b + c)}
    {P : ArcDiagram (Fin l) (fun _ => 4) (a + b)} {s t w : ℕ → Bool}
    {g : ArcEnd (Fin m) (fun _ => 4) (b + c) → Bool}
    {g' : ArcEnd (Fin l) (fun _ => 4) (a + b) → Bool} (hW : IsDirection W t w g)
    (hP : IsDirection P s t g') :
    ∃ f, IsDirection (n := l + m)
        (((stackArcs a b c).subst (stackParts W P)).reindex (pieceSlots m l)) s w f ∧
      (∀ q (d : Fin 4), f (Sum.inr ⟨Fin.natAdd l q, d⟩) = g (Sum.inr ⟨q, d⟩)) ∧
      ∀ q (d : Fin 4), f (Sum.inr ⟨Fin.castAdd m q, d⟩) = g' (Sum.inr ⟨q, d⟩) := by
  let D := stackArcs a b c
  let E := stackParts W P
  let e := pieceSlots m l
  let F : ArcDiagram.SubstEnd (Fin 2) (stackSizes a b c) (a + c) (fun i => Fin (![m, l] i))
      (fun _ _ => 4) → Bool :=
    Sum.elim (fun x => stackRim a b c s t w (stackKey a b c x)) fun x => partRim g g' x.1 x.2
  have hseam : ∀ i p, partRim g g' i (Sum.inl p) =
      !stackRim a b c s t w (stackKey a b c (Sum.inr ⟨i, p⟩))
    | ⟨0, _⟩, p => (hW.edge p).trans (Bool.not_not _).symm
    | ⟨1, _⟩, p => (hP.edge p).trans (Bool.not_not _).symm
  have harc : ∀ y, F (ArcDiagram.substArc D E y) = !F y := by
    rintro (x | ⟨⟨i, hi⟩, x⟩)
    · exact stackRim_stackPair s t w x
    · match i, hi, x with
      | 0, _, x => exact hW.flip x
      | 1, _, x => exact hP.flip x
  have hcross : ∀ y, ArcDiagram.substSeam y ≠ y → F (ArcDiagram.substSeam y) = !F y := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) h
    · exact absurd rfl h
    · exact hseam i p
    · exact ((Bool.not_not _).symm.trans (congrArg (fun m => !m) (hseam i p).symm))
    · exact absurd rfl h
  let G : ArcEnd (Σ i : Fin 2, Fin (![m, l] i)) (fun _ => 4) (a + c) → Bool := fun x =>
    F (ArcDiagram.substIncl x)
  have hG : ∀ x, G ((D.subst E).pair x) = !G x := fun x =>
    (congrArg F (ArcDiagram.substIncl_subst_pair D E x)).trans (through_flip harc hcross _)
  let f : ArcEnd (Fin (l + m)) (fun _ => 4) (a + c) → Bool := fun x =>
    G (ArcDiagram.reindexEndSymm (ks := fun _ => 4) e x)
  have hup : ∀ q (d : Fin 4), f (Sum.inr ⟨Fin.natAdd l q, d⟩) = g (Sum.inr ⟨q, d⟩) := fun q d =>
    congrArg (fun z : Σ i : Fin 2, Fin (![m, l] i) => G (Sum.inr ⟨z, d⟩))
      (e.symm_apply_eq.2 rfl : e.symm (Fin.natAdd l q) = ⟨0, q⟩)
  have hlow : ∀ q (d : Fin 4), f (Sum.inr ⟨Fin.castAdd m q, d⟩) = g' (Sum.inr ⟨q, d⟩) := fun q d =>
    congrArg (fun z : Σ i : Fin 2, Fin (![m, l] i) => G (Sum.inr ⟨z, d⟩))
      (e.symm_apply_eq.2 rfl : e.symm (Fin.castAdd m q) = ⟨1, q⟩)
  refine ⟨f, ⟨fun x => ?_, fun q => rfl, fun z => ?_, fun z => ?_⟩, hup, hlow⟩
  · exact (congrArg G (ArcDiagram.reindexEndSymm_reindexEnd e _)).trans (hG _)
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) z
    · rw [hlow, hlow, hP.even]
    · rw [hup, hup, hW.even]
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) z
    · rw [hlow, hlow, hP.odd]
    · rw [hup, hup, hW.odd]

/-! ### The diagram of a word -/

/-- The number of strands above a layer. -/
theorem length_cod (l : TangleLayer r) : (l.cod TangleStrand.reverse PEmpty.elim).length =
    (PlanarPiece.ofLayer l).after (l.dom TangleStrand.reverse PEmpty.elim).length := by
  obtain ⟨u, p, v⟩ := l
  rcases p with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  · simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, PlanarPiece.ofLayer, PlanarPiece.after]
    omega
  · simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, PlanarPiece.ofLayer, PlanarPiece.after]
    omega
  · simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, PlanarPiece.ofLayer, PlanarPiece.after]

/-- The arcs of the diagram of a word are directed by its strands, with the same signs. -/
theorem exists_isDirection_planarArcs : ∀ (ls : List (TangleLayer r)) {n : ℕ}
    {u v : List (TangleStrand r)} (_ : u.length = n)
    (_ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v)
    (hf : Fits n (ls.map PlanarPiece.ofLayer)),
    ∃ f, IsDirection (planarArcs n (ls.map PlanarPiece.ofLayer) hf) (up u) (up v) f ∧
      ∀ ε : ℤ, (∑ c, if arcSign f (wordOver (ls.map PlanarPiece.ofLayer)) c = ε then 1 else 0) =
        crossingCount ε ls
  | [], n, u, _, _, h, _ => by
    cases h
    refine ⟨_, isDirection_flatArcs (TemperleyLiebB.Diagram.id n) _ _ ?_, fun ε => rfl⟩
    rintro (i | i)
    · rfl
    · exact (Bool.not_not _).symm
  | l :: ls, n, _, v, hn, ⟨hu, h⟩, hf => by
    subst hu
    obtain ⟨g', hP, hc'⟩ := exists_isDirection_pieceArcs l hn hf.1
    obtain ⟨g, hW, hc⟩ := exists_isDirection_planarArcs ls
      ((length_cod l).trans (congrArg _ hn)) h hf.2
    obtain ⟨f, hf', hup, hlow⟩ := exists_isDirection_stack hW hP
    refine ⟨f, hf', fun ε => ?_⟩
    let p := PlanarPiece.ofLayer l
    let w := ls.map PlanarPiece.ofLayer
    have h1 : ∀ q, arcSign f (wordOver (p :: w)) (Fin.castAdd (wordCrossings w) q) =
        arcSign g' (fun _ => pieceOver p) q := fun q =>
      arcSign_congr (hlow q) (Fin.addCases_left (n := wordCrossings w) (motive := fun _ => Bool)
        (left := fun _ => pieceOver p) (right := wordOver w) q)
    have h2 : ∀ q, arcSign f (wordOver (p :: w)) (Fin.natAdd p.crossings q) =
        arcSign g (wordOver w) q := fun q =>
      arcSign_congr (hup q) (Fin.addCases_right (m := p.crossings) (motive := fun _ => Bool)
        (left := fun _ => pieceOver p) (right := wordOver w) q)
    exact (Fin.sum_univ_add (a := p.crossings) (b := wordCrossings w) _).trans
      ((congrArg₂ (· + ·)
        ((Finset.sum_congr rfl fun q _ => congrArg (fun z : ℤ => if z = ε then 1 else 0)
          (h1 q)).trans (hc' ε))
        ((Finset.sum_congr rfl fun q _ => congrArg (fun z : ℤ => if z = ε then 1 else 0)
          (h2 q)).trans (hc ε))).trans (List.countP_append (l₁ := [l]) (l₂ := ls)).symm)

/-! ### The orientation -/

open OrientedTangleDiagram in
/-- Directed arcs without ends orient the code of their link diagram. -/
theorem exists_orientation_codeOfArcs {n a b : ℕ} (h : a + b = 0)
    {A : ArcDiagram (Fin n) (fun _ => 4) (a + b)} (hA : (castArcs h A).IsDrawable)
    (o : Fin n → Bool) {s t : ℕ → Bool} {f : ArcEnd (Fin n) (fun _ => 4) (a + b) → Bool}
    (hf : IsDirection A s t f) : ∃ u : (codeOfArcs (castArcs h A) hA o).Orientation,
      ∀ c, (codeOfArcs (castArcs h A) hA o).sign u c = arcSign f o c := by
  obtain ⟨h1, -, h2, h3⟩ := hf
  generalize a + b = k at h A f
  subst h
  have key : ∀ (c : Fin n) (i : Fin 4), f (Sum.inr ⟨c, i + 2⟩) = !f (Sum.inr ⟨c, i⟩) := by
    intro c i
    match i with
    | 0 => exact h2 c
    | 1 => exact h3 c
    | 2 => rw [show (2 : Fin 4) + 2 = 0 by decide, h2, Bool.not_not]
    | 3 => rw [show (3 : Fin 4) + 2 = 1 by decide, h3, Bool.not_not]
  refine ⟨⟨fun d => f (Sum.inr ⟨d.1, d.2⟩), fun d => ?_, fun d => key d.1 d.2, fun _ => true⟩,
    fun c => ?_⟩
  · exact (congrArg f (inr_dartOf _)).trans (h1 _)
  · rw [PD.sign, oddOver_codeOfArcs]
    rfl

/-- **The orientation of the link diagram** of a closed diagram of directed strands: it has as many
crossings of either sign. -/
theorem exists_orientation_wordCode {r : ℕ} (ls : List (TangleLayer r))
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls [])
    (hf : Fits 0 (ls.map PlanarPiece.ofLayer))
    (hw : wordAfter 0 (ls.map PlanarPiece.ofLayer) = 0) :
    ∃ o : (wordCode (ls.map PlanarPiece.ofLayer) hf hw).Orientation,
      (Finset.univ.filter fun c : Fin (wordCode _ hf hw).numCrossings =>
        (wordCode _ hf hw).sign o c = 1).card = crossingCount 1 ls ∧
      (Finset.univ.filter fun c : Fin (wordCode _ hf hw).numCrossings =>
        (wordCode _ hf hw).sign o c = -1).card = crossingCount (-1) ls := by
  obtain ⟨f, hd, hc⟩ := exists_isDirection_planarArcs ls rfl h hf
  obtain ⟨u, hu⟩ := exists_orientation_codeOfArcs ((zero_add _).trans hw)
    (isDrawable_castArcs _ (isDrawable_planarArcs 0 _ hf)) (wordOver _) hd
  have key : ∀ ε : ℤ, (Finset.univ.filter fun c : Fin (wordCode _ hf hw).numCrossings =>
      (wordCode _ hf hw).sign u c = ε).card = crossingCount ε ls := by
    intro ε
    rw [Finset.card_filter]
    exact (Finset.sum_congr rfl fun c _ => congrArg (fun z : ℤ => if z = ε then 1 else 0)
      (hu c)).trans (hc ε)
  exact ⟨u, key 1, key (-1)⟩

end RefinedNotions

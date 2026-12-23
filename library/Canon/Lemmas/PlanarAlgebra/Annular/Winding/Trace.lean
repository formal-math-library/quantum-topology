import Canon.PlanarAlgebra.AnnularTL.Gluing
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Glue
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Following curves and gluing windings agree

`AnnularTL.Gluing` follows each curve of two glued annuli through the universal cover.  This file
shows that the result is the fold `AnnularTL.Winding.glue` of the windings of the two diagrams:
the same other ends, and the same numbers of closed curves that bound discs and that do not.
-/

namespace AnnularTL.Winding

open Sum Gluing

variable {n p s : ℕ}

/-- The lift in the period `q` of a marked point. -/
def lift (q : ℤ) : Fin n ⊕ Fin p → Boundary n p :=
  Sum.map (Prod.mk q) (Prod.mk q)

/-- The marked point and the period of a lifted point. -/
def split : Boundary n p → (Fin n ⊕ Fin p) × ℤ
  | Sum.inl (q, i) => (inl i, q)
  | Sum.inr (q, j) => (inr j, q)

/-- A lifted point is the lift of its marked point in its period. -/
theorem lift_split (b : Boundary n p) : lift (split b).2 (split b).1 = b := by
  rcases b with ⟨q, i⟩ | ⟨q, j⟩ <;> rfl

/-- The marked point and period of a lift. -/
theorem split_lift (q : ℤ) (x : Fin n ⊕ Fin p) : split (lift q x) = (x, q) := by
  rcases x with i | j <;> rfl

/-- Translation moves a lift to another period. -/
theorem translate_lift (c q : ℤ) (x : Fin n ⊕ Fin p) :
    (lift q x).translate c = lift (q + c) x := by
  rcases x with i | j <;> rfl

/-- The pairing with windings of a diagram: the other end of the curve through the lift of a
marked point in the period zero. -/
def wind (D : Diagram n p) (x : Fin n ⊕ Fin p) : (Fin n ⊕ Fin p) × ℤ :=
  split (D.arc (lift 0 x))

/-- The curves of a diagram in every period, through its pairing with windings. -/
theorem arc_lift (D : Diagram n p) (q : ℤ) (x : Fin n ⊕ Fin p) :
    D.arc (lift q x) = lift (q + (wind D x).2) (wind D x).1 := by
  have h : lift q x = (lift 0 x).translate q := by rw [translate_lift, zero_add]
  rw [h, D.arc_translate, wind]
  rcases D.arc (lift 0 x) with ⟨a, i⟩ | ⟨a, j⟩ <;>
    simp [split, lift, Boundary.translate, Point.translate, add_comm]

/-- The pairing with windings of a diagram has no fixed point. -/
theorem isPartial_wind (D : Diagram n p) : IsPartial (wind D) ∅ := by
  have hs : ∀ x, wind D (wind D x).1 = (x, -(wind D x).2) := fun x => by
    have h1 := arc_lift D 0 x
    have h2 := congrArg D.arc h1
    rw [D.arc_arc, arc_lift] at h2
    have h3 := congrArg split h2
    rw [split_lift, split_lift] at h3
    simp only [Prod.ext_iff] at h3 ⊢
    exact ⟨h3.1.symm, by omega⟩
  refine ⟨hs, fun x => ⟨fun h => ?_, fun h => absurd h (Set.notMem_empty _)⟩⟩
  have h1 := hs x
  rw [h] at h1
  have h2 : (wind D x).2 = -(wind D x).2 := congrArg Prod.snd h1
  have h3 := arc_lift D 0 x
  rw [h, show (wind D x).2 = 0 by omega] at h3
  exact absurd h3 (D.arc_ne _)

/-- The points of the two annuli before gluing. -/
abbrev Node (n p s : ℕ) : Type :=
  (Fin n ⊕ Fin p) ⊕ (Fin p ⊕ Fin s)

/-- A node with a winding moved by `a` periods. -/
def moveBy (a : ℤ) (v : Node n p s × ℤ) : Node n p s × ℤ :=
  (v.1, a + v.2)

/-- The stop of a curve that arrives at a node in a given period: an outside point, or a middle
point and the side into which it continues. -/
def arrive : Node n p s × ℤ → Boundary n s ⊕ State p
  | (Sum.inl (Sum.inl i), q) => inl (inl (q, i))
  | (Sum.inl (Sum.inr j), q) => inr ((q, j), true)
  | (Sum.inr (Sum.inl j), q) => inr ((q, j), false)
  | (Sum.inr (Sum.inr k), q) => inl (inr (q, k))

/-- A stop moved by `c` periods. -/
def moveStop (c : ℤ) : Boundary n s ⊕ State p → Boundary n s ⊕ State p :=
  Sum.map (Boundary.translate c) fun S => ((S.1.1 + c, S.1.2), S.2)

/-- Moving an arrival is arriving in the moved period. -/
theorem moveStop_arrive (c : ℤ) (v : Node n p s × ℤ) :
    moveStop c (arrive v) = arrive (moveBy c v) := by
  obtain ⟨(i | j) | (j | k), q⟩ := v <;>
    simp [arrive, moveBy, moveStop, Boundary.translate, Point.translate, add_comm]

/-- Arrivals at different nodes or periods are different stops. -/
theorem arrive_injective : Function.Injective (arrive (n := n) (p := p) (s := s)) := by
  rintro ⟨(i | j) | (j | k), q⟩ ⟨(i' | j') | (j' | k'), q'⟩ h <;> simp_all [arrive]

/-- Moving a stop by two amounts is moving it by their sum. -/
theorem moveStop_moveStop (a b : ℤ) (X : Boundary n s ⊕ State p) :
    moveStop a (moveStop b X) = moveStop (b + a) X := by
  rcases X with (⟨q, i⟩ | ⟨q, i⟩) | ⟨⟨q, i⟩, t⟩ <;>
    simp [moveStop, Boundary.translate, Point.translate, add_assoc]

variable (E : Diagram p s) (D : Diagram n p)

/-- The disjoint union of the windings of two diagrams. -/
abbrev both : Node n p s → Node n p s × ℤ :=
  joinArcs (wind D) (wind E)

/-- A curve continuing into the outer annulus. -/
theorem step_true (a : ℤ) (j : Fin p) :
    step E D ((a, j), true) = arrive (moveBy a (both E D (inr (inl j)))) := by
  have h : E.arc (inl (a, j)) = lift (a + (wind E (inl j)).2) (wind E (inl j)).1 :=
    arc_lift E a (inl j)
  obtain ⟨u, w, hu⟩ : ∃ u w, wind E (inl j) = (u, w) := ⟨_, _, rfl⟩
  rw [hu] at h
  rcases u with u | u <;> simp [step, h, hu, lift, joinArcs, pushArc, moveBy, arrive]

/-- A curve continuing into the inner annulus. -/
theorem step_false (a : ℤ) (j : Fin p) :
    step E D ((a, j), false) = arrive (moveBy a (both E D (inl (inr j)))) := by
  have h : D.arc (inr (a, j)) = lift (a + (wind D (inr j)).2) (wind D (inr j)).1 :=
    arc_lift D a (inr j)
  obtain ⟨u, w, hu⟩ : ∃ u w, wind D (inr j) = (u, w) := ⟨_, _, rfl⟩
  rw [hu] at h
  rcases u with u | u <;> simp [step, h, hu, lift, joinArcs, pushArc, moveBy, arrive]

/-- The first stop of a curve from an outside point. -/
theorem start_lift (a : ℤ) (x : Fin n ⊕ Fin s) :
    start E D (lift a x) = arrive (moveBy a (both E D (Sum.map inl inr x))) := by
  rcases x with i | k
  · have h : D.arc (inl (a, i)) = lift (a + (wind D (inl i)).2) (wind D (inl i)).1 :=
      arc_lift D a (inl i)
    obtain ⟨u, w, hu⟩ : ∃ u w, wind D (inl i) = (u, w) := ⟨_, _, rfl⟩
    rw [hu] at h
    rcases u with u | u <;> simp [start, h, hu, lift, joinArcs, pushArc, moveBy, arrive]
  · have h : E.arc (inr (a, k)) = lift (a + (wind E (inr k)).2) (wind E (inr k)).1 :=
      arc_lift E a (inr k)
    obtain ⟨u, w, hu⟩ : ∃ u w, wind E (inr k) = (u, w) := ⟨_, _, rfl⟩
    rw [hu] at h
    rcases u with u | u <;> simp [start, h, hu, lift, joinArcs, pushArc, moveBy, arrive]

/-- Taking `a + b` steps is taking `b` steps and then `a` steps. -/
theorem walk_add (a b : ℕ) (X : Boundary n s ⊕ State p) :
    walk E D (a + b) X = walk E D a (walk E D b X) :=
  Function.iterate_add_apply _ a b X

/-- A boundary point, once reached, is kept. -/
theorem walk_inl (k : ℕ) (b : Boundary n s) : walk E D k (inl b) = inl b :=
  Function.iterate_fixed (by rfl) k

/-- One step from a middle point. -/
theorem walk_succ_inr (k : ℕ) (S : State p) :
    walk E D (k + 1) (inr S) = walk E D k (step E D S) :=
  Function.iterate_succ_apply _ k (inr S)

/-- A step commutes with moving by periods. -/
theorem step_moveStop (c : ℤ) (S : State p) :
    step E D ((S.1.1 + c, S.1.2), S.2) = moveStop c (step E D S) := by
  obtain ⟨⟨a, j⟩, _ | _⟩ := S
  · rw [step_false, step_false, moveStop_arrive]; simp [moveBy]; ring_nf
  · rw [step_true, step_true, moveStop_arrive]; simp [moveBy]; ring_nf

/-- Steps commute with moving by periods. -/
theorem walk_moveStop (c : ℤ) (k : ℕ) (X : Boundary n s ⊕ State p) :
    walk E D k (moveStop c X) = moveStop c (walk E D k X) := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rcases X with b | S
    · rw [show moveStop c (inl b : Boundary n s ⊕ State p) = inl (b.translate c) from rfl,
        walk_inl, walk_inl]; rfl
    · rw [show moveStop c (inr S : Boundary n s ⊕ State p) = inr ((S.1.1 + c, S.1.2), S.2) from rfl,
        walk_succ_inr, walk_succ_inr, step_moveStop, ih]

/-- Two middle points with the same next middle point are equal. -/
theorem step_injective {S S' T : State p} (h : step E D S = inr T) (h' : step E D S' = inr T) :
    S = S' := by
  have hp : IsPartial (both E D) ∅ := isPartial_joinArcs (isPartial_wind D) (isPartial_wind E)
  have key : ∀ (z z' : Node n p s) (a a' : ℤ),
      arrive (moveBy a (both E D z)) = arrive (moveBy a' (both E D z')) → z = z' ∧ a = a' := by
    intro z z' a a' he
    have e := arrive_injective he
    simp only [moveBy, Prod.ext_iff] at e
    have s1 := hp.symm z
    rw [e.1, hp.symm z'] at s1
    simp only [Prod.ext_iff] at s1
    exact ⟨s1.1.symm, by omega⟩
  obtain ⟨⟨a, j⟩, _ | _⟩ := S <;> obtain ⟨⟨a', j'⟩, _ | _⟩ := S' <;>
    simp only [step_false, step_true] at h h' <;>
    obtain ⟨h1, h2⟩ := key _ _ _ _ (h.trans h'.symm) <;> simp_all only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]

/-- Iterating a period. -/
theorem walk_mul {K : ℕ} {c : ℤ} {X : Boundary n s ⊕ State p}
    (h : walk E D K X = moveStop c X) (m : ℕ) : walk E D (m * K) X = moveStop (m * c) X := by
  induction m with
  | zero =>
    rcases X with (⟨q, i⟩ | ⟨q, i⟩) | ⟨⟨q, i⟩, t⟩ <;>
      simp [walk, moveStop, Boundary.translate, Point.translate]
  | succ m ih =>
    rw [Nat.succ_mul, walk_add, h, walk_moveStop, ih, moveStop_moveStop]
    congr 1
    push_cast
    ring

/-- A curve that does not leave the middle within `2 * p` steps returns, moved by some periods,
within as many steps. -/
theorem exists_period (S : State p) (h : (walk E D (2 * p) (inr S)).isRight) :
    ∃ P c, 0 < P ∧ P ≤ 2 * p ∧ walk E D P (inr S) = moveStop c (inr S) := by
  have hall : ∀ i : Fin (2 * p + 1), ∃ T, walk E D i (inr S) = inr T := fun i => by
    rcases hi : walk E D i (inr S) with b | T
    · have h2 := walk_add E D (2 * p - i) i (inr S)
      rw [Nat.sub_add_cancel (by omega), hi, walk_inl] at h2
      rw [h2] at h
      simp at h
    · exact ⟨T, rfl⟩
  choose T hT using hall
  obtain ⟨i, i', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => ((T i).1.2, (T i).2)) (by simp; omega)
  wlog hlt : (i : ℕ) < i' generalizing i i'
  · exact this i' i hne.symm he.symm (by omega)
  simp only [Prod.ext_iff] at he
  have hmove : T i' = (((T i).1.1 + ((T i').1.1 - (T i).1.1), (T i).1.2), (T i).2) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [he]
  refine ⟨i' - i, (T i').1.1 - (T i).1.1, by omega, by omega, ?_⟩
  generalize (T i').1.1 - (T i).1.1 = c at hmove
  -- go back from the step `i` to the step `0`
  have key : ∀ d, d ≤ (i : ℕ) →
      walk E D (i' - d) (inr S) = moveStop c (walk E D (i - d) (inr S)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hT, hmove]
      rfl
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      obtain ⟨U, hU⟩ : ∃ U, walk E D (i - (d + 1)) (inr S) = inr U :=
        ⟨_, hT ⟨i - (d + 1), by omega⟩⟩
      obtain ⟨U', hU'⟩ : ∃ U, walk E D (i' - (d + 1)) (inr S) = inr U :=
        ⟨_, hT ⟨i' - (d + 1), by omega⟩⟩
      obtain ⟨V, hV⟩ : ∃ V, walk E D (i' - d) (inr S) = inr V :=
        ⟨_, hT ⟨i' - d, by omega⟩⟩
      rw [show (i' : ℕ) - d = 1 + (i' - (d + 1)) by omega, walk_add, hU', walk_succ_inr] at h1 hV
      rw [show (i : ℕ) - d = 1 + (i - (d + 1)) by omega, walk_add, hU, walk_succ_inr] at h1
      change step E D U' = moveStop c (step E D U) at h1
      rw [← step_moveStop] at h1
      rw [hU, hU', step_injective E D hV (h1 ▸ hV)]
      rfl
  simpa [walk] using key i le_rfl

/-- A curve that does not leave the middle within `2 * p` steps never leaves it. -/
theorem walk_isRight (S : State p) (h : (walk E D (2 * p) (inr S)).isRight) (k : ℕ) :
    (walk E D k (inr S)).isRight := by
  obtain ⟨P, c, hP, hP', he⟩ := exists_period E D S h
  rw [← Nat.mod_add_div k P, Nat.mul_comm, walk_add, walk_mul E D he, walk_moveStop]
  rcases hr : walk E D (k % P) (inr S) with b | T
  · have h2 := walk_add E D (2 * p - k % P) (k % P) (inr S)
    have := Nat.mod_lt k hP
    rw [Nat.sub_add_cancel (by omega), hr, walk_inl] at h2
    rw [h2] at h
    simp at h
  · rfl

/-- A curve that leaves the middle has left it after `2 * p` steps. -/
theorem walk_eq_of_inl {X : Boundary n s ⊕ State p} {k : ℕ} {b : Boundary n s}
    (h : walk E D k X = inl b) : walk E D (2 * p) X = inl b := by
  rcases X with b' | S
  · rw [walk_inl] at h ⊢
    exact h
  · rcases h2 : walk E D (2 * p) (inr S) with b' | T
    · rcases le_total k (2 * p) with hk | hk
      · rw [← h2, ← Nat.sub_add_cancel hk, walk_add, h, walk_inl]
      · rw [← h, ← Nat.sub_add_cancel hk, walk_add, h2, walk_inl]
    · have := walk_isRight E D S (by rw [h2]; rfl) k
      rw [h] at this
      simp at this

/-- The middle point of a stop lies in `L`. -/
def InMiddle (L : List (Fin p)) (X : Boundary n s ⊕ State p) : Prop :=
  Sum.elim (fun _ => False) (fun S => S.1.2 ∈ L) X

/-- Moving by periods keeps the middle point. -/
theorem inMiddle_moveStop (L : List (Fin p)) (c : ℤ) (X : Boundary n s ⊕ State p) :
    InMiddle L (moveStop c X) ↔ InMiddle L X := by
  rcases X with b | S <;> rfl

/-- A chain of curves from the node `z` to a node with a winding whose inner stops lie in `L`. -/
def Runs (L : List (Fin p)) (z : Node n p s) (v : Node n p s × ℤ) : Prop :=
  ∃ k, walk E D k (arrive (both E D z)) = arrive v ∧
    ∀ i < k, InMiddle L (walk E D i (arrive (both E D z)))

/-- A single curve is a chain. -/
theorem runs_base (z : Node n p s) : Runs E D [] z (both E D z) :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- A chain remains one when more middle points are allowed. -/
theorem Runs.mono {L L' : List (Fin p)} {z : Node n p s} {v : Node n p s × ℤ}
    (h : Runs E D L z v) (hL : ∀ i ∈ L, i ∈ L') : Runs E D L' z v := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k, h1, fun i hi => ?_⟩
  have := h2 i hi
  rcases hX : walk E D i (arrive (both E D z)) with b | S <;> rw [hX] at this
  · exact this
  · exact hL _ this

/-- Two chains that meet at a middle point make a chain. -/
theorem Runs.trans {L : List (Fin p)} {z u u' : Node n p s} {w : ℤ} {v : Node n p s × ℤ}
    {S : State p} (h : Runs E D L z (u, w)) (h' : Runs E D L u' v)
    (hu : arrive (u, w) = inr S) (hS : S.1.2 ∈ L)
    (hnext : step E D S = arrive (moveBy w (both E D u'))) : Runs E D L z (moveBy w v) := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨k', h1', h2'⟩ := h'
  have e : ∀ i, walk E D (i + 1 + k) (arrive (both E D z)) =
      moveStop w (walk E D i (arrive (both E D u'))) := fun i => by
    rw [walk_add, h1, hu, walk_succ_inr, hnext, ← moveStop_arrive, walk_moveStop]
  refine ⟨k' + 1 + k, by rw [e, h1', moveStop_arrive], fun i hi => ?_⟩
  rcases Nat.lt_or_ge i k with hik | hik
  · exact h2 i hik
  rcases Nat.eq_or_lt_of_le hik with rfl | hik
  · rw [h1, hu]
    exact hS
  · rw [show i = i - k - 1 + 1 + k by omega, e, inMiddle_moveStop]
    exact h2' _ (by omega)

/-- The two copies of a middle point, glued to each other. -/
abbrev midPair (j : Fin p) : Node n p s × Node n p s :=
  (inl (inr j), inr (inl j))

/-- Membership in the glued points of a list of middle points. -/
theorem mem_ends_midPair {l : List (Fin p)} {z : Node n p s} :
    z ∈ ends (l.map midPair) ↔ ∃ j ∈ l, z = inl (inr j) ∨ z = inr (inl j) := by
  simp [ends]

/-- The middle point `r` begins a closed curve that has no middle point before it. -/
def Opens (r : Fin p) : Prop :=
  IsClosedAt E D r ∧ IsFirstAt E D r

instance Opens.decidable (r : Fin p) : Decidable (Opens E D r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The middle points of a closed curve with first point `r` are not before `r`, at all times. -/
theorem le_of_opens {r : Fin p} (h : Opens E D r) (t : ℕ) :
    ∃ S : State p, walk E D t (inr ((0, r), true)) = inr S ∧ r ≤ S.1.2 := by
  obtain ⟨P, c, hP, hP', he⟩ := exists_period E D _ h.1
  have hlt := Nat.mod_lt t hP
  have hf := h.2 ⟨t % P, by omega⟩
  have hr := walk_isRight E D _ h.1 (t % P)
  rw [← Nat.mod_add_div t P, Nat.mul_comm, walk_add, walk_mul E D he, walk_moveStop]
  rcases hX : walk E D (t % P) (inr ((0, r), true)) with b | S <;> rw [hX] at hr
  · simp at hr
  · simp only [hX, Sum.elim_inr] at hf
    exact ⟨_, rfl, hf⟩

/-- Closing a curve at a gluing step is opening a closed curve, and its winding is zero exactly
when the curve returns to the same lift. -/
theorem closes_iff {pre : List (Fin p)} {r : Fin p} {τ : Node n p s → Node n p s × ℤ}
    (hτ : IsPartial τ {z | z ∈ ends (pre.map midPair)})
    (hruns : ∀ z ∉ ends (pre.map (midPair (n := n) (s := s))), Runs E D pre z (τ z))
    (hpre : ∀ i, i ∈ pre ↔ r < i) :
    ((τ (inl (inr r))).1 = inr (inl r) ↔ Opens E D r) ∧
      ((τ (inl (inr r))).1 = inr (inl r) →
        (ReturnsAt E D r ↔ (τ (inl (inr r))).2 = 0)) := by
  have hy : (inl (inr r) : Node n p s) ∉ ends (pre.map midPair) := by
    rw [mem_ends_midPair]; simp [hpre]
  have hy' : (inr (inl r) : Node n p s) ∉ ends (pre.map midPair) := by
    rw [mem_ends_midPair]; simp [hpre]
  obtain ⟨k, hk, hin⟩ := hruns _ hy'
  have e0 : ∀ i, walk E D (i + 1) (inr ((0, r), true)) =
      walk E D i (arrive (both E D (inr (inl r)))) := fun i => by
    rw [walk_succ_inr, step_true]; simp [moveBy]
  have hsymm : (τ (inl (inr r))).1 = inr (inl r) →
      τ (inr (inl r)) = (inl (inr r), -(τ (inl (inr r))).2) := fun h => by
    have := hτ.symm (inl (inr r))
    rwa [h] at this
  have hper : (τ (inl (inr r))).1 = inr (inl r) →
      walk E D (k + 1) (inr ((0, r), true)) =
        moveStop (-(τ (inl (inr r))).2) (inr ((0, r), true)) := fun h => by
    rw [e0, hk, hsymm h]
    simp [arrive, moveStop]
  have hall : (τ (inl (inr r))).1 = inr (inl r) → ∀ t, ∃ S : State p,
      walk E D t (inr ((0, r), true)) = inr S ∧ r ≤ S.1.2 := fun h t => by
    rw [← Nat.mod_add_div t (k + 1), Nat.mul_comm, walk_add, walk_mul E D (hper h),
      walk_moveStop]
    have hlt := Nat.mod_lt t (show 0 < k + 1 by omega)
    generalize t % (k + 1) = t' at hlt
    rcases t' with _ | t'
    · exact ⟨_, rfl, le_rfl⟩
    · have := hin t' (by omega)
      rw [e0]
      rcases hX : walk E D t' (arrive (both E D (inr (inl r)))) with b | S <;> rw [hX] at this
      · exact absurd this id
      · exact ⟨_, rfl, le_of_lt ((hpre _).1 this)⟩
  refine ⟨⟨fun h => ⟨?_, fun i => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨S, hS, -⟩ := hall h (2 * p)
    rw [IsClosedAt, hS]; rfl
  · obtain ⟨S, hS, hle⟩ := hall h i
    rw [hS]; exact hle
  · obtain ⟨S, hS, hle⟩ := le_of_opens E D h (k + 1)
    rw [e0, hk] at hS
    obtain ⟨v, w, hv⟩ : ∃ v w, τ (inr (inl r)) = (v, w) := ⟨_, _, rfl⟩
    rw [hv] at hS
    have hs := hτ.symm (inr (inl r))
    rw [hv] at hs
    simp only at hs
    have hout : v ∉ ends (pre.map midPair) := fun hmem => by
      have h2 := (hτ.fixed v).2 hmem
      rw [hs] at h2
      exact hy' ((hτ.fixed _).1 (by rw [hv]; exact h2.symm))
    have hne : v ≠ inr (inl r) := fun he => hy' ((hτ.fixed _).1 (by rw [hv]; exact he))
    rcases v with (i | j) | (j | i) <;> simp [arrive] at hS
    · subst hS
      rw [mem_ends_midPair] at hout
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [hs]
      · exact absurd ⟨j, (hpre j).2 hlt, Or.inl rfl⟩ hout
    · subst hS
      rw [mem_ends_midPair] at hout
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd rfl hne
      · exact absurd ⟨j, (hpre j).2 hlt, Or.inr rfl⟩ hout
  · obtain ⟨S, hS, -⟩ := hall h (2 * p)
    obtain ⟨P, c, hP, hP', hc⟩ := exists_period E D ((0, r), true) (by rw [hS]; rfl)
    generalize hw : (τ (inl (inr r))).2 = w
    have hper' := hper h
    rw [hw] at hper'
    have same : ∀ {K K' : ℕ} {a a' : ℤ}, walk E D K (inr ((0, r), true)) =
        moveStop a (inr ((0, r), true)) → walk E D K' (inr ((0, r), true)) =
        moveStop a' (inr ((0, r), true)) → (K' : ℤ) * a = K * a' := by
      intro K K' a a' ha ha'
      have h1 := walk_mul E D ha K'
      have h2 := walk_mul E D ha' K
      rw [Nat.mul_comm, h2] at h1
      simpa [moveStop] using h1.symm
    constructor
    · rintro ⟨i, hi⟩
      have := same hper' (a' := 0) (K' := i + 1) (by rw [hi]; simp [moveStop])
      have : ((i : ℕ) + 1 : ℤ) * (-w) = 0 := by push_cast at this ⊢; simpa using this
      rcases mul_eq_zero.1 this with h0 | h0 <;> omega
    · intro h0
      have := same hc hper'
      rw [h0, neg_zero, mul_zero] at this
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · refine ⟨⟨P - 1, by omega⟩, ?_⟩
        simp only
        rw [Nat.sub_add_cancel hP, hc, h1]
        simp [moveStop]

/-- The state of the fold after the middle points of an upper segment: every chain runs through
these points, and the counts are those of the closed curves whose first point lies there. -/
theorem fold_invariant (pre post : List (Fin p)) (hl : (List.finRange p).reverse = pre ++ post) :
    (∀ z ∉ ends (pre.map (midPair (n := n) (s := s))),
        Runs E D pre z ((glueList (both E D, 0, 0) (pre.map midPair)).1 z)) ∧
      (glueList (both E D, 0, 0) (pre.map midPair)).2 =
        (pre.countP (fun i => decide (Opens E D i ∧ ReturnsAt E D i)),
          pre.countP (fun i => decide (Opens E D i ∧ ¬ ReturnsAt E D i))) := by
  induction pre using List.reverseRecOn generalizing post with
  | nil => exact ⟨fun z _ => runs_base E D z, rfl⟩
  | append_singleton pre r ih =>
    obtain ⟨hruns, hcount⟩ := ih (r :: post) (by simpa using hl)
    have hnd : (pre ++ r :: post).Nodup := by
      rw [show pre ++ r :: post = (List.finRange p).reverse by simpa using hl.symm]
      simpa using List.nodup_finRange p
    have hsort : (pre ++ r :: post).Pairwise (fun a b => b < a) := by
      rw [show pre ++ r :: post = (List.finRange p).reverse by simpa using hl.symm,
        List.pairwise_reverse]
      exact List.pairwise_lt_finRange p
    have hpre : ∀ i, i ∈ pre ↔ r < i := fun i => by
      rw [List.pairwise_append] at hsort
      refine ⟨fun hi => hsort.2.2 i hi r (by simp), fun hi => ?_⟩
      have hmem : i ∈ pre ++ r :: post := by
        rw [show pre ++ r :: post = (List.finRange p).reverse by simpa using hl.symm]
        simp
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with h | rfl | h
      · exact h
      · exact absurd hi (lt_irrefl _)
      · exact absurd (List.rel_of_pairwise_cons hsort.2.1 h) (not_lt.2 hi.le)
    have hnd' : (ends (pre.map (midPair (n := n) (s := s)))).Nodup := by
      simp only [ends, List.flatMap_map]
      rw [List.nodup_flatMap]
      refine ⟨fun x _ => by simp, List.Pairwise.imp ?_ (List.nodup_append'.1 hnd).1⟩
      intro i j hij
      simp [Function.onFun, List.disjoint_left, hij]
    have hpart := (isPartial_joinArcs (isPartial_wind D) (isPartial_wind E)).glueList
      (l := pre.map (midPair (n := n) (s := s))) hnd' (fun x _ => by simp) 0 0
    rw [Set.empty_union] at hpart
    generalize hg : glueList (both E D, 0, 0) (pre.map midPair) = g at hruns hcount hpart
    obtain ⟨τ, c, e⟩ := g
    simp only at hruns hcount hpart
    have hcl := closes_iff E D hpart hruns hpre
    rw [List.map_append, glueList_append, hg]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [ends_append, List.mem_append, not_or, List.map_cons, List.map_nil, ends_cons,
        List.mem_cons] at hz
      obtain ⟨hz, hzy, hzy', -⟩ := hz
      have hmono : ∀ {u v}, Runs E D pre u v → Runs E D (pre ++ [r]) u v := fun h =>
        h.mono E D fun i hi => List.mem_append_left _ hi
      show Runs E D (pre ++ [r]) z (Winding.glueArc τ (inl (inr r)) (inr (inl r)) z)
      simp only [Winding.glueArc, hzy, hzy', or_self, if_false]
      have hrun := hmono (hruns z hz)
      obtain ⟨u, w, hu⟩ : ∃ u w, τ z = (u, w) := ⟨_, _, rfl⟩
      rw [hu] at hrun ⊢
      split_ifs with h1 h2
      · subst h1
        exact Runs.trans E D hrun (hmono (hruns (inr (inl r)) (by
          rw [mem_ends_midPair]; simp [hpre]))) rfl (by simp) (step_true E D w r)
      · subst h2
        exact Runs.trans E D hrun (hmono (hruns (inl (inr r)) (by
          rw [mem_ends_midPair]; simp [hpre]))) rfl (by simp) (step_false E D w r)
      · exact hrun
    · show (glueStep (τ, c, e) (midPair r)).2 = _
      simp only [Prod.ext_iff] at hcount
      simp only [glueStep, List.countP_append, List.countP_singleton]
      by_cases hclose : (τ (inl (inr r))).1 = inr (inl r)
      · rw [if_pos hclose]
        have hop := hcl.1.1 hclose
        have hret := hcl.2 hclose
        by_cases h0 : (τ (inl (inr r))).2 = 0
        · simp [h0, hop, hret.2 h0, hcount.1, hcount.2]
        · simp [h0, hop, mt hret.1 h0, hcount.1, hcount.2]
      · rw [if_neg hclose]
        simp [mt hcl.1.2 hclose, hcount.1, hcount.2]

/-- The fold over the middle points in their order, read from the last one. -/
theorem glueList_midPairs :
    glueList (both E D, 0, 0) (midPairs n p s) =
      glueList (both E D, 0, 0) ((List.finRange p).reverse.map midPair) :=
  glueList_perm (((List.reverse_perm (List.finRange p)).symm).map _)
    (isPartial_joinArcs (isPartial_wind D) (isPartial_wind E)) nodup_ends_midPairs
    (fun x _ => by simp) 0 0

/-- The other ends of curves in two glued annuli are given by the glued windings. -/
theorem arc_eq (a : ℤ) (x : Fin n ⊕ Fin s) :
    Gluing.arc E D (lift a x) =
      lift (a + ((glue (wind D) (wind E)).1 x).2) ((glue (wind D) (wind E)).1 x).1 := by
  obtain ⟨k, hk, -⟩ := (fold_invariant E D (List.finRange p).reverse [] (by simp)).1
    (Sum.map inl inr x) (by rw [mem_ends_midPair]; rcases x with x | x <;> simp)
  rw [← glueList_midPairs, glue_spec (isPartial_wind D) (isPartial_wind E)] at hk
  have hk' : walk E D k (start E D (lift a x)) =
      arrive (moveBy a (pushArc (Sum.map inl inr) ((glue (wind D) (wind E)).1 x))) := by
    rw [start_lift, ← moveStop_arrive, walk_moveStop, hk, moveStop_arrive]
  generalize (glue (wind D) (wind E)).1 x = v at hk'
  obtain ⟨u | u, w⟩ := v <;>
    · simp only [pushArc, moveBy, Sum.map_inl, Sum.map_inr, arrive] at hk'
      rw [Gluing.arc, walk_eq_of_inl E D hk']
      rfl

/-- The numbers of closed curves of two glued annuli are those of the glued windings. -/
theorem circles_eq :
    (glue (wind D) (wind E)).2 = (contractibleCircles E D, essentialCircles E D) := by
  have h := (fold_invariant E D (List.finRange p).reverse [] (by simp)).2
  rw [← glueList_midPairs] at h
  show (glueList (both E D, 0, 0) (midPairs n p s)).2 = _
  rw [h]
  simp only [contractibleCircles, essentialCircles, Prod.ext_iff,
    List.countP_eq_length_filter, Fin.univ_def, Finset.card, Finset.filter]
  constructor <;>
    simp only [Multiset.filter_coe, Multiset.coe_card, List.filter_reverse, List.length_reverse] <;>
    refine congrArg List.length (List.filter_congr fun i _ => ?_) <;>
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Opens] <;> tauto

end AnnularTL.Winding

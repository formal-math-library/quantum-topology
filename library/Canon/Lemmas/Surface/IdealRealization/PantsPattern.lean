/-
Side labellings of ideal triangles along a pants decomposition, with one vertex on every pants
curve.
-/
import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Lemmas.Surface.IdealRealization.ModelPattern

/-!
# Patterns of ideal triangles along a pants decomposition

A closed surface cut into pairs of pants along curves is described by a *pants pattern*
`Q : Surface.PantsPattern P Γ`: the pairs of pants `p : P`, the curves `Γ`, the curve
`Q.curve p j` at the *port* `j : Fin 3` of `p`, and a colouring of the pairs of pants with two
colours such that every curve lies on one pair of pants of each colour.

The labelling `Q.side` of the sides of five ideal triangles for each pair of pants realises this
picture with one vertex on each curve: the glued space is the surface minus one point on each
curve, and each curve is an edge, a loop at its point.  Each pair of pants is cut by six arcs, a
front arc and a back arc from the port `j` to the port `j + 1` for each `j`, into

* a front triangle, bounded by the three front arcs, and a back triangle, bounded by the three
  back arcs;
* for each port `j` a hole triangle, bounded by the front arc and the back arc which start at
  the port `j` and by the curve at the port `j`: it is the annulus between this curve and the
  closed path made of the two arcs, pinched at the port `j`.

The pairs of pants of the colour `true` carry the mirror image of this pattern.

## Main definitions and results

* `Surface.PantsPattern`, `Surface.PantsPattern.side`, `Surface.PantsPattern.vert`: a pants
  pattern, its side labelling, and the curve on which a corner lies.
* `Surface.PantsPattern.localSide`, `localPort`, `localRank`: the sides of the five triangles of
  one pair of pants, the ports at their corners, and the place of a corner among the five
  corners at its port.  All facts about one pair of pants are decided on these tables.
* `Surface.PantsPattern.sideLeTwo_side`, `not_isBoundarySide_side`, `side_surjective`: every
  edge is a side exactly twice.
* `Surface.PantsPattern.eqvGen_cornerGlued_iff`, `card_quot_cornerGlued_side`: two corners are
  glued exactly when they lie on the same curve; the vertices of the pattern are the curves.
-/

open Sum

namespace Surface

/-- A *pants pattern*: the pairs of pants `p : P` of a pants decomposition with curves `Γ`,
`curve p j` the `j`-th boundary curve of `p`, and a two-colouring of the pants such that every
curve is a boundary curve of exactly one pair of pants of each colour, once. -/
structure PantsPattern (P Γ : Type*) where
  /-- The curve at the port `j` of the pair of pants `p`. -/
  curve : P → Fin 3 → Γ
  /-- The colour of a pair of pants. -/
  colour : P → Bool
  /-- Every curve lies at exactly one port of exactly one pair of pants of each colour. -/
  existsUnique : ∀ (c : Γ) (b : Bool), ∃! x : P × Fin 3, colour x.1 = b ∧ curve x.1 x.2 = c

namespace PantsPattern

variable {P Γ : Type*}

/-- The side labelling of the triangulation of a pants pattern.  Faces `(p, inl b)`: the front
(`b = false`) and back (`b = true`) triangles of `p`; `(p, inr j)`: the hole triangle at the
curve `j`.  Edges `inl c`: the loop at the puncture on the curve `c`; `inr (p, j, b)`: the
front (`b = false`) or back (`b = true`) arc of `p` from the puncture `j` to the puncture
`j + 1`.  The pants of the colour `true` carry the mirror image of the pattern. -/
def side (Q : PantsPattern P Γ) : P × (Bool ⊕ Fin 3) → Fin 3 → Γ ⊕ P × Fin 3 × Bool
  | (p, .inl b), k => .inr (p, if b = Q.colour p then k else Fin.rev k, b)
  | (p, .inr j), k =>
      if k = 0 then .inr (p, j, Q.colour p)
      else if k = 1 then .inl (Q.curve p j)
      else .inr (p, j, !Q.colour p)

/-- The vertex of a corner of the pattern: the curve on which its puncture lies. -/
def vert (Q : PantsPattern P Γ) : P × (Bool ⊕ Fin 3) → Fin 3 → Γ
  | (p, .inl b), k => Q.curve p (if b = Q.colour p then k else -k)
  | (p, .inr j), k => Q.curve p (if k = 0 then j + 1 else j)

/-! ### One pair of pants -/

/-- The sides of the five triangles of a pair of pants of the colour `c`: the label `inl j` is
the boundary curve at the port `j`, the label `inr (j, b)` the front (`b = false`) or back
(`b = true`) arc from the port `j` to the port `j + 1`. -/
def localSide (c : Bool) : Bool ⊕ Fin 3 → Fin 3 → Fin 3 ⊕ Fin 3 × Bool
  | .inl b, k => .inr (if b = c then k else Fin.rev k, b)
  | .inr j, k => if k = 0 then .inr (j, c) else if k = 1 then .inl j else .inr (j, !c)

/-- The port at which the corner `k` of a triangle of a pair of pants of the colour `c` lies:
the corner `k` is the start of the side `k`. -/
def localPort (c : Bool) : Bool ⊕ Fin 3 → Fin 3 → Fin 3
  | .inl b, k => if b = c then k else -k
  | .inr j, k => if k = 0 then j + 1 else j

/-- The number of corners that follow a corner of a triangle of a pair of pants around its port,
inside the pair of pants: the five corners at a port are passed one after the other, from the
boundary curve to the boundary curve. -/
def localRank (c : Bool) : Bool ⊕ Fin 3 → Fin 3 → ℕ
  | .inl b, _ => if b = c then 1 else 3
  | .inr _, k => ![2, 0, 4] k

/-- The side labelling of a pattern through the sides of one pair of pants. -/
theorem side_eq (Q : PantsPattern P Γ) (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    Q.side f k = Sum.map (Q.curve f.1) (Prod.mk f.1) (localSide (Q.colour f.1) f.2 k) := by
  obtain ⟨p, b | j⟩ := f
  · rfl
  · simp only [side, localSide]
    split_ifs <;> rfl

/-- The vertex of a corner through the ports of one pair of pants. -/
theorem vert_eq (Q : PantsPattern P Γ) (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    Q.vert f k = Q.curve f.1 (localPort (Q.colour f.1) f.2 k) := by
  obtain ⟨p, b | j⟩ := f <;> rfl

/-- Only the hole triangles have a boundary curve as a side. -/
theorem isRight_of_localSide_eq_inl :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k j : Fin 3), localSide c t k = inl j →
      t.isRight = true := by
  decide

/-- Two sides of the triangles of a pair of pants with the same label, both of hole triangles or
both of the front and back triangles, are equal. -/
theorem localSide_injOn :
    ∀ (c : Bool) (t t' : Bool ⊕ Fin 3) (k k' : Fin 3), t.isRight = t'.isRight →
      localSide c t k = localSide c t' k' → (t, k) = (t', k') := by
  decide

/-- Every arc of a pair of pants is a side of two triangles. -/
theorem exists_ne_localSide_eq :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k : Fin 3) (x : Fin 3 × Bool), localSide c t k = inr x →
      ∃ (t' : Bool ⊕ Fin 3) (k' : Fin 3),
        (t', k') ≠ (t, k) ∧ localSide c t' k' = inr x := by
  decide

/-- Every arc and every boundary curve of a pair of pants is a side of a triangle. -/
theorem exists_localSide_eq :
    ∀ (c : Bool) (e : Fin 3 ⊕ Fin 3 × Bool), ∃ (t : Bool ⊕ Fin 3) (k : Fin 3),
      localSide c t k = e := by
  decide

/-- Two triangles of a pair of pants glued along an arc: the start of the arc in one is its end
in the other, at the same port. -/
theorem localPort_eq_of_localSide_eq :
    ∀ (c : Bool) (t t' : Bool ⊕ Fin 3) (k k' : Fin 3), (t, k) ≠ (t', k') →
      localSide c t k = localSide c t' k' → localPort c t k = localPort c t' (k' + 1) := by
  decide

/-- A boundary curve of a pair of pants starts and ends at its port. -/
theorem localPort_of_localSide_eq_inl :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k j : Fin 3), localSide c t k = inl j →
      localPort c t k = j ∧ localPort c t (k + 1) = j := by
  decide

/-- A corner of a triangle of a pair of pants is the start of the boundary curve, or of an arc
at whose end, in the other triangle along this arc, one corner less follows. -/
theorem localRank_spec :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k : Fin 3),
      (∃ j, localSide c t k = inl j) ∨
      ∃ (t' : Bool ⊕ Fin 3) (k' : Fin 3), (t, k) ≠ (t', k') ∧
        localSide c t k = localSide c t' k' ∧ localRank c t' (k' + 1) + 1 = localRank c t k := by
  decide

/-! ### The pairs of pants along the curves -/

variable (Q : PantsPattern P Γ)

/-- Two pairs of pants of the same colour do not share a curve, and the ports of a pair of pants
lie on different curves. -/
theorem curve_injective {p p' : P} {j j' : Fin 3} (hc : Q.colour p = Q.colour p')
    (h : Q.curve p j = Q.curve p' j') : p = p' ∧ j = j' := by
  have h1 := (Q.existsUnique (Q.curve p j) (Q.colour p)).unique (y₁ := (p, j)) (y₂ := (p', j'))
    ⟨rfl, rfl⟩ ⟨hc.symm, h.symm⟩
  exact Prod.mk.inj h1

/-- Every curve lies on a pair of pants of each colour. -/
theorem exists_curve_eq (c : Γ) (b : Bool) : ∃ (p : P) (j : Fin 3), Q.colour p = b ∧
    Q.curve p j = c := by
  obtain ⟨x, hx, -⟩ := Q.existsUnique c b
  exact ⟨x.1, x.2, hx⟩

/-! ### Every edge is a side twice -/

/-- The kind of a triangle: the hole triangles of the pairs of pants of the colour `false` and
the front and back triangles of the pairs of pants of the colour `true` are of one kind, the
other triangles of the other kind.  Two sides with the same label lie in triangles of different
kinds. -/
def kind (f : P × (Bool ⊕ Fin 3)) : Bool := xor (Q.colour f.1) f.2.isRight

variable {Q}

/-- A side that is a curve. -/
theorem side_eq_inl {f : P × (Bool ⊕ Fin 3)} {k j : Fin 3}
    (h : localSide (Q.colour f.1) f.2 k = inl j) : Q.side f k = inl (Q.curve f.1 j) := by
  rw [side_eq, h, Sum.map_inl]

/-- A side that is an arc. -/
theorem side_eq_inr {f : P × (Bool ⊕ Fin 3)} {k : Fin 3} {x : Fin 3 × Bool}
    (h : localSide (Q.colour f.1) f.2 k = inr x) : Q.side f k = inr (f.1, x) := by
  rw [side_eq, h, Sum.map_inr]

/-- Two sides with the same label are both curves, on the same curve, or both the same arc of
the same pair of pants. -/
theorem side_eq_side_iff {f f' : P × (Bool ⊕ Fin 3)} {k k' : Fin 3} :
    Q.side f k = Q.side f' k' ↔
      (∃ j j', localSide (Q.colour f.1) f.2 k = inl j ∧
        localSide (Q.colour f'.1) f'.2 k' = inl j' ∧ Q.curve f.1 j = Q.curve f'.1 j') ∨
      (f.1 = f'.1 ∧ ∃ x, localSide (Q.colour f.1) f.2 k = inr x ∧
        localSide (Q.colour f'.1) f'.2 k' = inr x) := by
  rw [side_eq, side_eq]
  rcases h : localSide (Q.colour f.1) f.2 k with j | x <;>
    rcases h' : localSide (Q.colour f'.1) f'.2 k' with j' | x' <;> simp
  exact fun _ => eq_comm

variable (Q)

/-- Two sides of triangles of the same kind with the same label are equal. -/
theorem side_injOn (a b : (P × (Bool ⊕ Fin 3)) × Fin 3) (hkind : Q.kind a.1 = Q.kind b.1)
    (h : Q.side a.1 a.2 = Q.side b.1 b.2) : a = b := by
  obtain ⟨⟨p, t⟩, k⟩ := a
  obtain ⟨⟨p', t'⟩, k'⟩ := b
  rcases side_eq_side_iff.1 h with ⟨j, j', h1, h2, h3⟩ | ⟨h1, z, h2, h3⟩
  · have ht := isRight_of_localSide_eq_inl _ _ _ _ h1
    have ht' := isRight_of_localSide_eq_inl _ _ _ _ h2
    simp only at ht ht' h1 h2 h3
    have hc : Q.colour p = Q.colour p' := by
      simpa [kind, ht, ht'] using hkind
    obtain ⟨rfl, rfl⟩ := Q.curve_injective hc h3
    have h4 := localSide_injOn _ t t' k k' (ht.trans ht'.symm) (h1.trans h2.symm)
    rw [Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    rfl
  · simp only at h1 h2 h3
    subst h1
    have ht : t.isRight = t'.isRight := by
      simpa [kind] using hkind
    have h4 := localSide_injOn _ t t' k k' ht (h2.trans h3.symm)
    rw [Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    rfl

/-- No edge is a side three times. -/
theorem sideLeTwo_side : SideLeTwo Q.side :=
  sideLeTwo_of_injOn Q.kind Q.side_injOn

/-- Every edge is a side of a triangle. -/
theorem side_surjective (e : Γ ⊕ P × Fin 3 × Bool) : ∃ f k, Q.side f k = e := by
  rcases e with c | ⟨p, x⟩
  · obtain ⟨p, j, -, rfl⟩ := Q.exists_curve_eq c true
    obtain ⟨t, k, h⟩ := exists_localSide_eq (Q.colour p) (inl j)
    exact ⟨(p, t), k, side_eq_inl h⟩
  · obtain ⟨t, k, h⟩ := exists_localSide_eq (Q.colour p) (inr x)
    exact ⟨(p, t), k, side_eq_inr h⟩

/-- Every side is glued to another side. -/
theorem exists_ne_side_eq (a : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    ∃ b : (P × (Bool ⊕ Fin 3)) × Fin 3, b ≠ a ∧ Q.side b.1 b.2 = Q.side a.1 a.2 := by
  obtain ⟨⟨p, t⟩, k⟩ := a
  rcases h : localSide (Q.colour p) t k with j | z
  · obtain ⟨p', j', hc, hj⟩ := Q.exists_curve_eq (Q.curve p j) (!Q.colour p)
    obtain ⟨t', k', h'⟩ := exists_localSide_eq (Q.colour p') (inl j')
    refine ⟨((p', t'), k'), ?_, ?_⟩
    · intro h0
      have h1 : p' = p := congrArg (fun b : (P × (Bool ⊕ Fin 3)) × Fin 3 => b.1.1) h0
      rw [h1] at hc
      simp at hc
    · rw [side_eq_inl (f := (p', t')) h', side_eq_inl (f := (p, t)) h]
      exact congrArg inl hj
  · obtain ⟨t', k', hne, h'⟩ := exists_ne_localSide_eq _ t k z h
    refine ⟨((p, t'), k'), ?_, ?_⟩
    · intro h0
      simp only [Prod.mk.injEq, true_and] at h0
      exact hne (Prod.ext h0.1 h0.2)
    · rw [side_eq_inr (f := (p, t')) h', side_eq_inr (f := (p, t)) h]

/-- No side of the pattern is a boundary side. -/
theorem not_isBoundarySide_side (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    ¬ IdealRealization.IsBoundarySide Q.side f k := by
  intro h
  obtain ⟨b, hne, hb⟩ := Q.exists_ne_side_eq (f, k)
  exact hne (h b hb)

/-! ### The vertices -/

variable {Q}

/-- Two glued corners lie on the same curve. -/
theorem vert_eq_of_cornerGlued {a b : (P × (Bool ⊕ Fin 3)) × Fin 3}
    (h : CornerGlued Q.side a b) : Q.vert a.1 a.2 = Q.vert b.1 b.2 := by
  obtain ⟨l, hl, hne, hs⟩ := (cornerGlued_iff Q.side a b).1 h
  obtain ⟨⟨p, t⟩, k⟩ := a
  obtain ⟨⟨p', t'⟩, k'⟩ := b
  simp only at hl hne hs
  subst hl
  rw [vert_eq, vert_eq]
  rcases side_eq_side_iff.1 hs with ⟨j, j', h1, h2, h3⟩ | ⟨h1, z, h2, h3⟩
  · simp only at h1 h2 h3 ⊢
    rw [(localPort_of_localSide_eq_inl _ t k j h1).1,
      (localPort_of_localSide_eq_inl _ t' l j' h2).2, h3]
  · simp only at h1 h2 h3 ⊢
    subst h1
    have hne' : (t, k) ≠ (t', l) := fun h0 => hne (by rw [Prod.mk.injEq] at h0; simp [h0])
    rw [localPort_eq_of_localSide_eq _ t t' k l hne' (h2.trans h3.symm)]

/-- Two corners glued through a chain of glued sides lie on the same curve. -/
theorem vert_eq_of_eqvGen {a b : (P × (Bool ⊕ Fin 3)) × Fin 3}
    (h : Relation.EqvGen (CornerGlued Q.side) a b) : Q.vert a.1 a.2 = Q.vert b.1 b.2 := by
  induction h with
  | rel a b hab => exact vert_eq_of_cornerGlued hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

variable (Q)

/-- Every corner of a triangle of a pair of pants is glued, inside the pair of pants, to a corner
at which a boundary curve starts. -/
theorem exists_eqvGen_cornerGlued_inl (p : P) (t : Bool ⊕ Fin 3) (k : Fin 3) :
    ∃ (t' : Bool ⊕ Fin 3) (k' j : Fin 3), localSide (Q.colour p) t' k' = inl j ∧
      Relation.EqvGen (CornerGlued Q.side) ((p, t), k) ((p, t'), k') := by
  obtain ⟨n, hn⟩ : ∃ n, localRank (Q.colour p) t k = n := ⟨_, rfl⟩
  induction n generalizing t k with
  | zero =>
    rcases localRank_spec (Q.colour p) t k with ⟨j, hj⟩ | ⟨t', k', -, -, h⟩
    · exact ⟨t, k, j, hj, Relation.EqvGen.refl _⟩
    · omega
  | succ n ih =>
    rcases localRank_spec (Q.colour p) t k with ⟨j, hj⟩ | ⟨t', k', hne, hs, h⟩
    · exact ⟨t, k, j, hj, Relation.EqvGen.refl _⟩
    · obtain ⟨t'', k'', j, hj, hrel⟩ := ih t' (k' + 1) (by omega)
      refine ⟨t'', k'', j, hj, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ?_) hrel⟩
      refine cornerGlued_of_side_eq Q.side ?_ fun h0 => hne ?_
      · rw [side_eq, side_eq, hs]
      · rw [Prod.mk.injEq] at h0 ⊢
        exact ⟨congrArg Prod.snd h0.1, h0.2⟩

/-- Every corner is in the class of a corner, in a pair of pants of the colour `true`, at which
the curve of the corner starts. -/
theorem exists_eqvGen_cornerGlued_true (a : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    ∃ (p : P) (t : Bool ⊕ Fin 3) (k j : Fin 3), Q.colour p = true ∧
      localSide true t k = inl j ∧ Q.curve p j = Q.vert a.1 a.2 ∧
      Relation.EqvGen (CornerGlued Q.side) a ((p, t), k) := by
  obtain ⟨⟨p, t⟩, k⟩ := a
  obtain ⟨t', k', j, hj, hrel⟩ := Q.exists_eqvGen_cornerGlued_inl p t k
  -- the curve of the corner is the one that starts at the corner reached
  have hv : Q.vert (p, t) k = Q.curve p j := by
    rw [vert_eq_of_eqvGen hrel, vert_eq]
    simp only
    rw [(localPort_of_localSide_eq_inl _ t' k' j hj).1]
  rcases hc : Q.colour p with _ | _
  · -- cross the curve into the pair of pants of the other colour
    obtain ⟨p', j', hc', hj'⟩ := Q.exists_curve_eq (Q.curve p j) true
    obtain ⟨u, l, hu⟩ := exists_localSide_eq true (inl j')
    obtain ⟨u', l', j'', hj'', hrel'⟩ := Q.exists_eqvGen_cornerGlued_inl p' u (l + 1)
    rw [hc'] at hj''
    have hstep : CornerGlued Q.side ((p, t'), k') ((p', u), l + 1) := by
      refine cornerGlued_of_side_eq Q.side ?_ fun h0 => ?_
      · rw [side_eq_inl (f := (p, t')) hj, side_eq_inl (f := (p', u)) (by rw [hc']; exact hu),
          hj']
      · have h1 : p = p' := congrArg (fun b : (P × (Bool ⊕ Fin 3)) × Fin 3 => b.1.1) h0
        rw [h1, hc'] at hc
        simp at hc
    have hrel2 := Relation.EqvGen.trans _ _ _ hrel
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep) hrel')
    refine ⟨p', u', l', j'', hc', hj'', ?_, hrel2⟩
    rw [vert_eq_of_eqvGen hrel2, vert_eq]
    simp only
    rw [hc', (localPort_of_localSide_eq_inl _ u' l' j'' hj'').1]
  · rw [hc] at hj
    exact ⟨p, t', k', j, hc, hj, hv.symm, hrel⟩

/-- **The vertices of a pants pattern.**  The corners of the pattern are glued to one another
exactly when they lie at the puncture of the same curve: the ideal vertices of the pattern are
the curves. -/
theorem eqvGen_cornerGlued_iff (c c' : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    Relation.EqvGen (CornerGlued Q.side) c c' ↔ Q.vert c.1 c.2 = Q.vert c'.1 c'.2 := by
  refine ⟨vert_eq_of_eqvGen, fun h => ?_⟩
  obtain ⟨p, t, k, j, hp, ht, hj, hrel⟩ := Q.exists_eqvGen_cornerGlued_true c
  obtain ⟨p', t', k', j', hp', ht', hj', hrel'⟩ := Q.exists_eqvGen_cornerGlued_true c'
  rw [← h, ← hj] at hj'
  obtain ⟨rfl, rfl⟩ := Q.curve_injective (hp'.trans hp.symm) hj'
  have h1 := localSide_injOn true t t' k k'
    ((isRight_of_localSide_eq_inl _ _ _ _ ht).trans
      (isRight_of_localSide_eq_inl _ _ _ _ ht').symm) (ht.trans ht'.symm)
  rw [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact Relation.EqvGen.trans _ _ _ hrel (Relation.EqvGen.symm _ _ hrel')

/-- **The number of vertices of a pants pattern**: one on each curve. -/
theorem card_quot_cornerGlued_side : Nat.card (Quot (CornerGlued Q.side)) = Nat.card Γ := by
  refine card_quot_eq_of_forall (r := CornerGlued Q.side) (fun a => Q.vert a.1 a.2)
    (fun a b h => vert_eq_of_cornerGlued h) (fun c => ?_)
    (fun a b h => (Q.eqvGen_cornerGlued_iff a b).2 h)
  obtain ⟨p, j, -, rfl⟩ := Q.exists_curve_eq c true
  obtain ⟨t, k, h⟩ := exists_localSide_eq (Q.colour p) (inl j)
  refine ⟨((p, t), k), ?_⟩
  simp only
  rw [vert_eq]
  simp only
  rw [(localPort_of_localSide_eq_inl _ t k j h).1]

end PantsPattern

end Surface

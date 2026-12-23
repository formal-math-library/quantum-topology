/-
The edges of the glued complex of a closed braid.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Vertices

/-!
# The edges of the glued complex of a closed braid

An edge of the complex is the edge between the two points of a crossing, an edge of the diagram,
an edge from a pole to the point of a crossing on the side of that pole, an edge from a pole to
the other point seen from one end, or the edge of the poles in a face of the diagram.  Between two
neighbouring slots a face starts after each crossing of the two strands; there is one outer and
one central face.

## Main definitions

* `QuantumHyperbolic.BraidComplex.EdgeLabel`: these five kinds of edges.
* `QuantumHyperbolic.BraidComplex.regionAt`: the face of a strip at a crossing.
* `QuantumHyperbolic.BraidComplex.edgeLabel`: the kind of an edge of a tetrahedron.

## Main results

* `QuantumHyperbolic.BraidComplex.edge_eq_iff`: edges are glued exactly when they have one label.
-/

noncomputable section

open TuraevViro
open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The pair of places of an opposite pair of edges and of whether the place `0` is in it. -/
def pairEdge (p : Fin 3 × Bool) : TetEdge :=
  ⟨![bif p.2 then {0, 1} else {2, 3}, bif p.2 then {0, 3} else {1, 2},
      bif p.2 then {0, 2} else {1, 3}] p.1, by revert p; decide⟩

/-- The six edges of a tetrahedron, by opposite pairs. -/
def edgePair : TetEdge ≃ Fin 3 × Bool where
  toFun s :=
    (if s.1 = {0, 1} ∨ s.1 = {2, 3} then 0 else if s.1 = {0, 3} ∨ s.1 = {1, 2} then 1 else 2,
    decide (0 ∈ s.1))
  invFun := pairEdge
  left_inv := by decide
  right_inv := by decide

/-- The pair of a pole, upper for `true`, and one of the last two places. -/
def polePair (z l : Bool) : Fin 3 × Bool := (bif z == l then 1 else 2, z)

/-- The kinds of edges of the glued complex. -/
inductive EdgeLabel : Type where
  /-- The edge between the two points of a crossing. -/
  | crossing (c : Fin w.length)
  /-- An edge of the diagram. -/
  | edge (e : Edge w)
  /-- From a pole, upper for `true`, to the point of a crossing on its side. -/
  | poleCrossing (upper : Bool) (c : Fin w.length)
  /-- From a pole to the point on the other side, at an end. -/
  | poleEnd (h : End w)
  /-- The poles, in the face which starts after a crossing between its two slots. -/
  | region (c : Fin w.length)
  /-- The poles, in the outer face. -/
  | outer
  /-- The poles, in the central face. -/
  | centre

/-- A crossing at which a face of the strip `K` starts. -/
def Starts (K : ℕ) (c : Fin w.length) : Prop := gen w c + 1 = K

/-- The last crossing at or before `c` at which a face of the strip starts. -/
def IsStart (K : ℕ) (c s : Fin w.length) : Prop :=
  Starts w K s ∧ ∃ k, later w s k = c ∧ ∀ j, 0 < j → j ≤ k → ¬ Starts w K (later w s j)

/-- The face of a strip at a crossing, or just after it. -/
def regionAt (K : ℕ) (c : Fin w.length) : EdgeLabel w :=
  if K = 0 then .outer else if n ≤ K then .centre
    else .region (if h : ∃ s, IsStart w K c s then h.choose else c)

/-- Shifts by one number are injective. -/
theorem eq_of_later_eq {a b : Fin w.length} {k : ℕ} (h : later w a k = later w b k) : a = b := by
  have h' : Nat.ModEq w.length (a.val + k) (b.val + k) := congrArg Fin.val h
  have h'' := Nat.ModEq.add_right_cancel' _ h'
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'')

/-- There is at most one last start. -/
theorem isStart_unique {K : ℕ} {c s s' : Fin w.length} (hs : IsStart w K c s)
    (hs' : IsStart w K c s') : s = s' := by
  obtain ⟨h, k, hk, hno⟩ := hs
  obtain ⟨h', k', hk', hno'⟩ := hs'
  wlog hle : k ≤ k' generalizing s s' k k'
  · exact (this h' k' hk' hno' h k hk hno (le_of_not_ge hle)).symm
  rw [← Nat.sub_add_cancel hle, ← later_later, ← hk] at hk'
  have e := eq_of_later_eq w hk'
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simpa using e.symm
  · exact absurd (e ▸ h) (hno' (k' - k) (by omega) (by omega))

/-- There is a last start if there is one. -/
theorem exists_isStart {K : ℕ} {s₀ : Fin w.length} (h₀ : Starts w K s₀) (c : Fin w.length) :
    ∃ s, IsStart w K c s := by
  have hex : ∃ k, ∃ s, Starts w K s ∧ later w s k = c :=
    ⟨c.val + w.length - s₀.val, s₀, h₀, Fin.ext (by
      show (s₀.val + (c.val + w.length - s₀.val)) % w.length = c.val
      rw [Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt])⟩
  obtain ⟨s, hs, hk⟩ := Nat.find_spec hex
  refine ⟨s, hs, _, hk, fun j hj hle hjs => ?_⟩
  refine Nat.find_min hex (show Nat.find hex - j < Nat.find hex by omega) ⟨_, hjs, ?_⟩
  rw [later_later, Nat.add_sub_cancel' hle, hk]

/-- The face of a crossing at which one starts. -/
theorem regionAt_of_starts {K : ℕ} (h0 : K ≠ 0) (hn : K < n) {c : Fin w.length}
    (hc : Starts w K c) : regionAt w K c = .region c := by
  have hs : IsStart w K c c :=
    ⟨hc, 0, later_zero w c, fun j hj hj' => absurd hj' (not_le.2 hj)⟩
  have h : ∃ s, IsStart w K c s := ⟨c, hs⟩
  rw [regionAt, if_neg h0, if_neg (not_le.2 hn), dif_pos h, isStart_unique w h.choose_spec hs]

/-- The face is the same where none starts in between. -/
theorem regionAt_later {K : ℕ} (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {c : Fin w.length}
    {d : ℕ} (h : ∀ j, 0 < j → j ≤ d → ¬ Starts w K (later w c j)) :
    regionAt w K (later w c d) = regionAt w K c := by
  by_cases h0 : K = 0
  · simp [regionAt, h0]
  by_cases hn : n ≤ K
  · simp [regionAt, h0, hn]
  obtain ⟨s₀, hs₀⟩ := hgen (K - 1) (by omega)
  have hs₀' : Starts w K s₀ := by simp only [Starts]; omega
  have he := exists_isStart w hs₀' c
  have he' := exists_isStart w hs₀' (later w c d)
  rw [regionAt, regionAt, if_neg h0, if_neg h0, if_neg hn, if_neg hn, dif_pos he, dif_pos he']
  obtain ⟨hs, k, hk, hno⟩ := he.choose_spec
  refine congrArg _ (isStart_unique w he'.choose_spec ⟨hs, k + d, ?_, fun j hj hle => ?_⟩)
  · rw [← later_later, hk]
  · rcases le_or_gt j k with hjk | hjk
    · exact hno j hj hjk
    · rw [← Nat.add_sub_cancel' hjk.le, ← later_later, hk]
      exact h _ (by omega) (by omega)

/-- The crossing before. -/
def prev (c : Fin w.length) : Fin w.length := later w c (w.length - 1)

/-- Between the ends of an edge no face starts in the two strips beside it. -/
theorem not_starts_of_lt {e : Edge w} {K : ℕ} (s : Bool)
    (hK : K = slot w (source w e) + s.toNat) {j : ℕ} (hj : 0 < j) (hlt : j < offset w e) :
    ¬ Starts w K (later w e.1 j) := fun h => by
  refine not_meetsSlot_of_lt w e hj hlt ?_
  cases s <;> simp [Starts, hK] at h
  · exact Or.inr h
  · exact Or.inl h

/-- The end of an edge tetrahedron or corner at one of the last two places. -/
def endAt : Tet w → Bool → End w
  | .inl k, l => cornerEnd w k l
  | .inr (e, _), l => bif l == reversed w e then source w e else target w e

/-- The strip in which a corner lies. -/
def cornerStrip (k : Fin w.length × Bool × Bool) : ℕ :=
  bif k.2.1 then gen w k.1 + 2 * k.2.2.toNat else gen w k.1 + 1

/-- The face of a tetrahedron. -/
def regionLabel : Tet w → EdgeLabel w
  | .inl k => regionAt w (cornerStrip w k)
      (bif !k.2.1 && !k.2.2 then prev w k.1 else k.1)
  | .inr (e, s) => regionAt w (slot w (source w e) + s.toNat) e.1

/-- The kind of the edge from a pole to the point of an end. -/
def poleLabel (z : Bool) (h : End w) : EdgeLabel w :=
  bif z == isOver w h then .poleCrossing z h.1 else .poleEnd h

/-- The kind of the edge between the last two vertices. -/
def spanLabel : Tet w → EdgeLabel w
  | .inl k => .crossing k.1
  | .inr (e, _) => .edge e

/-- The kind of an edge of a tetrahedron, by pairs. -/
def pairLabel (t : Tet w) (p : Fin 3 × Bool) : EdgeLabel w :=
  if p.1 = 0 then bif p.2 then regionLabel w t else spanLabel w t
  else poleLabel w p.2 (endAt w t ((p.1 == 1) == p.2))

/-- The kind of an edge of a tetrahedron. -/
def edgeLabel (t : Tet w) (s : TetEdge) : EdgeLabel w := pairLabel w t (edgePair s)

/-- The pairs with a pole and a point. -/
theorem pairLabel_polePair (t : Tet w) (z l : Bool) :
    pairLabel w t (polePair z l) = poleLabel w z (endAt w t l) := by
  cases z <;> cases l <;> simp [pairLabel, polePair]

/-- The ends of a corner are at its crossing. -/
theorem cornerEnd_fst (k : Fin w.length × Bool × Bool) (o : Bool) :
    (cornerEnd w k o).1 = k.1 := by
  cases o <;> cases hb : k.2.1 <;> simp [cornerEnd, hb]

/-- Every pair is the poles, the last two places or a pole and a point. -/
theorem exists_eq_polePair (p : Fin 3 × Bool) :
    p = (0, true) ∨ p = (0, false) ∨ ∃ z l, p = polePair z l := by
  revert p; decide

/-- A corner is that of its ends. -/
theorem cornerOf_cornerEnd (k : Fin w.length × Bool × Bool) (o : Bool) :
    cornerOf w (cornerEnd w k o) k.2.1 = k := by
  obtain ⟨c, b, v⟩ := k
  cases b <;> simp [cornerOf, cornerEnd]

/-- Kinds of edges are kept by gluing. -/
theorem pairLabel_eq_of_step (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (f : Face w)
    {p p' : Fin 3 × Bool} (hp : (side w (f, false)).2 ∉ (pairEdge p).1)
    (himage : (pairEdge p').1 = (pairEdge p).1.image (perm w f)) :
    pairLabel w (side w (f, true)).1 p' = pairLabel w (side w (f, false)).1 p := by
  rcases f with h | ⟨h, i⟩ | ⟨e, u⟩
  · have hperm : perm w (Face.atCrossing h) = 1 := Equiv.swap_self _
    rw [hperm, Equiv.Perm.coe_one, Finset.image_id] at himage
    obtain rfl : p' = p := edgePair.symm.injective (Subtype.ext himage)
    have h0 := cornerEnd_self w h false
    have h1 := cornerEnd_self w h true
    obtain ⟨c, l, j⟩ := h
    revert hp
    cases ho : isOver w (c, l, j) <;> obtain ⟨k, z⟩ := p' <;> fin_cases k <;> cases z <;>
      simp [side, toSide, pairLabel, pairEdge, spanLabel, poleLabel, endAt, ho,
        isOver_cornerEnd, cornerEnd_fst] <;>
      rw [ho] at h0 h1 <;> simp_all
  · have hh := end_edgeAt w h
    have hc := cornerEnd_self w h (i == h.2.2)
    have hregion : regionLabel w (.inr (edgeAt w h, i)) =
        regionLabel w (.inl (cornerOf w h (i == h.2.2))) := by
      obtain ⟨c, l, j⟩ := h
      set e := edgeAt w (c, l, j)
      have hslot : slot w (source w e) = slot w (c, l, j) := by
        cases l <;> simp only [cond_true, cond_false] at hh
        · rw [← slot_target, hh]
        · rw [hh]
      have hK : cornerStrip w (cornerOf w (c, l, j) (i == j)) =
          slot w (source w e) + i.toNat := by
        rw [hslot]
        cases i <;> cases j <;> simp [cornerStrip, cornerOf, slot]
      show regionAt w _ e.1 = regionAt w (cornerStrip w (cornerOf w (c, l, j) (i == j))) _
      rw [hK]
      cases l <;> simp only [cond_true, cond_false] at hh
      · have hc' : later w e.1 (offset w e) = c := congrArg Prod.fst hh
        have hprev : prev w c = later w e.1 (offset w e - 1) := by
          have := one_le_offset w e
          rw [prev, ← hc', later_later,
            show offset w e + (w.length - 1) = offset w e - 1 + w.length by
              have := e.1.pos; omega, later_add_length]
        have hlast : regionAt w (slot w (source w e) + i.toNat) (prev w c) =
            regionAt w (slot w (source w e) + i.toNat) e.1 := by
          rw [hprev]
          exact regionAt_later w hgen fun j hj hle =>
            not_starts_of_lt w i rfl hj (by have := one_le_offset w e; omega)
        cases hb : (i == j)
        · simpa [cornerOf, hb] using hlast.symm
        · have hno : ¬ Starts w (slot w (source w e) + i.toNat) c := by
            rw [hslot]
            cases i <;> cases j <;> simp [slot, Starts] at hb ⊢
          have h1 : later w (prev w c) 1 = c := by
            rw [prev, later_later, Nat.sub_add_cancel c.pos, later_length]
          have hcc : regionAt w (slot w (source w e) + i.toNat) c =
              regionAt w (slot w (source w e) + i.toNat) (prev w c) := by
            conv_lhs => rw [← h1]
            exact regionAt_later w hgen fun k hk hle => by
              obtain rfl : k = 1 := by omega
              rwa [h1]
          simpa [cornerOf, hb] using (hcc.trans hlast).symm
      · have hc' : e.1 = c := congrArg Prod.fst hh
        cases hb : (i == j) <;> simp [cornerOf, hc']
    have huniq : ∀ q : Fin 3 × Bool,
        (pairEdge q).1 = (pairEdge p).1.image (perm w (Face.atPoles h i)) → p' = q := fun q hq =>
      edgePair.symm.injective (Subtype.ext (himage.trans hq.symm))
    rcases exists_eq_polePair p with rfl | rfl | ⟨z, l, rfl⟩
    · obtain rfl : p' = (0, true) := huniq _ (by
        cases ho : isOver w h <;> cases hl : h.2.1 <;> cases hr : reversed w (edgeAt w h) <;>
          simp [side, perm, toSide, ho, hl, hr, pairEdge] <;> decide)
      exact hregion
    · exfalso
      cases ho : isOver w h <;> simp [side, toSide, ho, pairEdge] at hp
    · obtain rfl : l = isOver w h := by
        cases ho : isOver w h <;> cases z <;> cases l <;>
          simp [side, toSide, ho, pairEdge, polePair] at hp ⊢
      obtain rfl : p' = polePair z (h.2.1 == reversed w (edgeAt w h)) := huniq _ (by
        cases ho : isOver w h <;> cases hl : h.2.1 <;> cases hr : reversed w (edgeAt w h) <;>
          cases z <;> simp [side, perm, toSide, ho, hl, hr, pairEdge, polePair] <;> decide)
      show pairLabel w (.inr (edgeAt w h, i)) _ =
        pairLabel w (.inl (cornerOf w h (i == h.2.2))) _
      rw [pairLabel_polePair, pairLabel_polePair]
      simp only [endAt]
      rw [show cornerEnd w (cornerOf w h (i == h.2.2)) (isOver w h) = h from hc]
      refine congrArg _ ?_
      cases hl : h.2.1 <;> cases hr : reversed w (edgeAt w h) <;> simp_all
  · have hperm : perm w (Face.atEdge e u) = 1 := Equiv.swap_self _
    rw [hperm, Equiv.Perm.coe_one, Finset.image_id] at himage
    obtain rfl : p' = p := edgePair.symm.injective (Subtype.ext himage)
    revert hp
    obtain ⟨k, z⟩ := p'
    cases u <;> fin_cases k <;> cases z <;>
      simp [side, toSide, pairLabel, pairEdge, spanLabel, endAt]

variable {M : Type*} [TopologicalSpace M]
  (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ M)

/-- The edge of the complex on a pair of a tetrahedron. -/
def edgeAtPair (t : Tet w) (p : Fin 3 × Bool) : (tri w φ).Edge := (tri w φ).edge t (pairEdge p)

/-- The label is constant on edges of the glued complex. -/
theorem edgeLabel_eq_of_edge_eq (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {t t' : Tet w}
    {s s' : TetEdge} (h : (tri w φ).edge t s = (tri w φ).edge t' s') :
    edgeLabel w t s = edgeLabel w t' s' := by
  refine QuotInvariant.apply_eq_of_mk_eq (f := fun x : Tet w × TetEdge => edgeLabel w x.1 x.2) ?_ h
  rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, h1, h2, h3, h4⟩
  obtain ⟨p, rfl⟩ : ∃ p, pairEdge p = s := ⟨edgePair s, edgePair.left_inv s⟩
  obtain ⟨p', rfl⟩ : ∃ p, pairEdge p = s' := ⟨edgePair s', edgePair.left_inv s'⟩
  dsimp only at h1 h3
  subst h1; subst h3
  have e : ∀ p, edgePair (pairEdge p) = p := edgePair.right_inv
  simp only [edgeLabel, e]
  exact (pairLabel_eq_of_step w hgen f h2 h4).symm

/-- A pair off the missing place goes to the pair of its image. -/
theorem edgeAtPair_eq_of_side (f : Face w) {p p' : Fin 3 × Bool}
    (hp : (side w (f, false)).2 ∉ (pairEdge p).1)
    (himage : (pairEdge p').1 = (pairEdge p).1.image (perm w f)) :
    edgeAtPair w φ (side w (f, false)).1 p = edgeAtPair w φ (side w (f, true)).1 p' :=
  Quot.sound ⟨f, rfl, hp, rfl, himage⟩

/-- The edge from a pole to the point of an end. -/
def poleEdge (z : Bool) (h : End w) : (tri w φ).Edge :=
  edgeAtPair w φ (.inr (edgeAt w h, false))
    (polePair z (h.2.1 == reversed w (edgeAt w h)))

/-- The edges from the poles are the same on the two sides of an edge. -/
theorem edgeAtPair_pole_edge (e : Edge w) (z l s : Bool) :
    edgeAtPair w φ (.inr (e, s)) (polePair z l) =
      edgeAtPair w φ (.inr (e, false)) (polePair z l) := by
  cases s
  · rfl
  refine (edgeAtPair_eq_of_side w φ (.atEdge e z) ?_ ?_).symm <;>
    cases z <;> cases l <;> simp [side, toSide, perm, pairEdge, polePair]

/-- The edge from a pole to the point of an end, in the corners there. -/
theorem edgeAtPair_pole_cornerOf (h : End w) (b z : Bool) :
    edgeAtPair w φ (.inl (cornerOf w h b)) (polePair z (isOver w h)) = poleEdge w φ z h := by
  refine Eq.trans ?_ (edgeAtPair_pole_edge w φ _ _ _ (b == h.2.2))
  have hb : ((b == h.2.2) == h.2.2) = b := by cases b <;> cases h.2.2 <;> rfl
  conv_lhs => rw [← hb]
  refine edgeAtPair_eq_of_side w φ (.atPoles h (b == h.2.2)) ?_ ?_ <;>
    cases ho : isOver w h <;> cases hl : h.2.1 <;>
    cases hr : reversed w (edgeAt w h) <;> cases z <;>
    simp [side, toSide, perm, pairEdge, polePair, ho, hl, hr] <;>
    decide

/-- The edges from a pole to the point on its side at a crossing are one. -/
theorem edgeAtPair_pole_crossing (k : Fin w.length × Bool × Bool) (z : Bool) :
    edgeAtPair w φ (.inl k) (polePair z z) =
      edgeAtPair w φ (.inl (k.1, false, false)) (polePair z z) := by
  obtain ⟨c, b, v⟩ := k
  have key : ∀ l i, edgeAtPair w φ (.inl (c, false, l)) (polePair z z) =
      edgeAtPair w φ (.inl (c, true, i)) (polePair z z) := fun l i => by
    by_cases ho : isOver w (c, l, i) = z
    · have h0 := edgeAtPair_pole_cornerOf w φ (c, l, i) false z
      have h1 := edgeAtPair_pole_cornerOf w φ (c, l, i) true z
      rw [ho] at h0 h1
      exact h0.trans h1.symm
    · refine edgeAtPair_eq_of_side w φ (.atCrossing (c, l, i)) ?_ ?_ <;>
        cases z <;> simp_all [side, toSide, perm, pairEdge, polePair]
  cases b
  · exact (key v false).trans (key false false).symm
  · exact (key false v).symm

/-- The edge of the poles in a corner at an end is that in the tetrahedron beside it. -/
theorem edgeAtPair_poles_corner (h : End w) (i : Bool) :
    edgeAtPair w φ (.inl (cornerOf w h (i == h.2.2))) (0, true) =
      edgeAtPair w φ (.inr (edgeAt w h, i)) (0, true) := by
  refine edgeAtPair_eq_of_side w φ (.atPoles h i) ?_ ?_ <;>
    cases ho : isOver w h <;> cases hl : h.2.1 <;>
    cases hr : reversed w (edgeAt w h) <;>
    simp [side, toSide, perm, pairEdge, ho, hl, hr] <;>
    decide

/-- Seen from its first end, the edge of the poles beside an edge. -/
theorem edgeAtPair_poles_edge (e : Edge w) (s : Bool) :
    edgeAtPair w φ (.inr (e, s)) (0, true) =
      edgeAtPair w φ (.inl (cornerOf w (source w e) (s == e.2))) (0, true) :=
  (edgeAtPair_poles_corner w φ (source w e) s).symm

/-- The strip of the corner at an end on a side. -/
theorem cornerStrip_cornerOf (h : End w) (i : Bool) :
    cornerStrip w (cornerOf w h (i == h.2.2)) = slot w h + i.toNat := by
  obtain ⟨c, l, j⟩ := h
  cases i <;> cases j <;> simp [cornerStrip, cornerOf, slot]

/-- A corner is behind the edge which arrives there, unless it is between two leaving ends. -/
theorem exists_arriving (k : Fin w.length × Bool × Bool) (hk : ¬(k.2.1 = false ∧ k.2.2 = true)) :
    ∃ h : End w, ∃ i, h.2.1 = false ∧ h.1 = k.1 ∧ cornerOf w h (i == h.2.2) = k := by
  obtain ⟨c, b, v⟩ := k
  cases b <;> cases v
  · exact ⟨(c, false, false), true, rfl, rfl, rfl⟩
  · exact absurd ⟨rfl, rfl⟩ hk
  · exact ⟨(c, false, false), false, rfl, rfl, rfl⟩
  · exact ⟨(c, false, true), true, rfl, rfl, rfl⟩

/-- The corners in a face which starts after a crossing are one edge with the corner there. -/
theorem edgeAtPair_poles_start {K : ℕ} {s : Fin w.length} (hs : Starts w K s) :
    ∀ m (k : Fin w.length × Bool × Bool), cornerStrip w k = K →
      ¬(k.2.1 = false ∧ k.2.2 = true) → 0 < m → later w s m = k.1 →
      (∀ j, 0 < j → j < m → ¬ Starts w K (later w s j)) →
      edgeAtPair w φ (.inl k) (0, true) = edgeAtPair w φ (.inl (s, false, true)) (0, true) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hK hk hm hpos hno
    obtain ⟨h, i, hl, hc, rfl⟩ := exists_arriving w k hk
    set e := edgeAt w h
    have he : target w e = h := by simpa [hl] using end_edgeAt w h
    rw [cornerStrip_cornerOf, ← he, slot_target] at hK
    rw [edgeAtPair_poles_corner, edgeAtPair_poles_edge]
    have ho := one_le_offset w e
    have hend : later w e.1 (offset w e) = later w s m := by
      rw [hpos, ← target_fst, he]; rfl
    have hle : offset w e ≤ m := by
      by_contra hlt
      refine not_starts_of_lt w (e := e) (j := offset w e - m) i hK.symm (by omega) (by omega) ?_
      rw [eq_of_later_eq w (a := later w e.1 (offset w e - m)) (k := m) (b := s) (by
        rw [later_later, Nat.sub_add_cancel (by omega), hend])]
      exact hs
    have hsrc : e.1 = later w s (m - offset w e) :=
      eq_of_later_eq w (k := offset w e) (by rw [hend, later_later, Nat.sub_add_cancel hle])
    have hK' : cornerStrip w (cornerOf w (source w e) (i == e.2)) = K := by
      rw [← hK]; exact cornerStrip_cornerOf w (source w e) i
    rcases eq_or_lt_of_le hle with hom | hom
    · have hes : e.1 = s := by rw [hsrc, hom, Nat.sub_self, later_zero]
      congr 2
      simp only [Starts] at hs
      rw [← hK'] at hs
      cases hb : (i == e.2) <;> rw [hb] at hs
      · exact Prod.ext hes rfl
      · cases h2 : e.2 <;> simp [cornerOf, source, hes, cornerStrip, h2] at hs
    · refine ih (m - offset w e) (by omega) _ hK' (fun ⟨hb, _⟩ => ?_) (by omega) hsrc.symm
        fun j hj hlt => hno j hj (by omega)
      refine hno (m - offset w e) (by omega) (by omega) ?_
      rw [← hsrc, ← hK', cornerStrip, hb]
      rfl

/-- The corners on the outer side of the first slot are one edge. -/
theorem edgeAtPair_outer {c c' : Fin w.length} (hc : gen w c = 0) (hc' : gen w c' = 0) :
    edgeAtPair w φ (.inl (c, true, false)) (0, true) =
      edgeAtPair w φ (.inl (c', true, false)) (0, true) := by
  refine (meetsSlot_induction w (Or.inl hc) (Or.inl hc') (P := fun x =>
    edgeAtPair w φ (.inl (c, true, false)) (0, true) =
      edgeAtPair w φ (.inl (x, true, false)) (0, true)) rfl fun e he h => h.trans ?_)
  have h1 : e.2 = false := by
    cases h2 : e.2 <;> simp [slot, source, h2] at he ⊢
  have h3 : (target w e).2.2 = false := by
    have := slot_target w e
    rw [he] at this
    cases h4 : (target w e).2.2 <;> simp [slot, h4] at this ⊢
  have hs := edgeAtPair_poles_edge w φ e false
  have ht := edgeAtPair_poles_corner w φ (target w e) false
  rw [edgeAt_target] at ht
  simp [cornerOf, source, h1] at hs
  simp [cornerOf, h3] at ht
  exact hs.symm.trans ht.symm

/-- The corners on the inner side of the last slot are one edge. -/
theorem edgeAtPair_centre {c c' : Fin w.length} (hc : gen w c + 2 = n) (hc' : gen w c' + 2 = n) :
    edgeAtPair w φ (.inl (c, true, true)) (0, true) =
      edgeAtPair w φ (.inl (c', true, true)) (0, true) := by
  refine (meetsSlot_induction w (K := gen w c + 1) (Or.inr rfl) (Or.inr (by omega)) (P := fun x =>
    edgeAtPair w φ (.inl (c, true, true)) (0, true) =
      edgeAtPair w φ (.inl (x, true, true)) (0, true)) rfl fun e he h => h.trans ?_)
  have hlt : ∀ x : Fin w.length, gen w x + 1 < n := gen_succ_lt
  have h1 : e.2 = true := by
    have := hlt e.1
    cases h2 : e.2 <;> simp [slot, source, h2] at he ⊢
    omega
  have h3 : (target w e).2.2 = true := by
    have := slot_target w e
    rw [he] at this
    have := hlt (target w e).1
    cases h4 : (target w e).2.2 <;> simp [slot, h4] at *
    omega
  have hs := edgeAtPair_poles_edge w φ e true
  have ht := edgeAtPair_poles_corner w φ (target w e) true
  rw [edgeAt_target] at ht
  simp [cornerOf, source, h1] at hs
  simp [cornerOf, h3] at ht
  exact hs.symm.trans ht.symm

/-- Corners with one face are one edge between the poles. -/
theorem edgeAtPair_poles_region (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)
    {k k' : Fin w.length × Bool × Bool} (h : regionLabel w (.inl k) = regionLabel w (.inl k')) :
    edgeAtPair w φ (.inl k) (0, true) = edgeAtPair w φ (.inl k') (0, true) := by
  have hlt : ∀ x : Fin w.length, gen w x + 1 < n := gen_succ_lt
  have zero : ∀ k : Fin w.length × Bool × Bool, cornerStrip w k = 0 →
      k.2 = (true, false) ∧ gen w k.1 = 0 := by
    rintro ⟨c, b, v⟩ hk
    cases b <;> cases v <;> simp [cornerStrip] at hk ⊢
    exact hk
  have top : ∀ k : Fin w.length × Bool × Bool, n ≤ cornerStrip w k →
      k.2 = (true, true) ∧ gen w k.1 + 2 = n := by
    rintro ⟨c, b, v⟩ hk
    have := hlt c
    cases b <;> cases v <;> simp [cornerStrip] at hk ⊢ <;> omega
  have mid : ∀ k : Fin w.length × Bool × Bool, cornerStrip w k ≠ 0 → cornerStrip w k < n →
      ∃ s, regionLabel w (.inl k) = .region s ∧
        edgeAtPair w φ (.inl k) (0, true) = edgeAtPair w φ (.inl (s, false, true)) (0, true) := by
    intro k h0 hn
    by_cases hk : k.2.1 = false ∧ k.2.2 = true
    · obtain ⟨c, b, v⟩ := k
      obtain ⟨rfl, rfl⟩ : b = false ∧ v = true := hk
      refine ⟨c, ?_, rfl⟩
      simp only [regionLabel, Bool.not_false, Bool.not_true, Bool.and_false, cond_false]
      exact regionAt_of_starts w h0 hn rfl
    set K := cornerStrip w k with hKdef
    obtain ⟨s₀, hs₀⟩ := hgen (K - 1) (by omega)
    set p := prev w k.1
    have he := exists_isStart w (K := K) (s₀ := s₀) (by simp only [Starts]; omega) p
    obtain ⟨hs, m, hm, hno⟩ := he.choose_spec
    refine ⟨he.choose, ?_, edgeAtPair_poles_start w φ hs (m + 1) k hKdef.symm hk (by omega) ?_
      fun j hj hlt => hno j hj (by omega)⟩
    · have hp : regionAt w K p = .region he.choose := by
        rw [regionAt, if_neg h0, if_neg (not_le.2 hn), dif_pos he]
      have h1 : later w p 1 = k.1 := by
        rw [show p = later w k.1 (w.length - 1) from rfl, later_later,
          Nat.sub_add_cancel k.1.pos, later_length]
      show regionAt w K _ = _
      by_cases hb : k.2.1 = false ∧ k.2.2 = false
      · simp [hb.1, hb.2]; exact hp
      · have hb' : k.2.1 = true := by
          cases h2 : k.2.1 <;> cases h3 : k.2.2 <;> simp_all
        simp only [hb', Bool.not_true, Bool.false_and, cond_false]
        rw [← hp]
        conv_lhs => rw [← h1]
        refine regionAt_later w hgen fun j hj hle => ?_
        obtain rfl : j = 1 := by omega
        rw [h1, Starts, hKdef, cornerStrip, hb']
        cases k.2.2 <;> simp
    · rw [← later_later, hm, show p = later w k.1 (w.length - 1) from rfl, later_later,
        Nat.sub_add_cancel k.1.pos, later_length]
  have cases3 : ∀ k : Fin w.length × Bool × Bool,
      cornerStrip w k = 0 ∧ regionLabel w (.inl k) = .outer ∨
      cornerStrip w k ≠ 0 ∧ n ≤ cornerStrip w k ∧ regionLabel w (.inl k) = .centre ∨
      cornerStrip w k ≠ 0 ∧ cornerStrip w k < n := fun k => by
    simp only [regionLabel, regionAt]
    by_cases h0 : cornerStrip w k = 0
    · simp [h0]
    · by_cases hn : n ≤ cornerStrip w k
      · simp [h0, hn]
      · simp [h0, not_le.1 hn]
  rcases cases3 k with ⟨a, al⟩ | ⟨a, a', al⟩ | ⟨a, a'⟩ <;>
    rcases cases3 k' with ⟨b, bl⟩ | ⟨b, b', bl⟩ | ⟨b, b'⟩
  · obtain ⟨e₁, g₁⟩ := zero k a
    obtain ⟨e₂, g₂⟩ := zero k' b
    rw [show k = (k.1, true, false) from Prod.ext rfl e₁,
      show k' = (k'.1, true, false) from Prod.ext rfl e₂]
    exact edgeAtPair_outer w φ g₁ g₂
  · simp [al, bl] at h
  · obtain ⟨s, hs, -⟩ := mid k' b b'; simp [al, hs] at h
  · simp [al, bl] at h
  · obtain ⟨e₁, g₁⟩ := top k a'
    obtain ⟨e₂, g₂⟩ := top k' b'
    rw [show k = (k.1, true, true) from Prod.ext rfl e₁,
      show k' = (k'.1, true, true) from Prod.ext rfl e₂]
    exact edgeAtPair_centre w φ g₁ g₂
  · obtain ⟨s, hs, -⟩ := mid k' b b'; simp [al, hs] at h
  · obtain ⟨s, hs, -⟩ := mid k a a'; simp [bl, hs] at h
  · obtain ⟨s, hs, -⟩ := mid k a a'; simp [bl, hs] at h
  · obtain ⟨s, hs, es⟩ := mid k a a'
    obtain ⟨s', hs', es'⟩ := mid k' b b'
    rw [hs, hs'] at h
    obtain rfl : s = s' := by simpa using h
    exact es.trans es'.symm

/-- The standard edge of a label. -/
theorem edgeAtPair_eq_of_label (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {t t' : Tet w}
    {p p' : Fin 3 × Bool} (h : pairLabel w t p = pairLabel w t' p') :
    edgeAtPair w φ t p = edgeAtPair w φ t' p' := by
  have toPole : ∀ (t : Tet w) (z l : Bool),
      edgeAtPair w φ t (polePair z l) = poleEdge w φ z (endAt w t l) := by
    rintro (k | ⟨e, s⟩) z l
    · have h0 := edgeAtPair_pole_cornerOf w φ (cornerEnd w k l) k.2.1 z
      rwa [cornerOf_cornerEnd, isOver_cornerEnd] at h0
    · rw [edgeAtPair_pole_edge]
      cases hl : l <;> cases hr : reversed w e <;>
        simp [endAt, poleEdge, hr, edgeAt_source, edgeAt_target, target_snd_fst,
          show (source w e).2.1 = true from rfl]
  have toCorner : ∀ t : Tet w, ∃ k, regionLabel w t = regionLabel w (.inl k) ∧
      edgeAtPair w φ t (0, true) = edgeAtPair w φ (.inl k) (0, true) := by
    rintro (k | ⟨e, s⟩)
    · exact ⟨k, rfl, rfl⟩
    · refine ⟨_, ?_, edgeAtPair_poles_edge w φ e s⟩
      have := edgeLabel_eq_of_edge_eq w φ hgen (edgeAtPair_poles_edge w φ e s)
      simpa [edgeLabel, show ∀ p, edgePair (pairEdge p) = p from edgePair.right_inv, pairLabel]
        using this
  have span : ∀ k : Fin w.length × Bool × Bool, edgeAtPair w φ (.inl k) (0, false) =
      edgeAtPair w φ (.inl (k.1, false, false)) (0, false) := by
    rintro ⟨c, b, v⟩
    have key : ∀ l i, edgeAtPair w φ (.inl (c, false, l)) (0, false) =
        edgeAtPair w φ (.inl (c, true, i)) (0, false) := fun l i => by
      refine edgeAtPair_eq_of_side w φ (.atCrossing (c, l, i)) ?_ ?_ <;>
        cases ho : isOver w (c, l, i) <;> simp [side, toSide, perm, pairEdge, ho]
    cases b
    · exact (key v false).trans (key false false).symm
    · exact (key false v).symm
  have spanEdge : ∀ (e : Edge w) (s : Bool), edgeAtPair w φ (.inr (e, s)) (0, false) =
      edgeAtPair w φ (.inr (e, false)) (0, false) := fun e s => by
    cases s
    · rfl
    refine (edgeAtPair_eq_of_side w φ (.atEdge e false) ?_ ?_).symm <;>
      simp [side, toSide, perm, pairEdge]
  have form := exists_eq_polePair
  have lab0 : ∀ t, pairLabel w t (0, true) = regionLabel w t := fun t => rfl
  have lab1 : ∀ t, pairLabel w t (0, false) = spanLabel w t := fun t => rfl
  have hreg : ∀ t, (∃ s, regionLabel w t = .region s) ∨ regionLabel w t = .outer ∨
      regionLabel w t = .centre := fun t => by
    rcases t with k | ⟨e, s⟩ <;> simp only [regionLabel, regionAt] <;> split_ifs <;> simp
  have hpl : ∀ z x, poleLabel w z x = .poleCrossing z x.1 ∧ z = isOver w x ∨
      poleLabel w z x = .poleEnd x ∧ z = !isOver w x := fun z x => by
    cases z <;> cases ho : isOver w x <;> simp [poleLabel, ho]
  rcases form p with rfl | rfl | ⟨z, l, rfl⟩ <;> rcases form p' with rfl | rfl | ⟨z', l', rfl⟩ <;>
    simp only [lab0, lab1, pairLabel_polePair] at h
  · obtain ⟨k, hk, ek⟩ := toCorner t
    obtain ⟨k', hk', ek'⟩ := toCorner t'
    rw [ek, ek']
    exact edgeAtPair_poles_region w φ hgen (hk.symm.trans (h.trans hk'))
  · rcases hreg t with ⟨s, e⟩ | e | e <;> rcases t' with k | ⟨x, y⟩ <;> simp [e, spanLabel] at h
  · rcases hreg t with ⟨s, e⟩ | e | e <;> rcases hpl z' (endAt w t' l') with ⟨e', -⟩ | ⟨e', -⟩ <;>
      simp [e, e'] at h
  · rcases hreg t' with ⟨s, e⟩ | e | e <;> rcases t with k | ⟨x, y⟩ <;> simp [e, spanLabel] at h
  · rcases t with k | ⟨e, s⟩ <;> rcases t' with k' | ⟨e', s'⟩ <;> simp [spanLabel] at h
    · rw [span k, span k', h]
    · rw [spanEdge, spanEdge e', h]
  · rcases t with k | ⟨x, y⟩ <;> rcases hpl z' (endAt w t' l') with ⟨e', -⟩ | ⟨e', -⟩ <;>
      simp [e', spanLabel] at h
  · rcases hreg t' with ⟨s, e⟩ | e | e <;> rcases hpl z (endAt w t l) with ⟨e', -⟩ | ⟨e', -⟩ <;>
      simp [e, e'] at h
  · rcases t' with k | ⟨x, y⟩ <;> rcases hpl z (endAt w t l) with ⟨e', -⟩ | ⟨e', -⟩ <;>
      simp [e', spanLabel] at h
  · rw [toPole, toPole]
    set x := endAt w t l
    set x' := endAt w t' l'
    rcases hpl z x with ⟨e, hz⟩ | ⟨e, hz⟩ <;> rcases hpl z' x' with ⟨e', hz'⟩ | ⟨e', hz'⟩ <;>
      simp [e, e'] at h
    · obtain ⟨rfl, hc⟩ := h
      rw [← edgeAtPair_pole_cornerOf w φ x false z, ← edgeAtPair_pole_cornerOf w φ x' false z,
        ← hz, ← hz', edgeAtPair_pole_crossing, edgeAtPair_pole_crossing w φ (cornerOf w x' false)]
      simp [cornerOf, hc]
    · rw [h] at hz
      rw [h, hz, hz']

/-- **The edges of the complex are the labels.** -/
theorem edge_eq_iff (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {t t' : Tet w} {s s' : TetEdge} :
    (tri w φ).edge t s = (tri w φ).edge t' s' ↔ edgeLabel w t s = edgeLabel w t' s' := by
  refine ⟨edgeLabel_eq_of_edge_eq w φ hgen, fun h => ?_⟩
  have e : ∀ s, pairEdge (edgePair s) = s := edgePair.left_inv
  rw [← e s, ← e s']
  exact edgeAtPair_eq_of_label w φ hgen h

end QuantumHyperbolic.BraidComplex

end

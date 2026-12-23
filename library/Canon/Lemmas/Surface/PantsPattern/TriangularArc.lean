/-
The arcs of a triangular curve of the cone in a pair of pants of a pants pattern.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsPattern
import Canon.Lemmas.Surface.VertexSlide.Defs

/-!
# The arcs of a triangular curve of the cone in a pair of pants

Let `Q : Surface.PantsPattern P Γ` be a pants pattern and let `x` be corner numbers on its
triangles which match across the edges.  The numbers lie in the *cone* when no arc of a hole
triangle cuts off the corner at which the loop starts (`hcone`), and they are *triangular* when
the numbers `n j` of points on the three loops of each pair of pants are positive (`hpos`) and
satisfy the triangle inequalities (`htri`).  This file follows a curve with such numbers through
one pair of pants, by the itinerary steps of the numbers (`Surface.IsItineraryStep`).

In a pair of pants of the colour `false`, with front corners `f₀`, `f₁`, `f₂` at the three ports,
the back corners are `f₀ + d₀`, `f₁ + d₁`, `f₂ + d₂` and the loops carry `d₀ + d₁`, `d₁ + d₂`,
`d₂ + d₀` points (`Surface.PantsPattern.exists_cone_numbers`).  A curve which enters through the
loop `j` goes to the back triangle; there it turns around the loop `j` as long as it is nearer
to the port `j` than the front corner, then it passes to another loop `m`, around which it
turns backwards until it leaves.  The pairs of pants of the colour `true` are the mirror image:
the same faces are crossed, with the sides of every face in the other order
(`Surface.IsItineraryStep.rev`, `Surface.PantsPattern.mirror`).

## Main definitions

* `Surface.PantsPattern.arcFace p j m r l`: the `l`-th face crossed by an arc from the curve `j`
  to the curve `m` of the pair of pants `p` with `r` turns around the first curve.
* `Surface.PantsPattern.mirror`: the pattern with the two colours exchanged.

## Main statements

* `Surface.isItineraryStep_of_lt`, `Surface.isItineraryStep_of_le`: the two kinds of itinerary
  steps of corner numbers.
* `Surface.PantsPattern.exists_arc`: an arc of a triangular curve of the cone in a pair of pants
  starts on a curve, crosses the faces `arcFace p j m r l` and ends on another curve `m ≠ j`.
* `Surface.PantsPattern.exists_arc_turns`: the same, with the numbers `r` and `s` of turns
  around the two curves as functions of the ranks of the two end points of the arc, and with
  no point on a curve inside the arc.
* `Finset.sum_range_add_div`: the numbers `(ρ + f) / n` for `ρ < n` add up to `f`; so the
  numbers of turns of the arcs at the points of a pants curve add up to the front corner
  number at its port.
* `Surface.PantsPattern.exists_chain_inl`: every point of a triangular curve of the cone on a
  side of a face is followed by a point on a pants curve.
-/

/-- The numbers `(ρ + f) / n` for `ρ < n` add up to `f`. -/
theorem Finset.sum_range_add_div {n : ℕ} (hn : 0 < n) (f : ℕ) :
    ∑ ρ ∈ Finset.range n, (ρ + f) / n = f := by
  induction f with
  | zero => exact Finset.sum_eq_zero fun ρ hρ => Nat.div_eq_of_lt (Finset.mem_range.1 hρ)
  | succ f ih =>
    have h₁ := Finset.sum_range_succ' (fun ρ => (ρ + f) / n) n
    have h₂ := Finset.sum_range_succ (fun ρ => (ρ + f) / n) n
    have h₃ : (n + f) / n = f / n + 1 := Nat.add_div_left f hn
    have h₄ : ∑ ρ ∈ Finset.range n, (ρ + (f + 1)) / n =
        ∑ ρ ∈ Finset.range n, (ρ + 1 + f) / n :=
      Finset.sum_congr rfl fun ρ _ => by rw [add_right_comm, add_assoc]
    simp only [zero_add] at h₁
    omega

namespace Surface

open IdealRealization

/-- In `Fin 3`, the negative of one is two. -/
private theorem neg_one_eq : (-1 : Fin 3) = 2 := rfl

/-- In `Fin 3`, the negative of two is one. -/
private theorem neg_two_eq : (-2 : Fin 3) = 1 := rfl

/-- For `f ≤ q < f + n`, the quotient of `q` by `n` is that of `n - 1 - q % n + f`: the block of
length `n` that contains `q` is the one in which the window `[f, f + n)` ends. -/
private theorem div_eq_sub_mod_add_div {n f q : ℕ} (h₁ : f ≤ q) (h₂ : q < f + n) :
    q / n = (n - 1 - q % n + f) / n := by
  have hn : 0 < n := by omega
  have h₃ := Nat.div_add_mod q n
  have h₄ := Nat.mod_lt q hn
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

section Step

variable {F E : Type*} {side : F → Fin 3 → E} {x : F → Fin 3 → ℕ}

/-- An itinerary step around the vertex at which the side starts: a point of rank smaller than
the corner number there is joined to the previous side, and the next face is entered at the
same rank. -/
theorem isItineraryStep_of_lt {f g : F} {k l : Fin 3} {r : ℕ} (hne : (g, l) ≠ (f, k + 2))
    (hs : side g l = side f (k + 2)) (hr : r < x f k) :
    IsItineraryStep side (fun f k => x f k + x f (k + 1)) (f, k, r) (g, l, r) := by
  refine ⟨k + 2, x f (k + 2) + x f k - 1 - r, Or.inr ⟨rfl, ?_, ?_⟩, hne, hs, ?_⟩ <;>
    simp only [add_two_add_one, add_one_add_one] <;> omega

/-- An itinerary step around the vertex at which the side ends: a point of rank at least the
corner number at the start of the side is joined to the next side. -/
theorem isItineraryStep_of_le {f g : F} {k l : Fin 3} {r q : ℕ} (hne : (g, l) ≠ (f, k + 1))
    (hs : side g l = side f (k + 1)) (hr : x f k ≤ r) (hr' : r < x f k + x f (k + 1))
    (hq : q + x f k = r + x f (k + 2)) :
    IsItineraryStep side (fun f k => x f k + x f (k + 1)) (f, k, r) (g, l, q) := by
  refine ⟨k + 1, x f k + x f (k + 1) - 1 - r, Or.inl ⟨rfl, ?_, ?_⟩, hne, hs, ?_⟩ <;>
    simp only [add_two_add_one, add_one_add_one] <;> omega

/-- The mirror image of an itinerary step: when the sides of every face are taken in the other
order, with the corner numbers `x f (-k)` and the ranks counted from the other end, the
itinerary steps are the same. -/
theorem IsItineraryStep.rev {side' : F → Fin 3 → E}
    (hside : ∀ f k, side' f k = side f (Fin.rev k))
    (hx : ∀ f g k l, (g, l) ≠ (f, k) → side g l = side f k →
      x f k + x f (k + 1) = x g l + x g (l + 1))
    {P Q : F × Fin 3 × ℕ}
    (h : IsItineraryStep side' (fun f k => x f (-k) + x f (-(k + 1))) P Q) :
    IsItineraryStep side (fun f k => x f k + x f (k + 1))
      (P.1, Fin.rev P.2.1, x P.1 (Fin.rev P.2.1) + x P.1 (Fin.rev P.2.1 + 1) - 1 - P.2.2)
      (Q.1, Fin.rev Q.2.1, x Q.1 (Fin.rev Q.2.1) + x Q.1 (Fin.rev Q.2.1 + 1) - 1 - Q.2.2) := by
  obtain ⟨f, k, r⟩ := P
  obtain ⟨g, l, q⟩ := Q
  obtain ⟨b, r', hF, hne, hs, hq⟩ := h
  have hm := hx f g (Fin.rev b) (Fin.rev l) (by simpa using hne)
    (by rw [← hside, ← hside]; exact hs)
  simp only at hF hne hs hq hm ⊢
  rcases hF with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · refine ⟨Fin.rev (k + 1), x f (Fin.rev (k + 1)) + x f (Fin.rev (k + 1) + 1) - 1 - r',
      Or.inr ⟨?_, ?_, ?_⟩, by simpa using hne, by rw [← hside, ← hside]; exact hs, ?_⟩ <;>
    · fin_cases k <;> simp [neg_one_eq, neg_two_eq] at h1 h2 hq hm ⊢ <;> omega
  · refine ⟨Fin.rev (k + 2), r,
      Or.inl ⟨?_, ?_, ?_⟩, by simpa using hne, by rw [← hside, ← hside]; exact hs, ?_⟩ <;>
    · fin_cases k <;> simp [neg_one_eq, neg_two_eq] at h1 h2 hq hm ⊢ <;> omega

/-- A chain of itinerary steps with one more step in front. -/
theorem IsItineraryStep.exists_chain_cons {N : F → Fin 3 → ℕ} {B B' : F × Fin 3 × ℕ}
    (hstep : IsItineraryStep side N B B') {n : ℕ} {C : ℕ → F × Fin 3 × ℕ → Prop}
    {T : F × Fin 3 × ℕ → Prop} (hC : C 0 B)
    (h : ∃ A : ℕ → F × Fin 3 × ℕ, A 0 = B' ∧
      (∀ l < n, IsItineraryStep side N (A l) (A (l + 1))) ∧ (∀ l < n, C (l + 1) (A l)) ∧
      T (A n)) :
    ∃ A : ℕ → F × Fin 3 × ℕ, A 0 = B ∧
      (∀ l < n + 1, IsItineraryStep side N (A l) (A (l + 1))) ∧ (∀ l < n + 1, C l (A l)) ∧
      T (A (n + 1)) := by
  obtain ⟨A, h0, hs, hf, hT⟩ := h
  refine ⟨fun l => Nat.casesOn l B A, rfl, ?_, ?_, hT⟩
  · rintro (_ | l) hl
    · rw [← h0] at hstep
      exact hstep
    · exact hs l (by omega)
  · rintro (_ | l) hl
    · exact hC
    · exact hf l (by omega)

/-- A chain of itinerary steps through given faces to a given state, with one more step in
front. -/
theorem IsItineraryStep.exists_chain_cons_face {N : F → Fin 3 → ℕ} {B B' : F × Fin 3 × ℕ}
    (hstep : IsItineraryStep side N B B') {n : ℕ} {G : ℕ → F} {Z : F × Fin 3 × ℕ}
    (hG : B.1 = G 0)
    (h : ∃ A : ℕ → F × Fin 3 × ℕ, A 0 = B' ∧
      (∀ l < n, IsItineraryStep side N (A l) (A (l + 1))) ∧ (∀ l < n, (A l).1 = G (l + 1)) ∧
      A n = Z) :
    ∃ A : ℕ → F × Fin 3 × ℕ, A 0 = B ∧
      (∀ l < n + 1, IsItineraryStep side N (A l) (A (l + 1))) ∧ (∀ l < n + 1, (A l).1 = G l) ∧
      A (n + 1) = Z :=
  hstep.exists_chain_cons (C := fun l S => S.1 = G l) (T := fun S => S = Z) hG h

end Step

namespace PantsPattern

variable {P Γ : Type*}

/-- The faces crossed by an arc of a triangular curve of the cone in the pair of pants `p`, from
the curve `j` to the curve `m`, in order: `r` turns around the first curve (hole triangle `j`,
back triangle, hole triangle `j - 1`, front triangle), the passage (hole triangle `j`, back
triangle, hole triangle `m`), then turns backwards around the second curve (front triangle,
hole triangle `m - 1`, back triangle, hole triangle `m`). -/
def arcFace (p : P) (j m : Fin 3) (r l : ℕ) : P × (Bool ⊕ Fin 3) :=
  if l < 4 * r then
    (p, if l % 4 = 0 then .inr j else if l % 4 = 1 then .inl true
      else if l % 4 = 2 then .inr (j - 1) else .inl false)
  else if l < 4 * r + 3 then
    (p, if l = 4 * r then .inr j else if l = 4 * r + 1 then .inl true else .inr m)
  else
    (p, if (l - 4 * r - 3) % 4 = 0 then .inl false else if (l - 4 * r - 3) % 4 = 1 then .inr (m - 1)
      else if (l - 4 * r - 3) % 4 = 2 then .inl true else .inr m)

/-- The faces of an arc lie in its pair of pants. -/
theorem arcFace_fst (p : P) (j m : Fin 3) (r l : ℕ) : (arcFace p j m r l).1 = p := by
  unfold arcFace
  split_ifs <;> rfl

/-- An arc starts in the hole triangle of its first curve. -/
theorem arcFace_zero_right (p : P) (j m : Fin 3) (r : ℕ) : arcFace p j m r 0 = (p, .inr j) := by
  rcases r with _ | r <;> simp [arcFace]

/-- The second face of a turn is the back triangle. -/
theorem arcFace_succ_one (p : P) (j m : Fin 3) (r : ℕ) :
    arcFace p j m (r + 1) 1 = (p, .inl true) := by
  have : 1 < 4 * (r + 1) := by omega
  simp [arcFace, this]

/-- The third face of a turn is the hole triangle before that of the first curve. -/
theorem arcFace_succ_two (p : P) (j m : Fin 3) (r : ℕ) :
    arcFace p j m (r + 1) 2 = (p, .inr (j + 2)) := by
  have : 2 < 4 * (r + 1) := by omega
  have h : j - 1 = j + 2 := by fin_cases j <;> rfl
  simp [arcFace, this, h]

/-- The fourth face of a turn is the front triangle. -/
theorem arcFace_succ_three (p : P) (j m : Fin 3) (r : ℕ) :
    arcFace p j m (r + 1) 3 = (p, .inl false) := by
  have : 3 < 4 * (r + 1) := by omega
  simp [arcFace, this]

/-- After the four faces of a turn come the faces of the arc with one turn less. -/
theorem arcFace_succ_add_four (p : P) (j m : Fin 3) (r l : ℕ) :
    arcFace p j m (r + 1) (l + 4) = arcFace p j m r l := by
  unfold arcFace
  have h1 : l + 4 < 4 * (r + 1) ↔ l < 4 * r := by omega
  have h2 : l + 4 < 4 * (r + 1) + 3 ↔ l < 4 * r + 3 := by omega
  have h3 : l + 4 = 4 * (r + 1) ↔ l = 4 * r := by omega
  have h4 : l + 4 = 4 * (r + 1) + 1 ↔ l = 4 * r + 1 := by omega
  have h5 : l + 4 - 4 * (r + 1) - 3 = l - 4 * r - 3 := by omega
  simp only [h1, h2, h3, h4, h5, Nat.add_mod_right]

/-- The second face of the passage is the back triangle. -/
theorem arcFace_zero_one (p : P) (j m : Fin 3) : arcFace p j m 0 1 = (p, .inl true) := by
  simp [arcFace]

/-- The third face of the passage is the hole triangle of the second curve. -/
theorem arcFace_zero_two (p : P) (j m : Fin 3) : arcFace p j m 0 2 = (p, .inr m) := by
  simp [arcFace]

/-- The first face of a turn backwards is the front triangle. -/
theorem arcFace_zero_three (p : P) (j m : Fin 3) : arcFace p j m 0 3 = (p, .inl false) := by
  simp [arcFace]

/-- The second face of a turn backwards is the hole triangle before that of the second
curve. -/
theorem arcFace_zero_four (p : P) (j m : Fin 3) : arcFace p j m 0 4 = (p, .inr (m + 2)) := by
  have h : m - 1 = m + 2 := by fin_cases m <;> rfl
  simp [arcFace, h]

/-- The third face of a turn backwards is the back triangle. -/
theorem arcFace_zero_five (p : P) (j m : Fin 3) : arcFace p j m 0 5 = (p, .inl true) := by
  simp [arcFace]

/-- The faces of the turns backwards repeat with the period four. -/
theorem arcFace_zero_add_six (p : P) (j m : Fin 3) (l : ℕ) :
    arcFace p j m 0 (l + 6) = arcFace p j m 0 (l + 2) := by
  rcases l with _ | l
  · simp [arcFace]
  · have h1 : l + 1 + 6 - 4 * 0 - 3 = l + 4 := by omega
    have h2 : l + 1 + 2 - 4 * 0 - 3 = l := by omega
    unfold arcFace
    rw [if_neg (show ¬ l + 1 + 6 < 4 * 0 by omega),
      if_neg (show ¬ l + 1 + 6 < 4 * 0 + 3 by omega),
      if_neg (show ¬ l + 1 + 2 < 4 * 0 by omega),
      if_neg (show ¬ l + 1 + 2 < 4 * 0 + 3 by omega), h1, h2, Nat.add_mod_right]


/-- In `Fin 3`, reversing `j + 2` gives the reverse of `j` plus one. -/
private theorem rev_add_two (j : Fin 3) : Fin.rev (j + 2) = Fin.rev j + 1 := by
  fin_cases j <;> rfl

/-- In `Fin 3`, the map `j ↦ Fin.rev j + 1` is an involution. -/
private theorem rev_rev_add_one_add_one (j : Fin 3) : Fin.rev (Fin.rev j + 1) + 1 = j := by
  fin_cases j <;> rfl

/-- In `Fin 3`, the negative of `j` is the reverse of `j` plus one. -/
private theorem neg_eq_rev_add_one (j : Fin 3) : -j = Fin.rev j + 1 := by
  fin_cases j <;> rfl

/-- In `Fin 3`, the negative of `j + 1` is the reverse of `j`. -/
private theorem neg_add_one_eq_rev (j : Fin 3) : -(j + 1) = Fin.rev j := by
  fin_cases j <;> rfl

variable (Q : PantsPattern P Γ) {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-! ### The arcs of the triangles of a pair of pants of the colour `false` -/

section Steps

variable {p : P}

/-- In a hole triangle, an arc around the vertex at which the loop ends: the curve leaves the
pair of pants through the loop. -/
theorem isItineraryStep_hole_two_of_lt (p : P) (j : Fin 3) {r : ℕ}
    (hr : r < x (p, .inr j) 2) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inr j), 2, r)
      ((partner Q.side (p, .inr j) 1).1, (partner Q.side (p, .inr j) 1).2, r) :=
  isItineraryStep_of_lt (partner_spec (Q.not_isBoundarySide_side _ _)).1
    (partner_spec (Q.not_isBoundarySide_side _ _)).2 hr

/-- The side glued to the loop of a hole triangle is a side on the curve of this loop. -/
theorem side_partner_hole_one (p : P) (j : Fin 3) :
    Q.side (partner Q.side (p, .inr j) 1).1 (partner Q.side (p, .inr j) 1).2 =
      .inl (Q.curve p j) := by
  rw [(partner_spec (Q.not_isBoundarySide_side _ _)).2]
  simp [PantsPattern.side]

/-- In a pair of pants, a loop is a side of one triangle only. -/
theorem eq_of_side_eq_of_isLeft {t t' : Bool ⊕ Fin 3} {k k' : Fin 3}
    (h : Q.side (p, t) k = Q.side (p, t') k') (hl : (Q.side (p, t) k).isLeft) :
    (t, k) = (t', k') := by
  have hl' := hl
  rw [h] at hl'
  rcases t with b | j
  · simp [PantsPattern.side] at hl
  rcases t' with b' | j'
  · simp [PantsPattern.side] at hl'
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp [PantsPattern.side] at hl
  · obtain rfl | rfl | rfl : k' = 0 ∨ k' = 1 ∨ k' = 2 := by fin_cases k' <;> simp
    · simp [PantsPattern.side] at hl'
    · have h' : Q.curve p j = Q.curve p j' := by simpa [PantsPattern.side] using h
      rw [(Q.curve_injective rfl h').2]
    · simp [PantsPattern.side] at hl'
  · simp [PantsPattern.side] at hl

/-- An itinerary step inside a pair of pants does not end on a loop. -/
theorem not_isLeft_of_isItineraryStep {N : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    {S S' : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ} (h : IsItineraryStep Q.side N S S')
    (hp : S'.1.1 = S.1.1) : ¬ (Q.side S'.1 S'.2.1).isLeft := by
  obtain ⟨⟨p, t⟩, k, r⟩ := S
  obtain ⟨⟨p', t'⟩, k', r'⟩ := S'
  obtain rfl : p' = p := hp
  obtain ⟨b, q, -, hne, hside, -⟩ := h
  intro hl
  have h' := Q.eq_of_side_eq_of_isLeft hside hl
  rw [Prod.mk.injEq] at h'
  exact hne (by rw [h'.1, h'.2])

variable (hc : Q.colour p = false)

include hc

/-- In a hole triangle, an arc from the loop to the back arc. -/
theorem isItineraryStep_hole_one (j : Fin 3) {r q : ℕ} (hr : x (p, .inr j) 1 ≤ r)
    (hr' : r < x (p, .inr j) 1 + x (p, .inr j) 2)
    (hq : q + x (p, .inr j) 1 = r + x (p, .inr j) 0) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inr j), 1, r)
      ((p, .inl true), Fin.rev j, q) :=
  isItineraryStep_of_le (by simp) (by simp [PantsPattern.side, hc]) hr hr' hq

/-- In a hole triangle, an arc from the front arc to the back arc. -/
theorem isItineraryStep_hole_zero (j : Fin 3) {r : ℕ} (hr : r < x (p, .inr j) 0) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inr j), 0, r)
      ((p, .inl true), Fin.rev j, r) :=
  isItineraryStep_of_lt (by simp) (by simp [PantsPattern.side, hc]) hr

/-- In a hole triangle, an arc from the back arc to the front arc. -/
theorem isItineraryStep_hole_two_of_le (j : Fin 3) {r q : ℕ} (hr : x (p, .inr j) 2 ≤ r)
    (hr' : r < x (p, .inr j) 2 + x (p, .inr j) 0)
    (hq : q + x (p, .inr j) 2 = r + x (p, .inr j) 1) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inr j), 2, r)
      ((p, .inl false), j, q) :=
  isItineraryStep_of_le (by simp) (by simp [PantsPattern.side, hc]) hr hr' hq

/-- In the front triangle, an arc around the vertex at which its first side starts. -/
theorem isItineraryStep_front_of_lt {k k₂ : Fin 3} (h₂ : k + 2 = k₂) {r : ℕ}
    (hr : r < x (p, .inl false) k) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inl false), k, r)
      ((p, .inr k₂), 0, r) :=
  isItineraryStep_of_lt (by simp) (by simp [PantsPattern.side, hc, h₂]) hr

/-- In the front triangle, an arc around the vertex at which its first side ends. -/
theorem isItineraryStep_front_of_le {k k₁ k₂ : Fin 3} (h₁ : k + 1 = k₁) (h₂ : k + 2 = k₂)
    {r q : ℕ} (hr : x (p, .inl false) k ≤ r)
    (hr' : r < x (p, .inl false) k + x (p, .inl false) k₁)
    (hq : q + x (p, .inl false) k = r + x (p, .inl false) k₂) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inl false), k, r)
      ((p, .inr k₁), 0, q) := by
  subst h₁ h₂
  exact isItineraryStep_of_le (by simp) (by simp [PantsPattern.side, hc]) hr hr' hq

/-- In the back triangle, an arc around the vertex at which its first side starts. -/
theorem isItineraryStep_back_of_lt {k j : Fin 3} (hj : Fin.rev k + 1 = j) {r : ℕ}
    (hr : r < x (p, .inl true) k) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inl true), k, r)
      ((p, .inr j), 2, r) :=
  isItineraryStep_of_lt (by simp)
    (by subst hj; fin_cases k <;> simp [PantsPattern.side, hc]) hr

/-- In the back triangle, an arc around the vertex at which its first side ends. -/
theorem isItineraryStep_back_of_le {k k₁ k₂ j : Fin 3} (h₁ : k + 1 = k₁) (h₂ : k + 2 = k₂)
    (hj : Fin.rev k + 2 = j) {r q : ℕ} (hr : x (p, .inl true) k ≤ r)
    (hr' : r < x (p, .inl true) k + x (p, .inl true) k₁)
    (hq : q + x (p, .inl true) k = r + x (p, .inl true) k₂) :
    IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) ((p, .inl true), k, r)
      ((p, .inr j), 2, q) := by
  subst h₁ h₂
  exact isItineraryStep_of_le (by simp)
    (by subst hj; fin_cases k <;> simp [PantsPattern.side, hc]) hr hr' hq

end Steps

/-! ### The corner numbers of the cone in a pair of pants of the colour `false` -/

section Cone

variable {p : P} (hc : Q.colour p = false)
  (hm : ∀ (f g : P × (Bool ⊕ Fin 3)) (k l : Fin 3), (g, l) ≠ (f, k) → Q.side g l = Q.side f k →
    x f k + x f (k + 1) = x g l + x g (l + 1))
  (h₁ : ∀ j, x (p, .inr j) 1 = 0) (h₂ : ∀ j, 0 < x (p, .inr j) 2)
  (h₃ : ∀ j, x (p, .inr j) 2 ≤ x (p, .inr (j + 1)) 2 + x (p, .inr (j + 2)) 2)

include hc hm h₁ h₂ h₃

/-- The corner numbers of a triangular curve of the cone in a pair of pants of the colour
`false`, seen from the port `j`: the front corners `f₀`, `f₁`, `f₂` at the ports `j`, `j + 1`,
`j + 2`, the back corners `f₀ + d₀`, `f₁ + d₁`, `f₂ + d₂` there, and the loops carry
`d₀ + d₁`, `d₁ + d₂`, `d₂ + d₀` points. -/
theorem exists_cone_numbers (j : Fin 3) :
    ∃ f₀ f₁ f₂ d₀ d₁ d₂ : ℕ,
      x (p, .inl false) j = f₀ ∧ x (p, .inl false) (j + 1) = f₁ ∧
      x (p, .inl false) (j + 2) = f₂ ∧ x (p, .inl true) (Fin.rev j) = f₁ + d₁ ∧
      x (p, .inl true) (Fin.rev j + 1) = f₀ + d₀ ∧
      x (p, .inl true) (Fin.rev j + 2) = f₂ + d₂ ∧
      x (p, .inr j) 0 = f₀ + f₁ ∧ x (p, .inr j) 1 = 0 ∧ x (p, .inr j) 2 = d₀ + d₁ ∧
      x (p, .inr (j + 1)) 0 = f₁ + f₂ ∧ x (p, .inr (j + 1)) 1 = 0 ∧
      x (p, .inr (j + 1)) 2 = d₁ + d₂ ∧
      x (p, .inr (j + 2)) 0 = f₂ + f₀ ∧ x (p, .inr (j + 2)) 1 = 0 ∧
      x (p, .inr (j + 2)) 2 = d₂ + d₀ ∧ 0 < d₀ + d₁ := by
  have h₄ : ∀ i, x (p, .inr i) 0 + x (p, .inr i) 1 =
      x (p, .inl false) i + x (p, .inl false) (i + 1) := fun i =>
    hm (p, .inr i) (p, .inl false) 0 i (by simp) (by simp [PantsPattern.side, hc])
  have h₅ : ∀ i, x (p, .inr i) 2 + x (p, .inr i) 0 =
      x (p, .inl true) (Fin.rev i) + x (p, .inl true) (Fin.rev i + 1) := fun i =>
    hm (p, .inr i) (p, .inl true) 2 (Fin.rev i) (by simp) (by simp [PantsPattern.side, hc])
  have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
  have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
  have c0 := h₃ 0; have c1 := h₃ 1; have c2 := h₃ 2
  have d0 := h₄ 0; have d1 := h₄ 1; have d2 := h₄ 2
  have e0 := h₅ 0; have e1 := h₅ 1; have e2 := h₅ 2
  simp only [Fin.isValue, Fin.reduceAdd, Fin.rev_zero, Fin.reduceLast, Fin.reduceRev]
    at c0 c1 c2 d0 d1 d2 e0 e1 e2
  refine ⟨x (p, .inl false) j, x (p, .inl false) (j + 1), x (p, .inl false) (j + 2),
    x (p, .inl true) (Fin.rev j + 1) - x (p, .inl false) j,
    x (p, .inl true) (Fin.rev j) - x (p, .inl false) (j + 1),
    x (p, .inl true) (Fin.rev j + 2) - x (p, .inl false) (j + 2), rfl, rfl, rfl, ?_⟩
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
      Fin.rev_zero, Fin.reduceLast, Fin.reduceRev, zero_add] <;> omega

/-- The turns backwards around the curve `m`: a curve which enters the hole triangle `m`
through the back arc, at a rank `q` smaller than the number `n` of points on the loop plus the
front corner number at the port `m`, leaves the pair of pants through the curve `m` after
`q / n` turns around it, at the rank `q % n`. -/
theorem exists_chain_of_hole_two (j m : Fin 3) (q : ℕ)
    (hq : q < x (p, .inr m) 2 + x (p, .inl false) m) :
    ∃ (s : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = ((p, .inr m), 2, q) ∧
      (∀ l < 4 * s + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < 4 * s + 1, (A l).1 = arcFace p j m 0 (l + 2)) ∧
      A (4 * s + 1) = ((partner Q.side (p, .inr m) 1).1, (partner Q.side (p, .inr m) 1).2,
        q % x (p, .inr m) 2) ∧
      s = q / x (p, .inr m) 2 := by
  obtain ⟨f₀, f₁, f₂, d₀, d₁, d₂, e₁, -, -, -, e₅, -, e₇, e₈, e₉, -, -, -, e₁₃, -, -, hd⟩ :=
    Q.exists_cone_numbers hc hm h₁ h₂ h₃ m
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases hlt : q < x (p, .inr m) 2
    · -- the curve leaves through the loop
      obtain ⟨A, hA0, hAs, hAf, hAT⟩ :=
        (Q.isItineraryStep_hole_two_of_lt p m hlt).exists_chain_cons_face
          (G := fun l => arcFace p j m 0 (l + 2)) (arcFace_zero_two p j m).symm
          ⟨fun _ => _, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
            fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
      exact ⟨0, A, hA0, hAs, hAf, by rw [Nat.mod_eq_of_lt hlt]; exact hAT,
        (Nat.div_eq_of_lt hlt).symm⟩
    · -- one turn backwards
      obtain ⟨q', hq'⟩ : ∃ q', q' + x (p, .inr m) 2 = q := ⟨q - x (p, .inr m) 2, by omega⟩
      obtain ⟨s, A, hA0, hAs, hAf, hAT, hs⟩ := ih q' (by omega) (by omega)
      have key := IsItineraryStep.exists_chain_cons_face (G := fun l => arcFace p j m 0 (l + 2))
        (Q.isItineraryStep_hole_two_of_le hc m (r := q) (q := q') (by omega) (by omega)
          (by omega))
        (arcFace_zero_two p j m).symm
        (IsItineraryStep.exists_chain_cons_face
          (Q.isItineraryStep_front_of_lt hc (k := m) rfl (r := q') (by omega))
          (arcFace_zero_three p j m).symm
          (IsItineraryStep.exists_chain_cons_face
            (Q.isItineraryStep_hole_zero hc (m + 2) (r := q') (by omega))
            (arcFace_zero_four p j m).symm
            (IsItineraryStep.exists_chain_cons_face
              (Q.isItineraryStep_back_of_lt hc (k := Fin.rev (m + 2)) (j := m)
                (by rw [rev_add_two]; exact rev_rev_add_one_add_one m) (r := q')
                (by rw [rev_add_two]; omega))
              (arcFace_zero_five p j m).symm
              ⟨A, hA0, hAs, fun l hl => (hAf l hl).trans (arcFace_zero_add_six p j m l).symm,
                hAT⟩)))
      obtain ⟨A', hA'0, hA's, hA'f, hA'T⟩ := key
      refine ⟨s + 1, A', hA'0, fun l hl => hA's l (by omega), fun l hl => hA'f l (by omega),
        ?_, ?_⟩
      · rw [← hq', Nat.add_mod_right]
        exact hA'T
      · rw [hs, ← hq', Nat.add_div_right _ (by omega)]

/-- The turns around the curve `j` and the passage to another curve: a curve which enters the
back triangle through the back arc of the hole triangle `j`, at the rank `R`, makes
`(R - f) / n` turns around the curve `j`, where `n` is the number of points on the loop `j` and
`f` the front corner number at the port `j + 1`; then it passes to another curve `m`, makes
some turns backwards around it and leaves the pair of pants through it.  When `f ≤ R`, the
number of these turns is given by the rank of the point at which the curve leaves. -/
theorem exists_chain_of_back (j : Fin 3) (R : ℕ)
    (hR : R < x (p, .inl true) (Fin.rev j) + x (p, .inl true) (Fin.rev j + 1)) :
    ∃ (m : Fin 3) (r s : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), m ≠ j ∧
      A 0 = ((p, .inl true), Fin.rev j, R) ∧
      (∀ l < 4 * r + 4 * s + 2,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < 4 * r + 4 * s + 2, (A l).1 = arcFace p j m r (l + 1)) ∧
      ((A (4 * r + 4 * s + 2)).1, (A (4 * r + 4 * s + 2)).2.1) = partner Q.side (p, .inr m) 1 ∧
      r = (R - x (p, .inl false) (j + 1)) / x (p, .inr j) 2 ∧
      (x (p, .inl false) (j + 1) ≤ R →
        s = (x (p, .inr m) 2 - 1 - (A (4 * r + 4 * s + 2)).2.2 + x (p, .inl false) m) /
          x (p, .inr m) 2) := by
  obtain ⟨f₀, f₁, f₂, d₀, d₁, d₂, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, -, -, e₁₂, e₁₃, e₁₄, e₁₅,
    hd⟩ := Q.exists_cone_numbers hc hm h₁ h₂ h₃ j
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    by_cases hturn : d₀ + d₁ + f₁ ≤ R
    · -- one turn around the curve `j`
      obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ + (f₁ + d₁) = R + (f₂ + d₂) :=
        ⟨R + (f₂ + d₂) - (f₁ + d₁), by omega⟩
      obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ + (d₂ + d₀) = R₁ := ⟨R₁ - (d₂ + d₀), by omega⟩
      obtain ⟨R₃, hR₃⟩ : ∃ R₃, R₃ + f₂ = R₂ + f₁ := ⟨R₂ + f₁ - f₂, by omega⟩
      obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, hr, hs⟩ := ih R₃ (by omega) (by omega)
      have key := IsItineraryStep.exists_chain_cons_face
        (G := fun l => arcFace p j m (r + 1) (l + 1))
        (Q.isItineraryStep_back_of_le hc (k := Fin.rev j) (j := j + 2) rfl rfl (by simp)
          (r := R) (q := R₁) (by omega) (by omega) (by omega))
        (arcFace_succ_one p j m r).symm
        (IsItineraryStep.exists_chain_cons_face
          (Q.isItineraryStep_hole_two_of_le hc (j + 2) (r := R₁) (q := R₂) (by omega)
            (by omega) (by omega))
          (arcFace_succ_two p j m r).symm
          (IsItineraryStep.exists_chain_cons_face
            (Q.isItineraryStep_front_of_le hc (k := j + 2) (add_two_add_one j)
              (add_two_add_two j) (r := R₂) (q := R₃) (by omega) (by omega) (by omega))
            (arcFace_succ_three p j m r).symm
            (IsItineraryStep.exists_chain_cons_face
              (Q.isItineraryStep_hole_zero hc j (r := R₃) (by omega))
              ((arcFace_succ_add_four p j m r 0).trans (arcFace_zero_right p j m r)).symm
              ⟨A, hA0, hAs,
                fun l hl => (hAf l hl).trans (arcFace_succ_add_four p j m r (l + 1)).symm,
                rfl⟩)))
      obtain ⟨A', hA'0, hA's, hA'f, hA'T⟩ := key
      have hn : 4 * (r + 1) + 4 * s + 2 = 4 * r + 4 * s + 2 + 1 + 1 + 1 + 1 := by omega
      refine ⟨m, r + 1, s, A', hmj, hA'0, fun l hl => hA's l (by omega),
        fun l hl => hA'f l (by omega), ?_, ?_, fun _ => ?_⟩
      · rw [hn, hA'T]
        exact hAT
      · rw [hr, e₂, e₉, show R - f₁ = R₃ - f₁ + (d₀ + d₁) by omega, Nat.add_div_right _ hd]
      · rw [hn, hA'T]
        exact hs (by omega)
    · by_cases hback : f₁ + d₁ ≤ R
      · -- the passage to the curve `j + 2`
        obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ + (f₁ + d₁) = R + (f₂ + d₂) :=
          ⟨R + (f₂ + d₂) - (f₁ + d₁), by omega⟩
        obtain ⟨s, A, hA0, hAs, hAf, hAT, hs⟩ :=
          Q.exists_chain_of_hole_two hc hm h₁ h₂ h₃ j (j + 2) R₁ (by omega)
        have key := IsItineraryStep.exists_chain_cons_face
          (G := fun l => arcFace p j (j + 2) 0 (l + 1))
          (Q.isItineraryStep_back_of_le hc (k := Fin.rev j) (j := j + 2) rfl rfl (by simp)
            (r := R) (q := R₁) (by omega) (by omega) (by omega))
          (arcFace_zero_one p j (j + 2)).symm ⟨A, hA0, hAs, hAf, hAT⟩
        obtain ⟨A', hA'0, hA's, hA'f, hA'T⟩ := key
        have hn : 4 * 0 + 4 * s + 2 = 4 * s + 1 + 1 := by omega
        refine ⟨j + 2, 0, s, A', by fin_cases j <;> decide, hA'0,
          fun l hl => hA's l (by omega), fun l hl => hA'f l (by omega), ?_, ?_, fun _ => ?_⟩
        · rw [hn, hA'T]
        · rw [e₂, e₉, Nat.div_eq_of_lt (by omega)]
        · rw [hn, hA'T, hs]
          exact div_eq_sub_mod_add_div (by omega) (by omega)
      · -- the passage to the curve `j + 1`
        obtain ⟨s, A, hA0, hAs, hAf, hAT, hs⟩ :=
          Q.exists_chain_of_hole_two hc hm h₁ h₂ h₃ j (j + 1) R (by omega)
        have key := IsItineraryStep.exists_chain_cons_face
          (G := fun l => arcFace p j (j + 1) 0 (l + 1))
          (Q.isItineraryStep_back_of_lt hc (k := Fin.rev j) (j := j + 1) (by simp)
            (r := R) (by omega))
          (arcFace_zero_one p j (j + 1)).symm ⟨A, hA0, hAs, hAf, hAT⟩
        obtain ⟨A', hA'0, hA's, hA'f, hA'T⟩ := key
        have hn : 4 * 0 + 4 * s + 2 = 4 * s + 1 + 1 := by omega
        refine ⟨j + 1, 0, s, A', by fin_cases j <;> decide, hA'0,
          fun l hl => hA's l (by omega), fun l hl => hA'f l (by omega), ?_, ?_, fun _ => ?_⟩
        · rw [hn, hA'T]
        · rw [e₂, e₉, Nat.div_eq_of_lt (by omega)]
        · rw [hn, hA'T, hs]
          exact div_eq_sub_mod_add_div (by omega) (by omega)

/-- An arc of a triangular curve of the cone in a pair of pants of the colour `false`, with its
numbers of turns: with `n` points on a loop and the front corner number `f` at its port, the
arc which starts at the rank `ρ` of the loop `j` makes `(ρ + f) / n` turns around it, and the
arc which leaves through the loop `m` at the point of rank `q`, seen from the other side, has
made `(n - 1 - q + f) / n` turns backwards around it. -/
theorem exists_arc_of_colour_eq_false (j : Fin 3) {ρ : ℕ} (hρ : ρ < x (p, .inr j) 2) :
    ∃ (m : Fin 3) (r s : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), m ≠ j ∧
      A 0 = ((p, .inr j), 1, ρ) ∧
      (∀ l < 4 * r + 4 * s + 3,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < 4 * r + 4 * s + 3, (A l).1 = arcFace p j m r l) ∧
      ((A (4 * r + 4 * s + 3)).1, (A (4 * r + 4 * s + 3)).2.1) = partner Q.side (p, .inr m) 1 ∧
      r = (ρ + x (p, .inl false) j) / x (p, .inr j) 2 ∧
      s = (x (p, .inr m) 2 - 1 - (A (4 * r + 4 * s + 3)).2.2 + x (p, .inl false) m) /
        x (p, .inr m) 2 := by
  obtain ⟨f₀, f₁, f₂, d₀, d₁, d₂, e₁, e₂, -, e₄, e₅, -, e₇, e₈, e₉, -⟩ :=
    Q.exists_cone_numbers hc hm h₁ h₂ h₃ j
  obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, hr, hs⟩ :=
    Q.exists_chain_of_back hc hm h₁ h₂ h₃ j (ρ + x (p, .inr j) 0) (by omega)
  obtain ⟨A', hA'0, hA's, hA'f, hA'T⟩ :=
    (Q.isItineraryStep_hole_one hc j (r := ρ) (q := ρ + x (p, .inr j) 0)
      (by omega) (by omega) (by omega)).exists_chain_cons_face (G := fun l => arcFace p j m r l)
      (arcFace_zero_right p j m r).symm ⟨A, hA0, hAs, hAf, rfl⟩
  have hn : 4 * r + 4 * s + 3 = 4 * r + 4 * s + 2 + 1 := rfl
  refine ⟨m, r, s, A', hmj, hA'0, hA's, hA'f, ?_, ?_, ?_⟩
  · rw [hn, hA'T]
    exact hAT
  · rw [hr, show ρ + x (p, .inr j) 0 - x (p, .inl false) (j + 1) = ρ + x (p, .inl false) j by
      omega]
  · rw [hn, hA'T]
    exact hs (by omega)

omit hc hm h₁ h₂ h₃ in
/-- A chain of itinerary steps in a pair of pants which ends on a pants curve, with one more
step in front. -/
theorem exists_chain_inl_cons {B B' : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ}
    (hstep : IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) B B') (hB : B.1.1 = p)
    (h : ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = B' ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = B ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  obtain ⟨L, h⟩ := h
  exact ⟨L + 1, hstep.exists_chain_cons (C := fun _ S => S.1.1 = p)
    (T := fun S => (Q.side S.1 S.2.1).isLeft = true) hB h⟩

/-- A curve which enters the back triangle leaves the pair of pants. -/
theorem exists_chain_inl_of_back (k : Fin 3) (R : ℕ)
    (hR : R < x (p, .inl true) k + x (p, .inl true) (k + 1)) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = ((p, .inl true), k, R) ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  have h := Q.exists_chain_of_back hc hm h₁ h₂ h₃ (Fin.rev k) R (by rwa [Fin.rev_rev])
  rw [Fin.rev_rev] at h
  obtain ⟨m, r, s, A, -, hA0, hAs, hAf, hAT, -⟩ := h
  have hT := Q.side_partner_hole_one p m
  rw [← hAT] at hT
  exact ⟨4 * r + 4 * s + 1, A, hA0, hAs, fun l hl => by rw [hAf l hl, arcFace_fst],
    by rw [hT]; rfl⟩

/-- A curve which enters a hole triangle through the front arc leaves the pair of pants. -/
theorem exists_chain_inl_of_hole_zero (j : Fin 3) (R : ℕ) (hR : R < x (p, .inr j) 0) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = ((p, .inr j), 0, R) ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  obtain ⟨f₀, f₁, f₂, d₀, d₁, d₂, -, -, -, e₄, e₅, -, e₇, -⟩ :=
    Q.exists_cone_numbers hc hm h₁ h₂ h₃ j
  exact Q.exists_chain_inl_cons (Q.isItineraryStep_hole_zero hc j hR) rfl
    (Q.exists_chain_inl_of_back hc hm h₁ h₂ h₃ (Fin.rev j) R (by omega))

/-- A curve which enters a hole triangle through the loop leaves the pair of pants. -/
theorem exists_chain_inl_of_hole_one (j : Fin 3) (R : ℕ) (hR : R < x (p, .inr j) 2) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = ((p, .inr j), 1, R) ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  obtain ⟨f₀, f₁, f₂, d₀, d₁, d₂, -, -, -, e₄, e₅, -, e₇, e₈, e₉, -⟩ :=
    Q.exists_cone_numbers hc hm h₁ h₂ h₃ j
  exact Q.exists_chain_inl_cons
    (Q.isItineraryStep_hole_one hc j (r := R) (q := R + x (p, .inr j) 0) (by omega) (by omega)
      (by omega)) rfl
    (Q.exists_chain_inl_of_back hc hm h₁ h₂ h₃ (Fin.rev j) (R + x (p, .inr j) 0) (by omega))

/-- A curve which enters the front triangle leaves the pair of pants. -/
theorem exists_chain_inl_of_front (k : Fin 3) (R : ℕ)
    (hR : R < x (p, .inl false) k + x (p, .inl false) (k + 1)) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = ((p, .inl false), k, R) ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  obtain ⟨f₀, f₁, f₂, d₀, d₁, d₂, e₁, e₂, e₃, -, -, -, -, -, -, e₁₀, -, -, e₁₃, -⟩ :=
    Q.exists_cone_numbers hc hm h₁ h₂ h₃ k
  by_cases hlt : R < x (p, .inl false) k
  · exact Q.exists_chain_inl_cons (Q.isItineraryStep_front_of_lt hc (k := k) rfl hlt) rfl
      (Q.exists_chain_inl_of_hole_zero hc hm h₁ h₂ h₃ (k + 2) R (by omega))
  · obtain ⟨q, hq⟩ : ∃ q, q + f₀ = R + f₂ := ⟨R + f₂ - f₀, by omega⟩
    exact Q.exists_chain_inl_cons
      (Q.isItineraryStep_front_of_le hc (k := k) rfl rfl (r := R) (q := q) (by omega)
        (by omega) (by omega)) rfl
      (Q.exists_chain_inl_of_hole_zero hc hm h₁ h₂ h₃ (k + 1) q (by omega))

/-- A curve which enters a hole triangle through the back arc leaves the pair of pants. -/
theorem exists_chain_inl_of_hole_two (j : Fin 3) (R : ℕ)
    (hR : R < x (p, .inr j) 2 + x (p, .inr j) 0) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = ((p, .inr j), 2, R) ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  obtain ⟨f₀, f₁, f₂, d₀, d₁, d₂, e₁, e₂, -, -, -, -, e₇, e₈, e₉, -⟩ :=
    Q.exists_cone_numbers hc hm h₁ h₂ h₃ j
  by_cases hlt : R < x (p, .inr j) 2
  · have hT : (Q.side (partner Q.side (p, .inr j) 1).1
        (partner Q.side (p, .inr j) 1).2).isLeft = true := by
      rw [Q.side_partner_hole_one p j]
      rfl
    exact ⟨0, (Q.isItineraryStep_hole_two_of_lt p j hlt).exists_chain_cons
      (C := fun _ S => S.1.1 = p) (T := fun S => (Q.side S.1 S.2.1).isLeft = true) rfl
      ⟨fun _ => _, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), hT⟩⟩
  · obtain ⟨q, hq⟩ : ∃ q, q + (d₀ + d₁) = R := ⟨R - (d₀ + d₁), by omega⟩
    exact Q.exists_chain_inl_cons
      (Q.isItineraryStep_hole_two_of_le hc j (r := R) (q := q) (by omega) (by omega)
        (by omega)) rfl
      (Q.exists_chain_inl_of_front hc hm h₁ h₂ h₃ j q (by omega))

/-- Every point of a triangular curve of the cone on a side of a face of a pair of pants of the
colour `false` is followed by a point on a pants curve. -/
theorem exists_chain_inl_of_colour_eq_false (t : Bool ⊕ Fin 3) (k : Fin 3) (R : ℕ)
    (hR : R < x (p, t) k + x (p, t) (k + 1)) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = ((p, t), k, R) ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = p) ∧ (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  rcases t with (_ | _) | j
  · exact Q.exists_chain_inl_of_front hc hm h₁ h₂ h₃ k R hR
  · exact Q.exists_chain_inl_of_back hc hm h₁ h₂ h₃ k R hR
  · have h := h₁ j
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · exact Q.exists_chain_inl_of_hole_zero hc hm h₁ h₂ h₃ j R
        (by simp only [Fin.isValue, Fin.reduceAdd] at hR; omega)
    · exact Q.exists_chain_inl_of_hole_one hc hm h₁ h₂ h₃ j R
        (by simp only [Fin.isValue, Fin.reduceAdd] at hR; omega)
    · exact Q.exists_chain_inl_of_hole_two hc hm h₁ h₂ h₃ j R
        (by simp only [Fin.isValue, Fin.reduceAdd] at hR; omega)

end Cone

/-! ### The mirror image -/

/-- The mirror image of a pants pattern: the same pairs of pants and curves, with the two
colours exchanged. -/
def mirror : PantsPattern P Γ where
  curve := Q.curve
  colour p := !Q.colour p
  existsUnique c b := by
    obtain ⟨y, hy, hy'⟩ := Q.existsUnique c (!b)
    refine ⟨y, ⟨by rw [hy.1, Bool.not_not], hy.2⟩, fun z hz => hy' z ⟨?_, hz.2⟩⟩
    rw [← hz.1, Bool.not_not]

/-- The sides of the mirror image of a pattern are the sides of the pattern in the other
order. -/
theorem mirror_side (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    Q.mirror.side f k = Q.side f (Fin.rev k) := by
  obtain ⟨p, b | j⟩ := f
  · rcases b with _ | _ <;> rcases hc : Q.colour p with _ | _ <;>
      simp [PantsPattern.side, mirror, hc]
  · fin_cases k <;> simp [PantsPattern.side, mirror]

section Mirror

variable (hm : ∀ (f g : P × (Bool ⊕ Fin 3)) (k l : Fin 3), (g, l) ≠ (f, k) →
    Q.side g l = Q.side f k → x f k + x f (k + 1) = x g l + x g (l + 1))

include hm in
/-- Numbers of points which match across the edges of a pattern match across the edges of its
mirror image, in the other order. -/
theorem add_eq_add_of_mirror_side_eq (f g : P × (Bool ⊕ Fin 3)) (k l : Fin 3)
    (hne : (g, l) ≠ (f, k)) (he : Q.mirror.side g l = Q.mirror.side f k) :
    x f (-k) + x f (-(k + 1)) = x g (-l) + x g (-(l + 1)) := by
  rw [mirror_side, mirror_side] at he
  have h := hm f g (Fin.rev k) (Fin.rev l) (by simpa using hne) he
  rw [neg_eq_rev_add_one, neg_add_one_eq_rev, neg_eq_rev_add_one, neg_add_one_eq_rev]
  omega

end Mirror

variable (hx : ∀ f j, x f j + x f (j + 1) = x (partner Q.side f j).1 (partner Q.side f j).2 +
    x (partner Q.side f j).1 ((partner Q.side f j).2 + 1))
  (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
  (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
  (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
    x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
      x (p, .inr (j + 2)) (if Q.colour p then 1 else 2))

include hx in
/-- The numbers of points on two sides with the same label agree. -/
theorem add_eq_add_of_side_eq (f g : P × (Bool ⊕ Fin 3)) (k l : Fin 3)
    (hne : (g, l) ≠ (f, k)) (he : Q.side g l = Q.side f k) :
    x f k + x f (k + 1) = x g l + x g (l + 1) := by
  have h := hx f k
  rw [← eq_partner Q.sideLeTwo_side hne he] at h
  exact h

include hx hcone hpos htri in
/-- **(D-arc)**, with the numbers of turns.  An arc of a triangular curve of the cone in a pair
of pants starts on a curve `j`, makes `r` turns around it, passes to another curve `m` and
makes `s` turns backwards around that one before it leaves through it, and it meets no curve
in between.  With `n` points on a loop and the front corner number `f` at its port: if the arc
starts at the point of rank `ρ` of the loop `j`, then `r` is `(ρ + f) / n` on the colour `false`
and `(n - 1 - ρ + f) / n` on the colour `true`; if it leaves through the point of the loop `m`
which has the rank `q` in the next pair of pants, then `s` is `(n - 1 - q + f) / n` on the
colour `false` and `(q + f) / n` on the colour `true`. -/
theorem exists_arc_turns (p : P) (j : Fin 3) {ρ : ℕ}
    (hρ : ρ < x (p, .inr j) (if Q.colour p then 1 else 2)) :
    ∃ (m : Fin 3) (r s : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), m ≠ j ∧
      A 0 = ((p, .inr j), 1, ρ) ∧
      (∀ l < 4 * r + 4 * s + 3,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < 4 * r + 4 * s + 3, (A l).1 = arcFace p j m r l) ∧
      Q.side (A (4 * r + 4 * s + 3)).1 (A (4 * r + 4 * s + 3)).2.1 = .inl (Q.curve p m) ∧
      (∀ l, 0 < l → l < 4 * r + 4 * s + 3 → ¬ (Q.side (A l).1 (A l).2.1).isLeft) ∧
      r = (if Q.colour p then x (p, .inr j) 1 - 1 - ρ + x (p, .inl false) (-j)
        else ρ + x (p, .inl false) j) / x (p, .inr j) (if Q.colour p then 1 else 2) ∧
      s = (if Q.colour p then (A (4 * r + 4 * s + 3)).2.2 + x (p, .inl false) (-m)
        else x (p, .inr m) 2 - 1 - (A (4 * r + 4 * s + 3)).2.2 + x (p, .inl false) m) /
          x (p, .inr m) (if Q.colour p then 1 else 2) := by
  have hm := Q.add_eq_add_of_side_eq hx
  have key : ∃ (m : Fin 3) (r s : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), m ≠ j ∧
      A 0 = ((p, .inr j), 1, ρ) ∧
      (∀ l < 4 * r + 4 * s + 3,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < 4 * r + 4 * s + 3, (A l).1 = arcFace p j m r l) ∧
      Q.side (A (4 * r + 4 * s + 3)).1 (A (4 * r + 4 * s + 3)).2.1 = .inl (Q.curve p m) ∧
      r = (if Q.colour p then x (p, .inr j) 1 - 1 - ρ + x (p, .inl false) (-j)
        else ρ + x (p, .inl false) j) / x (p, .inr j) (if Q.colour p then 1 else 2) ∧
      s = (if Q.colour p then (A (4 * r + 4 * s + 3)).2.2 + x (p, .inl false) (-m)
        else x (p, .inr m) 2 - 1 - (A (4 * r + 4 * s + 3)).2.2 + x (p, .inl false) m) /
          x (p, .inr m) (if Q.colour p then 1 else 2) := by
    rcases hc : Q.colour p with _ | _
    · simp only [hc, Bool.false_eq_true, if_false] at hρ ⊢
      obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, hr, hs⟩ :=
        Q.exists_arc_of_colour_eq_false hc hm (fun i => by simpa [hc] using hcone p i)
          (fun i => by simpa [hc] using hpos p i) (fun i => by simpa [hc] using htri p i) j hρ
      have hT := Q.side_partner_hole_one p m
      rw [← hAT] at hT
      exact ⟨m, r, s, A, hmj, hA0, hAs, hAf, hT, hr, hs⟩
    · -- the mirror image
      simp only [hc, if_true] at hρ ⊢
      have h₁ : ∀ i, x (p, .inr i) 2 = 0 := fun i => by simpa [hc] using hcone p i
      obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, hr, hs⟩ :=
        Q.mirror.exists_arc_of_colour_eq_false (x := fun f k => x f (-k)) (p := p)
          (by simp [mirror, hc]) (Q.add_eq_add_of_mirror_side_eq hm)
          (fun i => by simpa [hc, neg_one_eq] using hcone p i)
          (fun i => by simpa [hc, neg_two_eq] using hpos p i)
          (fun i => by simpa [hc, neg_two_eq] using htri p i) j
          (ρ := x (p, .inr j) 1 - 1 - ρ) (by simp only [neg_two_eq]; omega)
      have hT := Q.mirror.side_partner_hole_one p m
      rw [← hAT] at hT
      have hne := (partner_spec (Q.mirror.not_isBoundarySide_side (p, .inr m) 1)).1
      rw [← hAT] at hne
      have hN := hm (p, .inr m) (A (4 * r + 4 * s + 3)).1 1
        (Fin.rev (A (4 * r + 4 * s + 3)).2.1)
        (fun h => hne (by
          rw [Prod.mk.injEq] at h ⊢
          exact ⟨h.1, Fin.rev_injective (h.2.trans (by decide))⟩))
        (by rw [← Q.mirror_side]; exact hT.trans (by simp [PantsPattern.side, mirror]))
      refine ⟨m, r, s, fun l => ((A l).1, Fin.rev (A l).2.1, x (A l).1 (Fin.rev (A l).2.1) +
        x (A l).1 (Fin.rev (A l).2.1 + 1) - 1 - (A l).2.2), hmj, ?_,
        fun l hl => (hAs l hl).rev Q.mirror_side hm, fun l hl => hAf l hl, ?_, ?_, ?_⟩
      · simp only [hA0, Prod.mk.injEq, true_and]
        refine ⟨by decide, ?_⟩
        rw [show Fin.rev (1 : Fin 3) = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl]
        have := h₁ j
        omega
      · rw [← Q.mirror_side]
        exact hT
      · rw [hr, neg_two_eq]
      · refine hs.trans ?_
        dsimp only
        rw [neg_two_eq, ← hN, show (1 : Fin 3) + 1 = 2 from rfl, h₁ m, add_zero]
  obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, hr, hs⟩ := key
  refine ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, fun l hl hl' => ?_, hr, hs⟩
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  exact Q.not_isLeft_of_isItineraryStep (hAs l (by omega))
    (by rw [hAf (l + 1) hl', hAf l (by omega), arcFace_fst, arcFace_fst])

include hx hcone hpos htri in
/-- **(D-arc)** An arc of a triangular curve of the cone in a pair of pants: from the curve `j`
it makes `r` turns around it, passes to another curve `m` and makes `s` turns backwards around
that one before it leaves through it. -/
theorem exists_arc (p : P) (j : Fin 3) {ρ : ℕ}
    (hρ : ρ < x (p, .inr j) (if Q.colour p then 1 else 2)) :
    ∃ (m : Fin 3) (r s : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), m ≠ j ∧
      A 0 = ((p, .inr j), 1, ρ) ∧
      (∀ l < 4 * r + 4 * s + 3,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < 4 * r + 4 * s + 3, (A l).1 = arcFace p j m r l) ∧
      Q.side (A (4 * r + 4 * s + 3)).1 (A (4 * r + 4 * s + 3)).2.1 = .inl (Q.curve p m) := by
  obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, -⟩ :=
    Q.exists_arc_turns hx hcone hpos htri p j hρ
  exact ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT⟩

include hx hcone hpos htri in
/-- **(D-flow)** Every point of a triangular curve of the cone on a side of a face of a pair of
pants is followed by a point on a pants curve: the curve leaves the pair of pants. -/
theorem exists_chain_inl {B : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ}
    (hB : B.2.2 < x B.1 B.2.1 + x B.1 (B.2.1 + 1)) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = B ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = B.1.1) ∧
      (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  have hm := Q.add_eq_add_of_side_eq hx
  obtain ⟨⟨p, t⟩, k, R⟩ := B
  simp only at hB ⊢
  rcases hc : Q.colour p with _ | _
  · exact Q.exists_chain_inl_of_colour_eq_false hc hm (fun i => by simpa [hc] using hcone p i)
      (fun i => by simpa [hc] using hpos p i) (fun i => by simpa [hc] using htri p i) t k R hB
  · -- the mirror image
    obtain ⟨L, A, hA0, hAs, hAf, hAT⟩ :=
      Q.mirror.exists_chain_inl_of_colour_eq_false (x := fun f k => x f (-k)) (p := p)
        (by simp [mirror, hc]) (Q.add_eq_add_of_mirror_side_eq hm)
        (fun i => by simpa [hc, neg_one_eq] using hcone p i)
        (fun i => by simpa [hc, neg_two_eq] using hpos p i)
        (fun i => by simpa [hc, neg_two_eq] using htri p i) t (Fin.rev k)
        (x (p, t) k + x (p, t) (k + 1) - 1 - R)
        (by simp only [neg_eq_rev_add_one, Fin.rev_rev, rev_rev_add_one_add_one]; omega)
    refine ⟨L, fun l => ((A l).1, Fin.rev (A l).2.1, x (A l).1 (Fin.rev (A l).2.1) +
      x (A l).1 (Fin.rev (A l).2.1 + 1) - 1 - (A l).2.2), ?_,
      fun l hl => (hAs l hl).rev Q.mirror_side hm, fun l hl => hAf l hl, ?_⟩
    · simp only [hA0, Fin.rev_rev, Prod.mk.injEq, true_and]
      omega
    · rw [← Q.mirror_side]
      exact hAT

end PantsPattern

end Surface

/-
The arcs of a triangular curve of the mixed cone in a pair of pants of a pants pattern.
-/
import Canon.Lemmas.Surface.PantsPattern.TriangularArc

/-!
# The arcs of a triangular curve of the mixed cone

Let `Q : Surface.PantsPattern P Γ` be a pants pattern and let `x` be corner numbers on its
triangles which match across the edges.  The cone of `Surface.PantsPattern.exists_arc` asks
that no arc of a hole triangle cuts off the corner at which the loop starts, in the pairs of
pants of the colour `false`, and the corner at which it ends, in the mirrored pairs of pants of
the colour `true`.  Here the numbers lie in the *mixed cone*: no arc of a hole triangle
cuts off its corner `1`, in every pair of pants.  They are *triangular* when the numbers of
points on the three loops of each pair of pants are positive and satisfy the triangle
inequalities.

A pair of pants of the colour `true` is a pair of pants of the colour `false` of the mirror
image of the pattern, with the names of the front and the back exchanged
(`Surface.PantsPattern.mirror_side_flipFace`): the corners keep their places.  So in the
mixed cone every pair of pants is crossed as a pair of pants of the colour `false` is
crossed in the cone: an arc which enters through a loop leaves through another loop.

## Main definitions

* `Surface.PantsPattern.flipFace`, `Surface.PantsPattern.flipEdge`: the exchange of the front
  and the back triangle, and of the front and the back arcs, of every pair of pants.

## Main statements

* `Surface.IsItineraryStep.map`: itinerary steps are carried along a renaming of the faces and
  the edges.
* `Surface.PantsPattern.mirror_side_flipFace`: the mirror image of a pattern is the pattern
  with the front and the back exchanged.
* `Surface.PantsPattern.exists_arc_of_mixedCone`: an arc of a triangular curve of the
  mixed cone in a pair of pants starts on a curve and ends on another curve.
* `Surface.PantsPattern.exists_chain_inl_of_mixedCone`: every point of a triangular curve of
  the mixed cone on a side of a face is followed by a point on a pants curve.
-/

open Sum

namespace Surface

open IdealRealization

/-- Itinerary steps are carried along a renaming of the faces and the edges: if an injective map
of the faces and a map of the edges turn one side labelling into another, and the numbers of
points on the sides correspond, then an itinerary step of the first labelling is one of the
second. -/
theorem IsItineraryStep.map {F F' E E' : Type*} {side : F → Fin 3 → E}
    {side' : F' → Fin 3 → E'} {N : F → Fin 3 → ℕ} {N' : F' → Fin 3 → ℕ} {φ : F → F'}
    (hφ : Function.Injective φ) (ψ : E → E') (hside : ∀ f k, side' (φ f) k = ψ (side f k))
    (hN : ∀ f k, N' (φ f) k = N f k) {A B : F × Fin 3 × ℕ} (h : IsItineraryStep side N A B) :
    IsItineraryStep side' N' (φ A.1, A.2) (φ B.1, B.2) := by
  obtain ⟨b, r', hF, hne, hs, hq⟩ := h
  refine ⟨b, r', ?_, fun he => hne ?_, ?_, ?_⟩
  · rw [show N' (φ A.1) = N A.1 from funext (hN A.1)]
    exact hF
  · rw [Prod.mk.injEq] at he ⊢
    exact ⟨hφ he.1, he.2⟩
  · rw [hside, hside, hs]
  · rw [hN]
    exact hq

namespace PantsPattern

variable {P Γ : Type*}

/-- The exchange of the front and the back triangle of every pair of pants. -/
def flipFace : P × (Bool ⊕ Fin 3) → P × (Bool ⊕ Fin 3)
  | (p, .inl b) => (p, .inl !b)
  | (p, .inr j) => (p, .inr j)

/-- The exchange of the front and the back arcs of every pair of pants. -/
def flipEdge : Γ ⊕ P × Fin 3 × Bool → Γ ⊕ P × Fin 3 × Bool
  | .inl c => .inl c
  | .inr (p, j, b) => .inr (p, j, !b)

/-- The exchange of the front and the back triangles is an involution. -/
theorem flipFace_flipFace (f : P × (Bool ⊕ Fin 3)) : flipFace (flipFace f) = f := by
  obtain ⟨p, b | j⟩ := f <;> simp [flipFace]

/-- The exchange of the front and the back triangles is injective. -/
theorem flipFace_injective : Function.Injective (flipFace : P × (Bool ⊕ Fin 3) → _) :=
  Function.LeftInverse.injective flipFace_flipFace

/-- The exchange of the front and the back triangles keeps the pairs of pants. -/
theorem flipFace_fst (f : P × (Bool ⊕ Fin 3)) : (flipFace f).1 = f.1 := by
  obtain ⟨p, b | j⟩ := f <;> rfl

/-- The exchange of the front and the back arcs is an involution. -/
theorem flipEdge_flipEdge (e : Γ ⊕ P × Fin 3 × Bool) : flipEdge (flipEdge e) = e := by
  obtain c | ⟨p, j, b⟩ := e <;> simp [flipEdge]

/-- The exchange of the front and the back arcs keeps the loops apart from the arcs. -/
theorem isLeft_flipEdge (e : Γ ⊕ P × Fin 3 × Bool) : (flipEdge e).isLeft = e.isLeft := by
  obtain c | ⟨p, j, b⟩ := e <;> rfl

variable (Q : PantsPattern P Γ) {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- The mirror image of a pattern is the pattern with the front and the back exchanged: the
sides of every triangle keep their places. -/
theorem mirror_side_flipFace (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    Q.mirror.side (flipFace f) k = flipEdge (Q.side f k) := by
  obtain ⟨p, b | j⟩ := f
  · rcases b with _ | _ <;> rcases hc : Q.colour p with _ | _ <;>
      simp [PantsPattern.side, mirror, hc, flipFace, flipEdge]
  · fin_cases k <;> simp [PantsPattern.side, mirror, flipFace, flipEdge]

/-- The pattern is its mirror image with the front and the back exchanged. -/
theorem side_flipFace (f : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    Q.side (flipFace f) k = flipEdge (Q.mirror.side f k) := by
  have h := Q.mirror_side_flipFace (flipFace f) k
  rw [flipFace_flipFace] at h
  rw [h, flipEdge_flipEdge]

variable (hx : ∀ f j, x f j + x f (j + 1) = x (partner Q.side f j).1 (partner Q.side f j).2 +
    x (partner Q.side f j).1 ((partner Q.side f j).2 + 1))
  (hcone : ∀ p j, x (p, .inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, .inr j) 2)
  (htri : ∀ p j, x (p, .inr j) 2 ≤ x (p, .inr (j + 1)) 2 + x (p, .inr (j + 2)) 2)

include hx in
/-- Numbers of points which match across the edges of a pattern match across the edges of its
mirror image, with the front and the back exchanged. -/
theorem add_eq_add_of_mirror_side_eq_flipFace (f g : P × (Bool ⊕ Fin 3)) (k l : Fin 3)
    (hne : (g, l) ≠ (f, k)) (he : Q.mirror.side g l = Q.mirror.side f k) :
    x (flipFace f) k + x (flipFace f) (k + 1) = x (flipFace g) l + x (flipFace g) (l + 1) := by
  refine Q.add_eq_add_of_side_eq hx (flipFace f) (flipFace g) k l (fun h => hne ?_) ?_
  · rw [Prod.mk.injEq] at h ⊢
    exact ⟨flipFace_injective h.1, h.2⟩
  · rw [side_flipFace, side_flipFace, he]

include hx hcone hpos htri in
/-- An arc of a triangular curve of the mixed cone in a pair of pants: it enters through
the loop of a curve `j`, stays in the pair of pants and leaves through the loop of another
curve `m`. -/
theorem exists_arc_of_mixedCone (p : P) (j : Fin 3) {ρ : ℕ} (hρ : ρ < x (p, .inr j) 2) :
    ∃ (m : Fin 3) (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), m ≠ j ∧
      A 0 = ((p, .inr j), 1, ρ) ∧
      (∀ l < L, IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L, (A l).1.1 = p) ∧ Q.side (A L).1 (A L).2.1 = .inl (Q.curve p m) := by
  rcases hc : Q.colour p with _ | _
  · obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, -⟩ :=
      Q.exists_arc_of_colour_eq_false hc (Q.add_eq_add_of_side_eq hx) (hcone p) (hpos p)
        (htri p) j hρ
    have hT := Q.side_partner_hole_one p m
    rw [← hAT] at hT
    exact ⟨m, 4 * r + 4 * s + 3, A, hmj, hA0, hAs,
      fun l hl => by rw [hAf l hl, arcFace_fst], hT⟩
  · -- the mirror image, with the front and the back exchanged
    obtain ⟨m, r, s, A, hmj, hA0, hAs, hAf, hAT, -⟩ :=
      Q.mirror.exists_arc_of_colour_eq_false (x := fun f k => x (flipFace f) k) (p := p)
        (by simp [mirror, hc]) (Q.add_eq_add_of_mirror_side_eq_flipFace hx) (hcone p) (hpos p)
        (htri p) j hρ
    have hT := Q.mirror.side_partner_hole_one p m
    rw [← hAT] at hT
    refine ⟨m, 4 * r + 4 * s + 3, fun l => (flipFace (A l).1, (A l).2), hmj, ?_,
      fun l hl => (hAs l hl).map flipFace_injective flipEdge Q.side_flipFace fun _ _ => rfl,
      fun l hl => ?_, ?_⟩
    · change (flipFace (A 0).1, (A 0).2) = _
      rw [hA0]
      rfl
    · rw [flipFace_fst, hAf l hl, arcFace_fst]
    · change Q.side (flipFace (A (4 * r + 4 * s + 3)).1) (A (4 * r + 4 * s + 3)).2.1 = _
      rw [side_flipFace, hT]
      rfl

include hx hcone hpos htri in
/-- Every point of a triangular curve of the mixed cone on a side of a face of a pair of
pants is followed by a point on a pants curve: the curve leaves the pair of pants. -/
theorem exists_chain_inl_of_mixedCone {B : (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ}
    (hB : B.2.2 < x B.1 B.2.1 + x B.1 (B.2.1 + 1)) :
    ∃ (L : ℕ) (A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ), A 0 = B ∧
      (∀ l < L + 1,
        IsItineraryStep Q.side (fun f k => x f k + x f (k + 1)) (A l) (A (l + 1))) ∧
      (∀ l < L + 1, (A l).1.1 = B.1.1) ∧
      (Q.side (A (L + 1)).1 (A (L + 1)).2.1).isLeft := by
  obtain ⟨⟨p, t⟩, k, R⟩ := B
  simp only at hB ⊢
  rcases hc : Q.colour p with _ | _
  · exact Q.exists_chain_inl_of_colour_eq_false hc (Q.add_eq_add_of_side_eq hx) (hcone p)
      (hpos p) (htri p) t k R hB
  · -- the mirror image, with the front and the back exchanged
    have ht : flipFace (p, (flipFace (p, t)).2) = (p, t) := by
      rcases t with b | j <;> simp [flipFace]
    obtain ⟨L, A, hA0, hAs, hAf, hAT⟩ :=
      Q.mirror.exists_chain_inl_of_colour_eq_false (x := fun f k => x (flipFace f) k) (p := p)
        (by simp [mirror, hc]) (Q.add_eq_add_of_mirror_side_eq_flipFace hx) (hcone p) (hpos p)
        (htri p) (flipFace (p, t)).2 k R (by rw [ht]; exact hB)
    refine ⟨L, fun l => (flipFace (A l).1, (A l).2), ?_,
      fun l hl => (hAs l hl).map flipFace_injective flipEdge Q.side_flipFace fun _ _ => rfl,
      fun l hl => ?_, ?_⟩
    · change (flipFace (A 0).1, (A 0).2) = _
      rw [hA0]
      exact Prod.ext ht rfl
    · rw [flipFace_fst, hAf l hl]
    · change (Q.side (flipFace (A (L + 1)).1) (A (L + 1)).2.1).isLeft
      rw [side_flipFace, isLeft_flipEdge]
      exact hAT

end PantsPattern

end Surface

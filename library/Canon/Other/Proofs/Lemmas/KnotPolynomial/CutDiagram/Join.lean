import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketDivisibility
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Tour

/-!
# Two cut diagrams joined in a row

The second end of one cut diagram is joined to the first end of another. In the state sum of the
cable of the result the first diagram becomes a combination of planar matchings stacked in the
box of the second, so that on an idempotent killed by the caps the state sums multiply.

## Main results

* `Canon.CutDiagram.join`: the joined cut diagram.
* `Canon.CutDiagram.eval_join`: its state sum.
* `Canon.CutDiagram.eval_join_mul_strand`: the state sums on an idempotent multiply.
-/

noncomputable section

namespace Canon.CutDiagram

open Finset Function CategoryTheory Sum

variable (K₁ K₂ : CutDiagram)

/-- The two ends of a cut diagram are joined through it. -/
theorem rel_ends (K : CutDiagram) :
    generatedSetoid K.edge (Sum.map (fun y : Fin K.numCrossings × Fin 4 => (y.1, y.2 + 2)) id)
      (inr 1) (inr 0) := by
  set S := generatedSetoid K.edge
    (Sum.map (fun y : Fin K.numCrossings × Fin 4 => (y.1, y.2 + 2)) id)
  have h : ∀ t, S (inr 1) (K.tour t) := by
    intro t
    induction t with
    | zero => exact .rel _ _ (.inl rfl)
    | succ t ih =>
      rw [K.tour_succ]
      exact .trans _ _ _ ih
        (.trans _ (K.straight (K.tour t)) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl rfl)))
  exact K.tour_tourLength ▸ h K.tourLength

/-- A point of the first diagram that is not its second end, in the joined diagram. -/
def rawLeft : (Fin K₁.numCrossings × Fin 4) ⊕ Fin 2 →
    (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2 :=
  Sum.elim (fun x => inl (finSumFinEquiv (inl x.1), x.2)) fun _ => inr 0

/-- A point of the second diagram that is not its first end, in the joined diagram. -/
def rawRight : (Fin K₂.numCrossings × Fin 4) ⊕ Fin 2 →
    (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2 :=
  Sum.elim (fun x => inl (finSumFinEquiv (inr x.1), x.2)) fun _ => inr 1

/-- The points of the first diagram in the joined one: its second end becomes the point next to
the first end of the second diagram. -/
def leftPoint : (Fin K₁.numCrossings × Fin 4) ⊕ Fin 2 →
    (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2 :=
  fun x => if x = inr 1 then rawRight K₁ K₂ (K₂.edge (inr 0)) else rawLeft K₁ K₂ x

/-- The points of the second diagram in the joined one: its first end becomes the point next to
the second end of the first diagram. -/
def rightPoint : (Fin K₂.numCrossings × Fin 4) ⊕ Fin 2 →
    (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2 :=
  fun x => if x = inr 0 then rawLeft K₁ K₂ (K₁.edge (inr 1)) else rawRight K₁ K₂ x

/-- The edges of the joined diagram, as a map. -/
def joinStep : (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2 →
    (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2
  | inl (c, s) =>
    (finSumFinEquiv.symm c).elim (fun a => leftPoint K₁ K₂ (K₁.edge (inl (a, s))))
      fun b => rightPoint K₁ K₂ (K₂.edge (inl (b, s)))
  | inr e =>
    if e = 0 then leftPoint K₁ K₂ (K₁.edge (inr 0)) else rightPoint K₁ K₂ (K₂.edge (inr 1))

variable {K₁ K₂}

theorem eq_inr_of_ne {α : Type*} {e : Fin 2} {x : α ⊕ Fin 2} (h : x ≠ inr e) :
    (∃ y, x = inl y) ∨ x = inr e.rev := by
  rcases x with y | u
  · exact .inl ⟨y, rfl⟩
  · refine .inr (congrArg inr ?_)
    have hu : u ≠ e := fun he => h (by rw [he])
    clear * - hu
    revert u e
    decide

theorem joinStep_rawLeft {x : (Fin K₁.numCrossings × Fin 4) ⊕ Fin 2} (h : x ≠ inr 1) :
    joinStep K₁ K₂ (rawLeft K₁ K₂ x) = leftPoint K₁ K₂ (K₁.edge x) := by
  rcases eq_inr_of_ne h with ⟨⟨a, s⟩, rfl⟩ | rfl
  · simp only [rawLeft, Sum.elim_inl, joinStep, Equiv.symm_apply_apply]
  · simp only [rawLeft, Sum.elim_inr, joinStep]
    rfl

theorem joinStep_rawRight {x : (Fin K₂.numCrossings × Fin 4) ⊕ Fin 2} (h : x ≠ inr 0) :
    joinStep K₁ K₂ (rawRight K₁ K₂ x) = rightPoint K₁ K₂ (K₂.edge x) := by
  rcases eq_inr_of_ne h with ⟨⟨a, s⟩, rfl⟩ | rfl
  · simp only [rawRight, Sum.elim_inl, Sum.elim_inr, joinStep, Equiv.symm_apply_apply]
  · simp only [rawRight, Sum.elim_inr, joinStep]
    rfl

theorem joinStep_leftPoint (x : (Fin K₁.numCrossings × Fin 4) ⊕ Fin 2) :
    joinStep K₁ K₂ (leftPoint K₁ K₂ x) = leftPoint K₁ K₂ (K₁.edge x) := by
  by_cases h : x = inr 1
  · subst h
    simp only [leftPoint, if_true, if_neg (K₁.edge_ne (inr 1))]
    rw [joinStep_rawRight (K₂.edge_ne _), K₂.edge_edge, rightPoint, if_pos rfl]
  · rw [show leftPoint K₁ K₂ x = rawLeft K₁ K₂ x from if_neg h, joinStep_rawLeft h]

theorem joinStep_rightPoint (x : (Fin K₂.numCrossings × Fin 4) ⊕ Fin 2) :
    joinStep K₁ K₂ (rightPoint K₁ K₂ x) = rightPoint K₁ K₂ (K₂.edge x) := by
  by_cases h : x = inr 0
  · subst h
    simp only [rightPoint, if_true, if_neg (K₂.edge_ne (inr 0))]
    rw [joinStep_rawLeft (K₁.edge_ne _), K₁.edge_edge, leftPoint, if_pos rfl]
  · rw [show rightPoint K₁ K₂ x = rawRight K₁ K₂ x from if_neg h, joinStep_rawRight h]

theorem rawLeft_ne_rawRight {x y} (hx : x ≠ inr 1) (hy : y ≠ inr 0) :
    rawLeft K₁ K₂ x ≠ rawRight K₁ K₂ y := by
  rcases eq_inr_of_ne hx with ⟨a, rfl⟩ | rfl <;>
    rcases eq_inr_of_ne hy with ⟨b, rfl⟩ | rfl <;>
    simp [rawLeft, rawRight, Prod.ext_iff, finSumFinEquiv.injective.eq_iff,
      -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

theorem leftPoint_injective : Injective (leftPoint K₁ K₂) := by
  intro x y h
  by_cases hx : x = inr 1 <;> by_cases hy : y = inr 1
  · rw [hx, hy]
  · simp only [leftPoint, if_pos hx, if_neg hy] at h
    exact absurd h.symm (rawLeft_ne_rawRight hy (K₂.edge_ne _))
  · simp only [leftPoint, if_neg hx, if_pos hy] at h
    exact absurd h (rawLeft_ne_rawRight hx (K₂.edge_ne _))
  · simp only [leftPoint, if_neg hx, if_neg hy] at h
    rcases eq_inr_of_ne hx with ⟨⟨a, s⟩, rfl⟩ | rfl <;>
      rcases eq_inr_of_ne hy with ⟨⟨b, t⟩, rfl⟩ | rfl <;>
      simp [rawLeft] at h ⊢
    all_goals exact h

theorem rightPoint_injective : Injective (rightPoint K₁ K₂) := by
  intro x y h
  by_cases hx : x = inr 0 <;> by_cases hy : y = inr 0
  · rw [hx, hy]
  · simp only [rightPoint, if_pos hx, if_neg hy] at h
    exact absurd h (rawLeft_ne_rawRight (K₁.edge_ne _) hy)
  · simp only [rightPoint, if_neg hx, if_pos hy] at h
    exact absurd h.symm (rawLeft_ne_rawRight (K₁.edge_ne _) hx)
  · simp only [rightPoint, if_neg hx, if_neg hy] at h
    rcases eq_inr_of_ne hx with ⟨⟨a, s⟩, rfl⟩ | rfl <;>
      rcases eq_inr_of_ne hy with ⟨⟨b, t⟩, rfl⟩ | rfl <;>
      simp [rawRight] at h ⊢
    all_goals exact h

theorem exists_leftPoint_or_rightPoint
    (z : (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2) :
    (∃ x, leftPoint K₁ K₂ x = z) ∨ ∃ x, rightPoint K₁ K₂ x = z := by
  rcases z with ⟨c, s⟩ | e
  · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective c
    · exact .inl ⟨inl (a, s), by simp [leftPoint, rawLeft]⟩
    · exact .inr ⟨inl (b, s), by simp [rightPoint, rawRight]⟩
  · match e with
    | 0 => exact .inl ⟨inr 0, by simp [leftPoint, rawLeft]⟩
    | 1 => exact .inr ⟨inr 1, by simp [rightPoint, rawRight]⟩

theorem joinStep_involutive : Involutive (joinStep K₁ K₂) := fun z => by
  rcases exists_leftPoint_or_rightPoint z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [joinStep_leftPoint, joinStep_leftPoint, K₁.edge_edge]
  · rw [joinStep_rightPoint, joinStep_rightPoint, K₂.edge_edge]

theorem joinStep_ne (z) : joinStep K₁ K₂ z ≠ z := by
  rcases exists_leftPoint_or_rightPoint z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [joinStep_leftPoint]; exact leftPoint_injective.ne (K₁.edge_ne x)
  · rw [joinStep_rightPoint]; exact rightPoint_injective.ne (K₂.edge_ne x)

variable (K₁ K₂)

/-- The second end of `K₁` joined to the first end of `K₂`. -/
abbrev join : CutDiagram where
  numCrossings := K₁.numCrossings + K₂.numCrossings
  edge := joinStep_involutive.toPerm (joinStep K₁ K₂)
  edge_edge := joinStep_involutive
  edge_ne := joinStep_ne
  connected z := by
    set S := generatedSetoid (⇑(joinStep_involutive.toPerm (joinStep K₁ K₂)))
      (Sum.map (fun y : Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4 => (y.1, y.2 + 2)) id)
    have hl : ∀ {a b}, generatedSetoid K₁.edge
        (Sum.map (fun y : Fin K₁.numCrossings × Fin 4 => (y.1, y.2 + 2)) id) a b →
        S (leftPoint K₁ K₂ a) (leftPoint K₁ K₂ b) :=
      generatedSetoid_map _ (fun x => .rel _ _ (.inl (joinStep_leftPoint x))) fun x => by
        rcases x with x | e
        · exact .rel _ _ (.inr (by simp [leftPoint, rawLeft]))
        · exact .refl _
    have hr : ∀ {a b}, generatedSetoid K₂.edge
        (Sum.map (fun y : Fin K₂.numCrossings × Fin 4 => (y.1, y.2 + 2)) id) a b →
        S (rightPoint K₁ K₂ a) (rightPoint K₁ K₂ b) :=
      generatedSetoid_map _ (fun x => .rel _ _ (.inl (joinStep_rightPoint x))) fun x => by
        rcases x with x | e
        · exact .rel _ _ (.inr (by simp [rightPoint, rawRight]))
        · exact .refl _
    rcases exists_leftPoint_or_rightPoint z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · left
      rw [show inr 0 = leftPoint K₁ K₂ (inr 0) by simp [leftPoint, rawLeft]]
      refine hl ?_
      rcases K₁.connected x with h | h
      · exact h
      · exact .trans _ _ _ (.symm _ _ K₁.rel_ends) h
    · right
      rw [show inr 1 = rightPoint K₁ K₂ (inr 1) by simp [rightPoint, rawRight]]
      refine hr ?_
      rcases K₂.connected x with h | h
      · exact .trans _ _ _ K₂.rel_ends h
      · exact h

variable {N : ℕ}

theorem join_edge (z) : (join K₁ K₂).edge z = joinStep K₁ K₂ z := rfl

/-- The edges of the closed join at a slot of the first diagram. -/
theorem closeEdge_join_left {x : Fin K₁.numCrossings × Fin 4} :
    (∀ y, K₁.edge (inl x) = inl y →
      (join K₁ K₂).closeEdge (finSumFinEquiv (inl x.1), x.2) =
        (finSumFinEquiv (inl y.1), y.2)) ∧
    (∀ y, K₁.edge (inl x) = inr 1 → K₂.edge (inr 0) = inl y →
      (join K₁ K₂).closeEdge (finSumFinEquiv (inl x.1), x.2) =
        (finSumFinEquiv (inr y.1), y.2)) ∧
    ∀ y, K₁.edge (inl x) = inr 0 → K₂.edge (inr 1) = inl y →
      (join K₁ K₂).closeEdge (finSumFinEquiv (inl x.1), x.2) =
        (finSumFinEquiv (inr y.1), y.2) := by
  refine ⟨fun y h => ?_, fun y h h' => ?_, fun y h h' => ?_⟩ <;>
    simp [closeEdge, joinStep, leftPoint, rawLeft, rightPoint, rawRight,
      -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, *]

/-- The edges of the closed join at a slot of the second diagram. -/
theorem closeEdge_join_right {x : Fin K₂.numCrossings × Fin 4} :
    (∀ y, K₂.edge (inl x) = inl y →
      (join K₁ K₂).closeEdge (finSumFinEquiv (inr x.1), x.2) =
        (finSumFinEquiv (inr y.1), y.2)) ∧
    (∀ y, K₂.edge (inl x) = inr 0 → K₁.edge (inr 1) = inl y →
      (join K₁ K₂).closeEdge (finSumFinEquiv (inr x.1), x.2) =
        (finSumFinEquiv (inl y.1), y.2)) ∧
    ∀ y, K₂.edge (inl x) = inr 1 → K₁.edge (inr 0) = inl y →
      (join K₁ K₂).closeEdge (finSumFinEquiv (inr x.1), x.2) =
        (finSumFinEquiv (inl y.1), y.2) := by
  refine ⟨fun y h => ?_, fun y h h' => ?_, fun y h h' => ?_⟩ <;>
    simp [closeEdge, joinStep, leftPoint, rawLeft, rightPoint, rawRight,
      -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, *]

/-- The point of the cable of the joined diagram at a point of that of the first. -/
def leftCable : K₁.CablePoint N → (join K₁ K₂).CablePoint N
  | inl (inl ((c, q), s)) => inl (inl ((finSumFinEquiv (inl c), q), s))
  | inl (inr e) => e.elim
  | inr (inl p) => inr (inl p)
  | inr (inr q) => (join K₁ K₂).port (leftPoint K₁ K₂ (inr 1)) q.rev

/-- The point of the cable of the joined diagram at a point of that of the second, whose box it
shares. -/
def rightCable : K₂.CablePoint N → (join K₁ K₂).CablePoint N :=
  Sum.map (Sum.map (fun x => ((finSumFinEquiv (inr x.1.1), x.1.2), x.2)) id) id

theorem leftCable_port (x) (p : Fin N) :
    leftCable K₁ K₂ (K₁.port x p) = (join K₁ K₂).port (leftPoint K₁ K₂ x) p := by
  rcases x with ⟨c, s⟩ | e
  · simp [port, leftCable, leftPoint, rawLeft]
  · match e with
    | 0 => simp [port, leftCable, leftPoint, rawLeft]
    | 1 => simp [port, leftCable]

theorem rightCable_port {x} (hx : x ≠ inr 0) (p : Fin N) :
    rightCable K₁ K₂ (K₂.port x p) = (join K₁ K₂).port (rawRight K₁ K₂ x) p := by
  rcases eq_inr_of_ne hx with ⟨⟨c, s⟩, rfl⟩ | rfl
  · simp [port, rightCable, rawRight]
  · simp [port, rightCable, rawRight]

theorem cableStep_leftCable (z : K₁.CablePoint N) :
    (join K₁ K₂).cableStep N (leftCable K₁ K₂ z) = leftCable K₁ K₂ (K₁.cableStep N z) := by
  rcases K₁.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨c, s, p, j, j', h, rfl⟩
  · rw [leftCable_port, cableStep_port, cableStep_port, leftCable_port, join_edge,
      joinStep_leftPoint]
  · rw [K₁.cableStep_inner c s p j j' h]
    exact (join K₁ K₂).cableStep_inner (finSumFinEquiv (inl c)) s p j j' h

theorem leftCable_injective : Injective (leftCable (N := N) K₁ K₂) := by
  intro a b h
  rcases K₁.cases_cablePoint a with ⟨x, p, rfl⟩ | ⟨c, s, p, j, j', hj, rfl⟩ <;>
    rcases K₁.cases_cablePoint b with ⟨y, q, rfl⟩ | ⟨c', s', p', i, i', hi, rfl⟩
  · rw [leftCable_port, leftCable_port] at h
    obtain ⟨h₁, h₂⟩ := (join K₁ K₂).port_injective h
    rw [leftPoint_injective h₁, h₂]
  · exfalso
    rw [leftCable_port] at h
    simp only [leftCable] at h
    rcases hx : leftPoint K₁ K₂ x with ⟨d, t⟩ | e <;> rw [hx] at h
    · simp only [port, inl.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, h⟩, hs⟩ := h
      rw [hs] at h
      have := congrArg Fin.val (congrArg Prod.snd ((gridPos s').injective h))
      simp at this
      omega
    · simp [port] at h
  · exfalso
    rw [leftCable_port] at h
    simp only [leftCable] at h
    rcases hy : leftPoint K₁ K₂ y with ⟨d, t⟩ | e <;> rw [hy] at h
    · simp only [port, inl.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, h⟩, hs⟩ := h
      rw [← hs] at h
      have := congrArg Fin.val (congrArg Prod.snd ((gridPos s).injective h))
      simp at this
      omega
    · simp [port] at h
  · simp only [leftCable, inl.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨⟨inl_injective (finSumFinEquiv.injective h.1.1), h.1.2⟩, h.2⟩

theorem rightCable_injective : Injective (rightCable (N := N) K₁ K₂) :=
  Injective.sumMap (Injective.sumMap (fun a b h => by
    obtain ⟨⟨a₁, a₂⟩, a₃⟩ := a
    obtain ⟨⟨b₁, b₂⟩, b₃⟩ := b
    simpa [Prod.ext_iff, finSumFinEquiv.injective.eq_iff,
        -finSumFinEquiv_apply_right] using h) injective_id) injective_id

/-- The crossings of the cable of the joined diagram are those of the two cables. -/
def gridSum : (Fin K₁.numCrossings × Fin N × Fin N) ⊕ (Fin K₂.numCrossings × Fin N × Fin N) ≃
    Fin (join K₁ K₂).numCrossings × Fin N × Fin N :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))

variable (hN : ∀ (B : Finset (Fin (K₁.tangle N).numCrossings)) (i j : Fin (N + N)), i < j →
  j < (K₁.tangle N).stateOtherEnd B i →
  ¬ (K₁.tangle N).stateOtherEnd B i < (K₁.tangle N).stateOtherEnd B j)

/-- The circles of a state of two joined cables: those of the second with the first's matching
stacked in its box, the loops of the stack and the circles of the first away from its box. -/
theorem circles_join (B₁ : Finset (Fin K₁.numCrossings × Fin N × Fin N))
    (B₂ : Finset (Fin K₂.numCrossings × Fin N × Fin N)) (A : PlanarMatching N N) :
    BoxSum.circles ((join K₁ K₂).cableEdge N)
        (BoxSum.stateMark ∅ ((B₁.disjSum B₂).map (gridSum K₁ K₂).toEmbedding)) id A.partner =
      BoxSum.circles (K₂.cableEdge N) (BoxSum.stateMark ∅ B₂) id
          ((K₁.outerMatching hN B₁).comp A).partner +
        (K₁.outerMatching hN B₁).loopCount A + K₁.outerCircles B₁ := by
  classical
  set J := join K₁ K₂
  set E := K₁.outerMatching hN B₁
  set σ := BoxSum.stateMark ∅ ((B₁.disjSum B₂).map (gridSum K₁ K₂).toEmbedding)
  set σ₂ := BoxSum.stateMark ∅ B₂
  have hσ₁ : ∀ x, σ (gridSum K₁ K₂ (inl x)) = BoxSum.stateMark ∅ B₁ x := fun x => by
    simp [σ, BoxSum.stateMark]
  have hσ₂ : ∀ x, σ (gridSum K₁ K₂ (inr x)) = σ₂ x := fun x => by
    simp [σ, σ₂, BoxSum.stateMark]
  have hp : ∀ (j : Fin 3) q,
      UnorientedDiagram.pairing j (UnorientedDiagram.pairing j q) = q := by decide
  set f := J.cableEdge N
  set g := BoxSum.pairs σ (id : Empty → Empty) A.partner
  have hg : Involutive g := by
    rintro ((⟨x, q⟩ | e) | x) <;> simp [g, BoxSum.slotPairing, hp]
  have hg₀ : ∀ x, g x ≠ x := by
    rintro ((⟨x, q⟩ | e) | x)
    · simp [g, BoxSum.slotPairing, UnorientedDiagram.pairing_ne]
    · exact e.elim
    · simpa [g] using A.partner_ne x
  let ι : K₂.CablePoint N → J.CablePoint N := rightCable K₁ K₂
  let φ : K₁.CablePoint N → J.CablePoint N := leftCable K₁ K₂
  set g₂ := BoxSum.pairs σ₂ (id : Empty → Empty) A.partner
  have hgι : ∀ y, ι (g₂ y) = g (ι y) := by
    rintro ((⟨⟨c, q⟩, s⟩ | e) | v)
    · show inl (inl (_, UnorientedDiagram.pairing (σ₂ (c, q)) s)) =
        inl (inl (_, UnorientedDiagram.pairing (σ (gridSum K₁ K₂ (inr (c, q)))) s))
      rw [hσ₂]
      rfl
    · exact e.elim
    · rfl
  let h : J.CablePoint N → J.CablePoint N := fun x => if x ∈ Set.range ι then x else g x
  have H : IsStopAt g h ι :=
    { kept := fun y => if_pos ⟨y, rfl⟩
      other := fun x hx => if_neg hx
      map_kept := fun y => ⟨g₂ y, hgι y⟩ }
  -- the ends of the box of the first diagram among the points of the second
  let κ : Fin N ⊕ Fin N → K₂.CablePoint N :=
    Sum.elim (fun p => inr (inl p)) fun q => K₂.cableStep N (inr (inl q))
  have hκ : ∀ v, ι (κ v) = φ (inr v) := by
    rintro (p | q)
    · rfl
    · show rightCable K₁ K₂ (K₂.cableStep N (inr (inl q))) = leftCable K₁ K₂ (inr (inr q))
      simp only [cableStep, leftCable, leftPoint, if_true]
      exact rightCable_port K₁ K₂ (K₂.edge_ne _) _
  have hκinj : Injective κ := fun v w hvw => by
    have := leftCable_injective K₁ K₂ ((hκ v).symm.trans ((congrArg ι hvw).trans (hκ w)))
    exact inr_injective this
  have hslot : ∀ y, φ (inl y) ∉ Set.range ι := by
    rintro (⟨⟨c, q⟩, s⟩ | e) ⟨((⟨⟨c', q'⟩, s'⟩ | e') | v), hz⟩
    · simp [ι, φ, rightCable, leftCable, finSumFinEquiv.injective.eq_iff,
        -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right] at hz
    · exact e'.elim
    · simp [ι, φ, rightCable, leftCable] at hz
    all_goals exact e.elim
  have hcover : ∀ z, z ∈ Set.range ι ∨ ∃ y, φ (inl y) = z := by
    rintro ((⟨⟨c, q⟩, s⟩ | e) | v)
    · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective c
      · exact .inr ⟨inl ((a, q), s), rfl⟩
      · exact .inl ⟨inl (inl ((b, q), s)), rfl⟩
    · exact e.elim
    · exact .inl ⟨inr v, rfl⟩
  set h₁ : K₁.CablePoint N → K₁.CablePoint N :=
    Sum.map (Sum.map (BoxSum.slotPairing (BoxSum.stateMark ∅ B₁)) id) id
  have hfφ : ∀ z, f (φ z) = φ (K₁.cableEdge N z) := fun z => cableStep_leftCable K₁ K₂ z
  have hhφ : ∀ z, h (φ z) = φ (h₁ z) := by
    rintro (y | v)
    · refine (if_neg (hslot y)).trans ?_
      rcases y with ⟨⟨c, q⟩, s⟩ | e
      · show inl (inl (_, UnorientedDiagram.pairing (σ (gridSum K₁ K₂ (inl (c, q)))) s)) =
          inl (inl (_, UnorientedDiagram.pairing (BoxSum.stateMark ∅ B₁ (c, q)) s))
        rw [hσ₁]
      · exact e.elim
    · exact if_pos ⟨κ v, hκ v⟩
  -- the steps through the first diagram
  let f' : K₂.CablePoint N → K₂.CablePoint N :=
    extend κ (κ ∘ K₁.outerEnd B₁) (K₂.cableStep N)
  have hf'κ : ∀ v, f' (κ v) = κ (K₁.outerEnd B₁ v) := hκinj.extend_apply _ _
  have hoff : ∀ y, (∀ v, κ v ≠ y) →
      f' y = K₂.cableStep N y ∧ f (ι y) = ι (K₂.cableStep N y) := by
    intro y hy
    refine ⟨extend_apply' _ _ _ fun ⟨v, hv⟩ => hy v hv, ?_⟩
    show J.cableStep N (rightCable K₁ K₂ y) = rightCable K₁ K₂ (K₂.cableStep N y)
    rcases K₂.cases_cablePoint y with ⟨x, p, rfl⟩ | ⟨c, s, p, j, j', hj, rfl⟩
    · have hx : x ≠ inr 0 := fun e => hy (inl p) (by rw [e]; rfl)
      have hx' : K₂.edge x ≠ inr 0 := fun e => hy (inr p.rev) (by
        show K₂.cableStep N (inr (inl p.rev)) = _
        have : x = K₂.edge (inr 0) := by rw [← e, K₂.edge_edge]
        simp [cableStep, this])
      rw [K₂.cableStep_port, rightCable_port K₁ K₂ hx, cableStep_port,
        rightCable_port K₁ K₂ hx', join_edge, joinStep_rawRight hx, rightPoint, if_neg hx']
    · rw [K₂.cableStep_inner c s p j j' hj]
      exact J.cableStep_inner (finSumFinEquiv (inr c)) s p j j' hj
  have hf' : ∀ y, generatedSetoid f h (ι y) (ι (f' y)) := by
    intro y
    by_cases hy : ∃ v, κ v = y
    · obtain ⟨v, rfl⟩ := hy
      rw [hf'κ, hκ, hκ]
      exact generatedSetoid_map φ (fun z => .rel _ _ (.inl (hfφ z)))
        (fun z => .rel _ _ (.inr (hhφ z))) (K₁.rel_outerEnd B₁ v)
    · simp only [not_exists] at hy
      obtain ⟨e₁, e₂⟩ := hoff y hy
      rw [e₁, ← e₂]
      exact .rel _ _ (.inl rfl)
  have hne : ∀ y, f' y ≠ y := by
    intro y
    by_cases hy : ∃ v, κ v = y
    · obtain ⟨v, rfl⟩ := hy
      rw [hf'κ]
      exact hκinj.ne (K₁.outerEnd_ne B₁ v)
    · rw [show f' y = K₂.cableStep N y from extend_apply' _ _ _ hy]
      exact K₂.cableStep_ne y
  have hlost : H.numLost f = K₁.outerCircles B₁ := by
    set S₁ := generatedSetoid (K₁.cableEdge N) h₁
    have hmap : S₁ ≤ (generatedSetoid f h).comap φ := fun a b hab =>
      generatedSetoid_map φ (fun z => .rel _ _ (.inl (hfφ z)))
        (fun z => .rel _ _ (.inr (hhφ z))) hab
    have hinj : Involutive (h : J.CablePoint N → J.CablePoint N) := H.involutive hg
    -- the class of a point with no end of the box in its class is the image of that class
    have himage : ∀ a z, generatedSetoid f h (φ a) z → ∃ b, S₁ a b ∧ φ b = z := by
      suffices key : ∀ u w, generatedSetoid f h u w → ∀ a,
          ((∃ b, S₁ a b ∧ φ b = u) ↔ ∃ b, S₁ a b ∧ φ b = w) from
        fun a z hz => (key _ _ hz a).1 ⟨a, .refl _, rfl⟩
      intro u w huw
      induction huw with
      | rel u w r =>
        intro a
        rcases r with rfl | rfl
        · refine ⟨fun ⟨b, hb, e⟩ => ⟨K₁.cableEdge N b, .trans _ _ _ hb (.rel _ _ (.inl rfl)),
            by rw [← hfφ, e]⟩, fun ⟨b, hb, e⟩ => ⟨K₁.cableEdge N b,
            .trans _ _ _ hb (.rel _ _ (.inl rfl)), ?_⟩⟩
          rw [← hfφ, e]
          exact J.cableStep_involutive u
        · refine ⟨fun ⟨b, hb, e⟩ => ⟨h₁ b, .trans _ _ _ hb (.rel _ _ (.inr rfl)),
            by rw [← hhφ, e]⟩, fun ⟨b, hb, e⟩ => ⟨h₁ b,
            .trans _ _ _ hb (.rel _ _ (.inr rfl)), ?_⟩⟩
          rw [← hhφ, e]
          exact hinj u
      | refl u => exact fun a => Iff.rfl
      | symm u w _ ih => exact fun a => (ih a).symm
      | trans u w z _ _ ih₁ ih₂ => exact fun a => (ih₁ a).trans (ih₂ a)
    have hdefined : ∀ q : {q : Quotient S₁ // ∀ v, q ≠ Quotient.mk _ (inr v)},
        ∀ y, Quotient.map' φ hmap q.1 ≠ Quotient.mk (generatedSetoid f h) (ι y) := by
      rintro ⟨q, hq⟩ y hy
      induction q using Quotient.inductionOn with | _ a => ?_
      obtain ⟨b, hb, e⟩ := himage a (ι y) (Quotient.exact hy)
      rcases b with b | v
      · exact hslot b ⟨y, e.symm⟩
      · exact hq v (Quotient.sound hb)
    refine (Nat.card_congr (Equiv.ofBijective
      (fun q : {q : Quotient S₁ // ∀ v, q ≠ Quotient.mk _ (inr v)} =>
        (⟨Quotient.map' φ hmap q.1, hdefined q⟩ :
          {q : Quotient (generatedSetoid f h) // ∀ y, q ≠ Quotient.mk _ (ι y)})) ⟨?_, ?_⟩)).symm
    · rintro ⟨p, hp'⟩ ⟨q, hq⟩ hpq
      induction p using Quotient.inductionOn with | _ a => ?_
      induction q using Quotient.inductionOn with | _ b => ?_
      obtain ⟨b', hb, e⟩ := himage a (φ b) (Quotient.exact (congrArg Subtype.val hpq :))
      exact Subtype.ext (Quotient.sound (leftCable_injective K₁ K₂ e ▸ hb))
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with | _ z => ?_
      rcases hcover z with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact absurd rfl (hq y)
      · refine ⟨⟨Quotient.mk _ (inl y), fun v hv => ?_⟩, rfl⟩
        exact hq (κ v) (Quotient.sound (hκ v ▸ hmap (Quotient.exact hv)))
  rw [BoxSum.circles, H.card_quotient_eq (f := ⇑f) (rightCable_injective K₁ K₂)
    J.cableStep_involutive J.cableStep_ne hg hg₀ hf' hne hgι, hlost]
  refine congrArg (· + K₁.outerCircles B₁) ?_
  -- the circles through the stack in the box of the second diagram
  set h₂ : ((Fin K₂.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty → _ :=
    Sum.map (BoxSum.slotPairing σ₂) (id : Empty → Empty)
  rw [BoxSum.circles,
    ← StackedBox.card_quotient_eq (f := ⇑(K₂.cableEdge N)) (h := h₂) (D₁ := E) (D₂ := A)]
  set R := StackedBox.setoid (⇑(K₂.cableEdge N)) h₂ E A
  set S := generatedSetoid f' g₂
  let G : K₂.CablePoint N →
      (((Fin K₂.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty) ⊕
        (Fin N ⊕ (Fin N ⊕ Fin N)) :=
    Sum.map id inr
  let F : (((Fin K₂.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty) ⊕
      (Fin N ⊕ (Fin N ⊕ Fin N)) → K₂.CablePoint N :=
    Sum.elim inl (Sum.elim (fun q => κ (inr q)) inr)
  have hGouter : ∀ y, (∀ p, y ≠ inr (inl p)) → G y = StackedBox.outerPoint y := by
    rintro (v | p | q) hy
    exacts [rfl, absurd rfl (hy p), rfl]
  have hbot : ∀ q, ∀ p, κ (inr q) ≠ inr (inl p) := fun q p e => by
    simpa using hκinj (a₁ := inr q) (a₂ := inl p) e
  have hGF : ∀ a, R (G (F a)) a := by
    rintro (v | q | w)
    · exact .refl _
    · show R (G (κ (inr q))) _
      rw [hGouter _ (hbot q)]
      exact .symm _ _ (StackedBox.rel_outside (inr (inl q)))
    · exact .refl _
  -- the ends of the box of the first diagram in the stack
  let τ : Fin N ⊕ Fin N → Fin N ⊕ (Fin N ⊕ Fin N) := fun v => Sum.map id inl v.swap
  have hFτ : ∀ v, F (inr (τ v)) = κ v := by rintro (p | q) <;> rfl
  have hEout : ∀ v : Fin N ⊕ Fin N, E.partner v.swap = (K₁.outerEnd B₁ v).swap := fun v => by
    simp [E, outerMatching]
  have hτ : ∀ v, R (inr (τ v)) (inr (τ (K₁.outerEnd B₁ v))) := fun v => by
    have := StackedBox.rel_stack (f := ⇑(K₂.cableEdge N)) (h := h₂)
      (PlanarMatching.stackSetoid_rel_lower E A v.swap)
    rwa [hEout] at this
  refine (card_quotient_eq_of_inverse F G (StackedBox.le_of_steps ?_ ?_ ?_ ?_) ?_ hGF ?_).symm
  · intro x
    show S (F _) (F _)
    have hFouter : ∀ z, (∀ p, z ≠ inr (inl p)) → F (StackedBox.outerPoint z) = z := by
      rintro (v | p | q) hz
      exacts [rfl, absurd rfl (hz p), rfl]
    by_cases hx : ∃ q, x = inr (inl q)
    · obtain ⟨q, rfl⟩ := hx
      rw [hFouter (K₂.cableEdge N (inr (inl q))) (hbot q)]
      exact .refl _
    by_cases hx' : ∃ q, K₂.cableEdge N x = inr (inl q)
    · obtain ⟨q, hq⟩ := hx'
      have hxκ : x = κ (inr q) := by
        show x = K₂.cableStep N (inr (inl q))
        rw [← hq]
        exact (K₂.cableStep_involutive x).symm
      rw [hq, hFouter x (fun p e => hx ⟨p, e⟩), hxκ]
      exact .refl _
    simp only [not_exists] at hx hx'
    rw [hFouter _ hx, hFouter _ hx']
    refine .rel _ _ (.inl ?_)
    refine (hoff x fun v e => ?_).1
    rcases v with p | q
    · exact hx p e.symm
    · exact hx' q (e ▸ K₂.cableStep_involutive (inr (inl q)))
  · exact fun v => .rel _ _ (.inr rfl)
  · rintro (i | p | q)
    · have e := hEout (inr i)
      show S (κ (inr i)) (F (inr ((E.partner (inl i)).map id inl)))
      rw [show E.partner (inl i) = _ from e,
        show F (inr ((K₁.outerEnd B₁ (inr i)).swap.map id inl)) = κ _ from hFτ _, ← hf'κ]
      exact .rel _ _ (.inl rfl)
    · have e := hEout (inl p)
      show S (F (inr (τ (inl p)))) (F (inr ((E.partner (inr p)).map id inl)))
      rw [show E.partner (inr p) = _ from e, hFτ,
        show F (inr ((K₁.outerEnd B₁ (inl p)).swap.map id inl)) = κ _ from hFτ _, ← hf'κ]
      exact .rel _ _ (.inl rfl)
    · exact .refl _
  · rintro (i | w)
    · exact .refl _
    · exact .rel _ _ (.inr rfl)
  · refine Setoid.eqvGen_le ?_
    rintro y z (rfl | rfl)
    · show R (G y) (G (f' y))
      by_cases hy : ∃ v, κ v = y
      · obtain ⟨v, rfl⟩ := hy
        rw [hf'κ, ← hFτ, ← hFτ]
        exact R.trans' (hGF _) (R.trans' (hτ v) (R.symm' (hGF _)))
      · simp only [not_exists] at hy
        rw [(hoff y hy).1, hGouter y fun p e => hy (inl p) e.symm,
          hGouter _ fun p e => hy (inr p) ?_]
        · exact StackedBox.rel_outside y
        · show K₂.cableStep N (inr (inl p)) = y
          rw [← e, K₂.cableStep_involutive]
    · show R (G y) (G (g₂ y))
      rcases y with v | w
      · exact StackedBox.rel_pairing v
      · exact StackedBox.rel_stack (PlanarMatching.stackSetoid_rel_upper E A w)
  · rintro (v | p | q) <;> exact .refl _

variable {R : Type*} [CommRing R] {a b d : R}

/-- The state sum of two joined cables as the states of the first, each stacked in the box of the
second. -/
theorem eval_join (w : TLCat.of d N ⟶ TLCat.of d N) :
    (join K₁ K₂).eval a b d N w = ∑ B : Finset (Fin K₁.numCrossings × Fin N × Fin N),
      a ^ (Fintype.card (Fin K₁.numCrossings × Fin N × Fin N) - B.card) * b ^ B.card *
          d ^ K₁.outerCircles B *
        K₂.eval a b d N (TL.diagram d (K₁.outerMatching hN B) ≫ w) := by
  induction (TL.basis d N N).mem_span w using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Preadditive.comp_add, mul_add, sum_add_distrib, hx, hy]
  | smul t x _ hx =>
    simp only [map_smul, Linear.comp_smul, smul_eq_mul, hx, mul_sum]
    exact sum_congr rfl fun B _ => by ring
  | mem _ hA =>
    obtain ⟨A, rfl⟩ := hA
    simp only [TL.basis_apply, eval, BoxSum.boxEval_diagram, TL.diagram_comp, map_smul,
      smul_eq_mul, BoxSum.boxSum, compl_empty, powerset_univ, card_univ, mul_sum]
    rw [← (gridSum K₁ K₂).finsetCongr.sum_comp, ← Equiv.sum_comp Finset.sumEquiv.toEquiv.symm,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun B₁ _ => sum_congr rfl fun B₂ _ => ?_
    simp only [Equiv.finsetCongr_apply, card_map]
    rw [show Finset.sumEquiv.toEquiv.symm (B₁, B₂) = B₁.disjSum B₂ from rfl,
      circles_join K₁ K₂ hN, card_disjSum, ← Fintype.card_congr (gridSum K₁ K₂), Fintype.card_sum]
    have h₁ := card_le_univ B₁
    have h₂ := card_le_univ B₂
    rw [show ∀ n m i j : ℕ, i ≤ n → j ≤ m → n + m - (i + j) = (n - i) + (m - j) from
      fun _ _ _ _ _ _ => by omega]
    · simp only [pow_add]
      ring
    · exact h₁
    · exact h₂

include hN in
/-- On what the caps kill from both sides the state sum of joined cables is the product of the
two, over that of a strand. -/
theorem eval_join_mul_strand
    {w : TLCat.of d N ⟶ TLCat.of d N}
    (hl : ∀ i, (TL.e d i : TLCat.of d N ⟶ TLCat.of d N) ≫ w = 0)
    (hr : ∀ i, w ≫ (TL.e d i : TLCat.of d N ⟶ TLCat.of d N) = 0) :
    (join K₁ K₂).eval a b d N w * strand.eval a b d N w =
      K₁.eval a b d N w * K₂.eval a b d N w := by
  classical
  have h₁ : ∀ B, TL.diagram d (K₁.outerMatching hN B) ≫ w =
      if K₁.outerMatching hN B = PlanarMatching.id N then w else 0 := fun B => by
    split_ifs with h
    · rw [h, TL.diagram_id, Category.id_comp]
    · obtain ⟨j, j', -, hj⟩ := PlanarMatching.exists_adjacent_top_of_ne_id _ h
      exact TL.diagram_comp_eq_zero hl _ hj
  have h₂ : ∀ B, w ≫ TL.diagram d (K₁.outerMatching hN B) =
      if K₁.outerMatching hN B = PlanarMatching.id N then w else 0 := fun B => by
    split_ifs with h
    · rw [h, TL.diagram_id, Category.comp_id]
    · obtain ⟨i, i', -, hi⟩ := PlanarMatching.exists_adjacent_of_ne_id _ h
      exact TL.comp_diagram_eq_zero hr _ hi
  rw [eval_join K₁ K₂ hN, K₁.eval_eq_sum hN, sum_mul, sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [h₁, h₂]
  split_ifs
  · ring
  · simp

end Canon.CutDiagram

end

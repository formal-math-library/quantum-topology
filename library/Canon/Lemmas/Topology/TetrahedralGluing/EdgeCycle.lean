/-
Rings of tetrahedra around an edge and their stars.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedExchange

/-!
# Rings around an edge

The tetrahedra around an edge form a cycle, walked by two involutions: across the faces opposite
one and across those opposite the other of the two further vertices.  A ring has the label `0`
and `1` for the ends of the edge; its star has two cones on each tetrahedron, the cone `(o, e)`
with the label `e` for the new vertex.  The smallest cycle, two tetrahedra glued twice, is
starred by a 1–4 move and a 3–2 move.
-/

open Equiv

namespace TetrahedralGluing

/-- The tetrahedra around an edge with their two kinds of neighbours. -/
structure EdgeCycle (O : Type) where
  /-- The neighbour across the face opposite the label `2`. -/
  left : O → O
  /-- The neighbour across the face opposite the label `3`. -/
  right : O → O
  /-- Left neighbours are mutual. -/
  left_left : ∀ o, left (left o) = o
  /-- Right neighbours are mutual. -/
  right_right : ∀ o, right (right o) = o
  /-- No tetrahedron is its own left neighbour. -/
  left_ne : ∀ o, left o ≠ o
  /-- No tetrahedron is its own right neighbour. -/
  right_ne : ∀ o, right o ≠ o
  /-- There is one cycle only. -/
  connected : ∀ S : Set O, S.Nonempty → (∀ o ∈ S, left o ∈ S ∧ right o ∈ S) → S = Set.univ

/-- The two ends of an edge as labels. -/
def endLabel (e : Fin 2) : Fin 4 :=
  e.castLE (by norm_num)

namespace Patch

variable {O : Type}

/-- The ring of a cycle of tetrahedra around an edge. -/
def ring (R : EdgeCycle O) : Patch O (O × Fin 2) where
  partner
    | .inl (o, c) => ![.inr (o, 0), .inr (o, 1), .inl (R.left o, 2), .inl (R.right o, 3)] c
    | .inr (o, e) => .inl (o, endLabel e)
  map
    | .inl (_, c) => if c.val < 2 then swap c 3 else 1
    | .inr (_, e) => swap (endLabel e) 3
  partner_partner x := by
    rcases x with ⟨o, c⟩ | ⟨o, e⟩
    · fin_cases c <;> simp [endLabel, R.left_left, R.right_right]
    · fin_cases e <;> simp [endLabel]
  partner_ne x := by
    rcases x with ⟨o, c⟩ | ⟨o, e⟩
    · fin_cases c <;> simp [R.left_ne, R.right_ne]
    · simp
  map_self x := by
    rcases x with ⟨o, c⟩ | ⟨o, e⟩
    · fin_cases c <;> simp [portLabel]
    · fin_cases e <;> simp [portLabel, endLabel]
  map_partner x := by
    rcases x with ⟨o, c⟩ | ⟨o, e⟩
    · fin_cases c <;> simp [endLabel]
    · fin_cases e <;> simp [endLabel]
  isLeft_port _ := rfl

/-- The star of the middle of the edge of a ring. -/
def edgeStar (R : EdgeCycle O) : Patch (O × Fin 2) (O × Fin 2) where
  partner
    | .inl ((o, e), c) => if c = endLabel e then .inr (o, e) else
        if c = endLabel (1 - e) then .inl ((o, 1 - e), endLabel e)
        else if c = 2 then .inl ((R.left o, e), 2) else .inl ((R.right o, e), 3)
    | .inr (o, e) => .inl ((o, e), endLabel e)
  map
    | .inl ((_, e), c) => if c = endLabel e then swap c 3 else
        if c = endLabel (1 - e) then swap 0 1 else 1
    | .inr (_, e) => swap (endLabel e) 3
  partner_partner x := by
    rcases x with ⟨⟨o, e⟩, c⟩ | ⟨o, e⟩
    · fin_cases e <;> fin_cases c <;> simp [endLabel, R.left_left, R.right_right]
    · fin_cases e <;> simp [endLabel]
  partner_ne x := by
    rcases x with ⟨⟨o, e⟩, c⟩ | ⟨o, e⟩
    · fin_cases e <;> fin_cases c <;> simp [endLabel, R.left_ne, R.right_ne]
    · simp
  map_self x := by
    rcases x with ⟨⟨o, e⟩, c⟩ | ⟨o, e⟩
    · fin_cases e <;> fin_cases c <;> simp [portLabel, endLabel]
    · fin_cases e <;> simp [portLabel, endLabel]
  map_partner x := by
    rcases x with ⟨⟨o, e⟩, c⟩ | ⟨o, e⟩
    · fin_cases e <;> fin_cases c <;> simp [endLabel]
    · fin_cases e <;> simp [endLabel]
  isLeft_port _ := rfl

/-- The marks of a ring: those of the two ends of the edge. -/
def ringMarks (p q : Prop) (c : O × Fin 4) : Prop :=
  c.2 = 0 ∧ p ∨ c.2 = 1 ∧ q

/-- The marks of the star: those of the ends, the new vertex unmarked. -/
def edgeStarMarks (p q : Prop) (c : (O × Fin 2) × Fin 4) : Prop :=
  c.2 ≠ endLabel c.1.2 ∧ ringMarks p q (c.1.1, c.2)

section Two

/-- The cycle of two tetrahedra glued twice. -/
def twoCycle : EdgeCycle (Fin 2) where
  left := swap 0 1
  right := swap 0 1
  left_left o := by simp
  right_right o := by simp
  left_ne := by decide
  right_ne := by decide
  connected S hS h := by
    obtain ⟨o, ho⟩ := hS
    refine Set.eq_univ_of_forall fun u => ?_
    obtain rfl | hne := eq_or_ne u o
    · exact ho
    · have := (h o ho).1
      have key : ∀ o u : Fin 2, u ≠ o → swap 0 1 o = u := by decide
      rwa [key o u hne] at this

/-- The ring of two after a 1–4 move on its second tetrahedron. -/
def twoRingCones : Patch (Fin 1 ⊕ Fin 4) (Fin 2 × Fin 2) where
  partner
    | .inl (.inl _, c) => ![.inr (0, 0), .inr (0, 1), .inl (.inr 2, 2), .inl (.inr 3, 3)] c
    | .inl (.inr a, c) => if c = a then ![.inr (1, 0), .inr (1, 1), .inl (.inl 0, 2), .inl (.inl 0, 3)] a
        else .inl (.inr c, a)
    | .inr (o, e) => if o = 0 then .inl (.inl 0, endLabel e) else .inl (.inr (endLabel e), endLabel e)
  map
    | .inl (.inl _, c) => if c.val < 2 then swap c 3 else 1
    | .inl (.inr a, c) => if c = a then (if a.val < 2 then swap a 3 else 1) else swap a c
    | .inr (_, e) => swap (endLabel e) 3
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port := by decide +kernel

/-- The corners of the ring of two and of its cones, by vertex: ends, link, new vertex. -/
def twoRingVertex : (Fin 1 ⊕ Fin 4) × Fin 4 → Fin 5
  | (.inl _, c) => c.castSucc
  | (.inr a, c) => if c = a then 4 else c.castSucc

/-- The second tetrahedron of the ring of two after the first. -/
def twoRingSplit : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun := ![.inl 0, .inr 0]
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv := by decide
  right_inv := by decide

/-- The ring of two after its 1–4 move, read around the edge. -/
def axisSplit : Fin 1 ⊕ Fin 4 ≃ Fin 2 ⊕ Fin 3 where
  toFun := Sum.elim (fun _ => .inr 0) ![.inl 0, .inl 1, .inr 1, .inr 2]
  invFun := Sum.elim ![.inr 0, .inr 1] ![.inl 0, .inr 2, .inr 3]
  left_inv := by decide
  right_inv := by decide

/-- The star of two, read as two cones and two tetrahedra with a common face. -/
def faceSplit : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun x := if x.1 = 1 then .inl x.2 else .inr (1 - x.2)
  invFun := Sum.elim (fun e => (1, e)) fun i => (0, 1 - i)
  left_inv := by decide
  right_inv := by decide

/-- A permutation of four labels given by its values. -/
def labelPerm (f g : Fin 4 → Fin 4) (h : ∀ c, g (f c) = c) (h' : ∀ c, f (g c) = c) :
    Perm (Fin 4) :=
  ⟨f, g, h, h'⟩

/-- The labels around the edge of the ring of two after its 1–4 move. -/
def axisLabel : Fin 1 ⊕ Fin 4 → Perm (Fin 4) :=
  Sum.elim (fun _ => labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide))
    ![1, 1, labelPerm ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide),
      labelPerm ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)]

/-- The labels of the star of two at the common face of its two cones. -/
def faceLabel (x : Fin 2 × Fin 2) : Perm (Fin 4) :=
  if x.1 = 1 then 1 else if x.2 = 1 then
    labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)
  else labelPerm ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)

/-- The vertices of the five vertices of a move, in the ring of two. -/
def axisVertex : Fin 5 → Fin 5 :=
  ![4, 2, 3, 0, 1]

/-- The ring of two tetrahedra is exchanged for its star. -/
theorem markedEquivalent_twoCycle (p q : Prop) :
    (ring twoCycle).MarkedEquivalent (ringMarks p q) (edgeStar twoCycle) (edgeStarMarks p q) := by
  let μ : Fin 5 → Prop := ![p, q, False, False, False]
  have hone : ∀ (τ : Type) (C : Context τ (Fin 4)) (m : τ × Fin 4 → Prop),
      (Nonempty (Fin 1) → Nonempty τ) → TetrahedralGluing.MarkedEquivalent
        (tetrahedron.withMarks C m fun c => μ (oneVertex c))
        (coneTetrahedra.withMarks C m fun c => μ (fourVertex c)) := fun τ C m hτ =>
    have := hτ inferInstance
    Relation.EqvGen.rel _ _ (.oneFour C m μ (by simp [μ]))
  have hthree : threeBipyramid.MarkedEquivalent (fun c => μ (axisVertex (threeVertex c)))
      twoBipyramid fun c => μ (axisVertex (twoVertex c)) := fun τ C m =>
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.twoThree C m fun i => μ (axisVertex i)))
  have h1 := MarkedEquivalent.inside
    (P₀ := (ring twoCycle).relabelled twoRingSplit fun _ => 1) (Q₀ := twoRingCones)
    (fun τ C => exists_assemble_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) C) hone fun c => μ c.2.castSucc
  have h2 := MarkedEquivalent.inside
    (P₀ := twoRingCones.relabelled axisSplit axisLabel)
    (Q₀ := (edgeStar twoCycle).relabelled faceSplit faceLabel)
    (fun τ C => exists_assemble_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) C) (fun τ C m _ => hthree τ C m) fun c => μ (twoRingVertex (.inr (endLabel c.1), c.2))
  have m0 : (fun c : Fin 2 × Fin 4 => ringMarks p q c) = fun c => μ c.2.castSucc := by
    funext c
    obtain ⟨o, c⟩ := c
    fin_cases c <;> simp [ringMarks, μ]
  have m3 : (fun c : (Fin 2 × Fin 2) × Fin 4 => edgeStarMarks p q c) = fun c =>
      μ (if c.2 = endLabel c.1.2 then 4 else c.2.castSucc) := by
    funext c
    obtain ⟨⟨o, e⟩, c⟩ := c
    fin_cases e <;> fin_cases c <;> simp [edgeStarMarks, ringMarks, endLabel, μ]
  change MarkedEquivalent _ (fun c => ringMarks p q c) _ fun c => edgeStarMarks p q c
  rw [m0, m3]
  refine ((markedEquivalent_relabelled _ twoRingSplit (fun _ => 1) _).trans ?_).trans
    (markedEquivalent_relabelled _ faceSplit faceLabel _).symm
  have a1 : ∀ c : (Fin 1 ⊕ Fin 1) × Fin 4, ((twoRingSplit.symm c.1, (1 : Perm (Fin 4))⁻¹ c.2) :
      Fin 2 × Fin 4).2.castSucc = Sum.elim (fun _ => c.2.castSucc)
        (fun i => oneVertex (i, c.2)) c.1 := by decide +kernel
  have a2 : ∀ c : (Fin 1 ⊕ Fin 4) × Fin 4,
      Sum.elim (fun _ => c.2.castSucc) (fun a => fourVertex (a, c.2)) c.1 = twoRingVertex c := by
    decide +kernel
  have a3 : ∀ c : (Fin 2 ⊕ Fin 3) × Fin 4,
      Sum.elim (fun e => twoRingVertex (.inr (endLabel e), c.2))
          (fun i => axisVertex (threeVertex (i, c.2))) c.1 =
        twoRingVertex (axisSplit.symm c.1, (axisLabel (axisSplit.symm c.1))⁻¹ c.2) := by
    decide +kernel
  have a4 : ∀ c : (Fin 2 ⊕ Fin 2) × Fin 4,
      Sum.elim (fun e => twoRingVertex (.inr (endLabel e), c.2))
          (fun i => axisVertex (twoVertex (i, c.2))) c.1 =
        let x := (faceSplit.symm c.1, (faceLabel (faceSplit.symm c.1))⁻¹ c.2)
        if x.2 = endLabel x.1.2 then 4 else x.2.castSucc := by
    decide +kernel
  have b1 : (fun c : (Fin 1 ⊕ Fin 1) × Fin 4 =>
      μ ((twoRingSplit.symm c.1, (1 : Perm (Fin 4))⁻¹ c.2) : Fin 2 × Fin 4).2.castSucc) =
      fun c => Sum.elim (fun _ => μ c.2.castSucc) (fun i => μ (oneVertex (i, c.2))) c.1 := by
    funext c
    rw [a1 c]
    rcases c with ⟨g | i, a⟩ <;> rfl
  have b2 : (fun c : (Fin 1 ⊕ Fin 4) × Fin 4 =>
      Sum.elim (fun _ => μ c.2.castSucc) (fun a => μ (fourVertex (a, c.2))) c.1) =
      fun c => μ (twoRingVertex c) := by
    funext c
    rw [← a2 c]
    rcases c with ⟨g | i, a⟩ <;> rfl
  have b3 : (fun c : (Fin 2 ⊕ Fin 3) × Fin 4 => Sum.elim
      (fun e => μ (twoRingVertex (.inr (endLabel e), c.2)))
        (fun i => μ (axisVertex (threeVertex (i, c.2)))) c.1) = fun c =>
      μ (twoRingVertex (axisSplit.symm c.1, (axisLabel (axisSplit.symm c.1))⁻¹ c.2)) := by
    funext c
    rw [← a3 c]
    rcases c with ⟨g | i, a⟩ <;> rfl
  have b4 : (fun c : (Fin 2 ⊕ Fin 2) × Fin 4 => Sum.elim
      (fun e => μ (twoRingVertex (.inr (endLabel e), c.2)))
        (fun i => μ (axisVertex (twoVertex (i, c.2)))) c.1) = fun c =>
      let x := (faceSplit.symm c.1, (faceLabel (faceSplit.symm c.1))⁻¹ c.2)
      μ (if x.2 = endLabel x.1.2 then 4 else x.2.castSucc) := by
    funext c
    show _ = μ _
    rw [← a4 c]
    rcases c with ⟨g | i, a⟩ <;> rfl
  rw [b2, ← b1] at h1
  rw [b3, b4] at h2
  exact (h1.trans (markedEquivalent_relabelled _ axisSplit axisLabel _)).trans h2

end Two

end Patch

end TetrahedralGluing

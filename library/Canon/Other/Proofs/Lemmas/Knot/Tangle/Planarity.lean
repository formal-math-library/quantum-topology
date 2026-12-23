import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SurfaceCycles

/-!
# States of planar tangle codes

In every state of a tangle code the arcs pair the boundary points. When the code is planar the
edges have a checkerboard colouring, and the arcs of a state do not cross.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

variable {b : ℕ} (D : UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings))

/-- Round the rim the turn is one step backwards. -/
theorem turn_inr (i : Fin b) : D.turn (Sum.inr i) = Sum.inr ((finRotate b).symm i) := by
  have : NeZero b := ⟨i.pos.ne'⟩
  refine congrArg Sum.inr (((finRotate b).symm_apply_eq).2 (Fin.ext ?_)).symm
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
  rw [show (i : ℕ) + (b - 1) + 1 = i + b by have := i.pos; omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

/-- The places where edges end: slots and boundary points. -/
abbrev Place : Type := (Fin D.numCrossings × Fin 4) ⊕ Fin b

theorem smoothPartner_involutive : Function.Involutive (D.smoothPartner B) := by
  rintro (⟨c, s⟩ | i)
  · by_cases h : c ∈ B <;>
      simp only [smoothPartner, h, if_true, if_false, inl.injEq, Prod.mk.injEq, true_and] <;>
      revert s <;> decide
  · rfl

theorem smoothPartner_inl_ne (x : Fin D.numCrossings × Fin 4) :
    D.smoothPartner B (inl x) ≠ inl x := by
  obtain ⟨c, s⟩ := x
  by_cases h : c ∈ B <;>
    simp only [smoothPartner, h, if_true, if_false, ne_eq, inl.injEq, Prod.mk.injEq, true_and] <;>
    revert s <;> decide

theorem smoothPartner_eq_self_iff {x : D.Place} : D.smoothPartner B x = x ↔ ∃ i, x = inr i := by
  rcases x with x | i
  · simp [D.smoothPartner_inl_ne B x]
  · simp [smoothPartner]

/-- The relation whose classes are the arcs and circles of a state. -/
abbrev stateSetoid : Setoid D.Place :=
  generatedSetoid D.edge (D.smoothPartner B)

theorem mem_stateClass_iff {x y : D.Place} :
    y ∈ closureUnder D.edge (D.smoothPartner B) x ↔ D.stateSetoid B x y :=
  mem_closureUnder_iff D.edge.injective (D.smoothPartner_involutive B).injective

theorem stateJoins_iff {i j : Fin b} :
    D.StateJoins B i j ↔ i ≠ j ∧ D.stateSetoid B (inr i) (inr j) :=
  and_congr Iff.rfl (D.mem_stateClass_iff B)

/-- Every boundary point is joined by an arc of the state to exactly one other. -/
theorem existsUnique_stateJoins (i : Fin b) : ∃! j, D.StateJoins B i j := by
  obtain ⟨y, ⟨hne, hend, hy⟩, huniq⟩ := Gluing.existsUnique_end (p := D.edge) D.edge_edge
    (D.smoothPartner_involutive B) (fun x h => absurd h (D.edge_ne x))
    (x := (inr i : D.Place)) (.inr rfl)
  obtain ⟨j, rfl⟩ := (D.smoothPartner_eq_self_iff B).1 (hend.resolve_left (D.edge_ne y))
  refine ⟨j, (D.stateJoins_iff B).2 ⟨fun h => hne (by rw [h]), hy⟩, fun k hk => ?_⟩
  obtain ⟨hik, hk⟩ := (D.stateJoins_iff B).1 hk
  exact inr_injective (huniq (inr k) ⟨fun h => hik (inr_injective h).symm, .inr rfl, hk⟩)

instance (i : Fin b) : DecidablePred (D.StateJoins B i) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The other end of the arc of a state at a boundary point. -/
def stateOtherEnd (i : Fin b) : Fin b :=
  Fintype.choose (D.StateJoins B i) (D.existsUnique_stateJoins B i)

theorem stateJoins_stateOtherEnd (i : Fin b) : D.StateJoins B i (D.stateOtherEnd B i) :=
  Fintype.choose_spec _ (D.existsUnique_stateJoins B i)

theorem stateOtherEnd_eq_iff {i j : Fin b} : D.stateOtherEnd B i = j ↔ D.StateJoins B i j :=
  ⟨fun h => h ▸ D.stateJoins_stateOtherEnd B i,
    fun h => (D.existsUnique_stateJoins B i).unique (D.stateJoins_stateOtherEnd B i) h⟩

theorem stateOtherEnd_stateOtherEnd (i : Fin b) :
    D.stateOtherEnd B (D.stateOtherEnd B i) = i := by
  obtain ⟨hne, h⟩ := (D.stateJoins_iff B).1 (D.stateJoins_stateOtherEnd B i)
  exact (D.stateOtherEnd_eq_iff B).2 ((D.stateJoins_iff B).2 ⟨hne.symm, .symm _ _ h⟩)

theorem stateOtherEnd_ne (i : Fin b) : D.stateOtherEnd B i ≠ i :=
  (D.stateJoins_stateOtherEnd B i).1.symm

theorem stateSetoid_inr_iff {i j : Fin b} :
    D.stateSetoid B (inr i) (inr j) ↔ j = i ∨ j = D.stateOtherEnd B i := by
  constructor
  · intro h
    refine (em (j = i)).imp_right fun hji => ?_
    exact ((D.stateOtherEnd_eq_iff B).2 ((D.stateJoins_iff B).2 ⟨Ne.symm hji, h⟩)).symm
  · rintro (rfl | rfl)
    exacts [.refl _, ((D.stateJoins_iff B).1 (D.stateJoins_stateOtherEnd B i)).2]

section Planar

/-- The vertices of the surface of a code: the crossings and, if there are boundary points, one
vertex outside the disc. -/
abbrev SurfaceVertex : Type := Fin D.numCrossings ⊕ PLift (0 < b)

/-- The vertex at which a place lies. -/
def vertexOf : D.Place → D.SurfaceVertex :=
  Sum.map Prod.fst fun i => ⟨i.pos⟩

theorem vertexOf_turn (x : D.Place) : D.vertexOf (D.turn x) = D.vertexOf x := by
  rcases x with x | i <;> rfl

theorem vertexOf_surjective : Function.Surjective D.vertexOf := by
  rintro (c | h)
  · exact ⟨inl (c, 0), rfl⟩
  · exact ⟨inr ⟨0, h.down⟩, rfl⟩

theorem turn_injective : Function.Injective D.turn := by
  rintro (x | i) (y | j) h <;> simp only [turn, inl.injEq, reduceCtorEq, inr.injEq,
    Prod.mk.injEq, add_left_inj, Fin.ext_iff] at h ⊢
  · exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · have hb := i.pos
    have key : ∀ k : Fin b, ((k : ℕ) + (b - 1)) % b =
        if (k : ℕ) = 0 then b - 1 else (k : ℕ) - 1 := by
      intro k
      have := k.isLt
      split_ifs with hk
      · rw [hk, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [key i, key j] at h
    have := i.isLt
    have := j.isLt
    split_ifs at h <;> omega

theorem card_place : Fintype.card D.Place = 4 * D.numCrossings + b := by
  simp [Fintype.card_sum, mul_comm]

variable {D}

/-- On a planar code every cycle of edges modulo two is the boundary of a set of faces, given as
a function of places. -/
theorem IsPlanar.exists_faceFunction (hD : D.IsPlanar) {g : D.Place → ZMod 2}
    (hg : ∀ x, g (D.edge x) = g x) (hcross : ∀ c, ∑ s, g (inl (c, s)) = 0)
    (hrim : ∑ i, g (inr i) = 0) :
    ∃ F : D.Place → ZMod 2,
      (∀ x, F (D.turn x) = F x + g x) ∧ ∀ x, F (D.edge x) = F x + g x := by
  classical
  have hV : 2 * Fintype.card D.SurfaceVertex =
      2 * D.numCrossings + if b = 0 then 0 else 2 := by
    rcases Nat.eq_zero_or_pos b with h | h
    · have : IsEmpty (PLift (0 < b)) := ⟨fun p => by have := p.down; omega⟩
      simp [h]
    · have : Unique (PLift (0 < b)) := { default := ⟨h⟩, uniq := fun ⟨_⟩ => rfl }
      simp [h.ne', Fintype.card_sum]
      omega
  have hφ : Function.Injective fun x => D.turn (D.edge x) :=
    D.turn_injective.comp D.edge.injective
  have hEuler : 2 * Nat.card (Quotient (generatedSetoid (D.turn ∘ D.edge) id)) +
      2 * Fintype.card D.SurfaceVertex =
        Fintype.card D.Place + 4 * Nat.card (Quotient (generatedSetoid D.edge D.turn)) := by
    have h := hD
    rw [IsPlanar, numFaces, numClassesUnder_eq_card_quotient hφ Function.injective_id,
      numClassesUnder_eq_card_quotient D.edge.injective D.turn_injective] at h
    rw [hV, card_place]
    have : generatedSetoid (D.turn ∘ D.edge) id = generatedSetoid (fun x => D.turn (D.edge x)) id :=
      rfl
    rw [this]
    omega
  obtain ⟨f, hf⟩ := SurfaceMap.exists_faceBoundary_eq D.edge_edge D.edge_ne D.turn_injective
    D.vertexOf_surjective D.vertexOf_turn hEuler hg (fun w => by
      rcases w with c | h
      · rw [← hcross c, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp [vertexOf]
      · rw [← hrim, Finset.sum_filter, Fintype.sum_sum_type]
        simp [vertexOf])
  refine ⟨fun x => f (Quotient.mk'' x), fun x => ?_, fun x => ?_⟩
  · rw [← hf x]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · have h : (Quotient.mk'' (D.turn (D.edge x)) : Quotient (generatedSetoid (D.turn ∘ D.edge) id)) =
        Quotient.mk'' x :=
      Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    have := hf (D.edge x)
    rw [h, hg x] at this
    rw [← this, add_comm (f (Quotient.mk'' (D.edge x))), ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]

theorem even_card (D : UnorientedVirtualTangleDiagram b) : Even b := by
  classical
  obtain ⟨m, hm⟩ : 2 ∣ Fintype.card D.Place :=
    ⟨_, (SurfaceMap.finrank_edgeChains D.edge_edge D.edge_ne).symm⟩
  rw [card_place] at hm
  exact ⟨m - 2 * D.numCrossings, by omega⟩

/-- A planar code has a checkerboard colouring: going round a vertex or along an edge changes the
colour. -/
theorem IsPlanar.exists_colouring (hD : D.IsPlanar) :
    ∃ col : D.Place → Bool, (∀ x, col (D.turn x) = !col x) ∧ ∀ x, col (D.edge x) = !col x := by
  obtain ⟨F, hturn, hedge⟩ := hD.exists_faceFunction (g := fun _ => 1) (fun _ => rfl)
    (fun _ => by decide) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
      exact ZMod.natCast_eq_zero_iff_even.2 D.even_card)
  have key : ∀ a : ZMod 2, decide (a + 1 = 1) = !decide (a = 1) := by decide
  exact ⟨fun x => decide (F x = 1), fun x => by simp only [hturn, key], fun x => by
    simp only [hedge, key]⟩

/-- The arcs of a state do not cross when every cycle of edges modulo two bounds a set of faces,
given as a function of places. -/
theorem stateOtherEnd_noncrossing_of_faceFunction
    (hD : ∀ g : D.Place → ZMod 2, (∀ x, g (D.edge x) = g x) →
      (∀ c, ∑ s, g (inl (c, s)) = 0) → ∑ i, g (inr i) = 0 →
      ∃ F : D.Place → ZMod 2,
        (∀ x, F (D.turn x) = F x + g x) ∧ ∀ x, F (D.edge x) = F x + g x)
    (B : Finset (Fin D.numCrossings)) (i j : Fin b) (h₁ : i < j) (h₂ : j < D.stateOtherEnd B i) :
    ¬ D.stateOtherEnd B i < D.stateOtherEnd B j := by
  classical
  intro h₃
  set i' := D.stateOtherEnd B i
  set j' := D.stateOtherEnd B j
  let g : D.Place → ZMod 2 := fun x => if D.stateSetoid B (inr i) x then 1 else 0
  have hstep : ∀ x, g (D.edge x) = g x ∧ g (D.smoothPartner B x) = g x := fun x =>
    ⟨if_congr ⟨fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ (.inl rfl))),
        fun h => .trans _ _ _ h (.rel _ _ (.inl rfl))⟩ rfl rfl,
      if_congr ⟨fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ (.inr rfl))),
        fun h => .trans _ _ _ h (.rel _ _ (.inr rfl))⟩ rfl rfl⟩
  have hrim : ∀ k, g (inr k) = if k = i ∨ k = i' then 1 else 0 := fun k =>
    if_congr (D.stateSetoid_inr_iff B) rfl rfl
  obtain ⟨F, hturn, hedge⟩ := hD g (fun x => (hstep x).1)
    (fun c => by
      have hp := fun s => (hstep (inl (c, s))).2
      by_cases hc : c ∈ B
      · have h0 := hp 0
        have h1 := hp 1
        simp only [smoothPartner, hc, if_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        simp [Fin.sum_univ_four, ← h0, ← h1]
        grind
      · have h0 := hp 0
        have h2 := hp 2
        simp only [smoothPartner, hc, if_false, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
        simp [Fin.sum_univ_four, ← h0, ← h2]
        grind)
    (by
      simp only [hrim, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_one]
      rw [show (Finset.univ.filter fun k => k = i ∨ k = i') = {i, i'} by ext; simp,
        Finset.card_pair (D.stateOtherEnd_ne B i).symm]
      decide)
  -- along the arc at `j` the sides are never separated
  have hj : ∀ x y, D.stateSetoid B x y →
      (D.stateSetoid B (inr j) x → F x = F y) ∧ (D.stateSetoid B (inr j) y → F x = F y) := by
    have hg : ∀ x, D.stateSetoid B (inr j) x → g x = 0 := by
      refine fun x hx => if_neg fun hi => ?_
      rcases (D.stateSetoid_inr_iff B).1 (.trans _ _ _ hi (.symm _ _ hx)) with h | h
      · exact h₁.ne' h
      · exact h₂.ne h
    have hs : ∀ x, D.stateSetoid B (inr j) x → F (D.smoothPartner B x) = F x := by
      rintro (⟨c, s⟩ | k) hx
      · have hx' : D.stateSetoid B (inr j) (D.smoothPartner B (inl (c, s))) :=
          .trans _ _ _ hx (.rel _ _ (.inr rfl))
        have ht : D.smoothPartner B (inl (c, s)) = D.turn (inl (c, s)) ∨
            D.turn (D.smoothPartner B (inl (c, s))) = inl (c, s) := by
          by_cases hc : c ∈ B <;>
            simp only [smoothPartner, turn, hc, if_true, if_false, inl.injEq, Prod.mk.injEq,
              true_and] <;>
            clear hx hx' <;> revert s <;> decide
        rcases ht with ht | ht
        · rw [ht, hturn, hg _ hx, add_zero]
        · calc F (D.smoothPartner B (inl (c, s)))
              = F (D.turn (D.smoothPartner B (inl (c, s)))) := by
                rw [hturn, hg _ hx', add_zero]
            _ = _ := by rw [ht]
      · rfl
    intro x y h
    induction h with
    | rel x y h =>
      have hxy : ∀ hx : D.stateSetoid B (inr j) x, F x = F y := by
        intro hx
        rcases h with rfl | rfl
        · rw [hedge, hg _ hx, add_zero]
        · rw [hs _ hx]
      exact ⟨hxy, fun hy => hxy (.trans _ _ _ hy (.symm _ _ (.rel _ _ h)))⟩
    | refl x => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨fun hy => (ih.2 hy).symm, fun hx => (ih.1 hx).symm⟩
    | trans x y z hxy hyz ih ih' =>
      exact ⟨fun hx => (ih.1 hx).trans (ih'.1 (.trans _ _ _ hx hxy)),
        fun hz => (ih.2 (.trans _ _ _ hz (.symm _ _ hyz))).trans (ih'.2 hz)⟩
  have hjj : F (inr j) = F (inr j') :=
    (hj _ _ ((D.stateSetoid_inr_iff B).2 (.inr rfl))).1 (.refl _)
  -- round the rim they are separated by the one end `i'`
  have hround : ∀ k : ℕ, (hk : (j : ℕ) + k < b) →
      F (inr ⟨j + k, hk⟩) = F (inr j) + if (i' : ℕ) ≤ j + k then 1 else 0 := by
    intro k
    induction k with
    | zero => intro hk; simp [show ¬ (i' : ℕ) ≤ j by exact Nat.not_le.2 h₂]
    | succ k ih =>
      intro hk
      have ht : D.turn (inr ⟨j + (k + 1), hk⟩) = inr ⟨j + k, by omega⟩ := by
        simp only [turn, inr.injEq, Fin.mk.injEq]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have := hturn (inr ⟨j + (k + 1), hk⟩)
      rw [ht, ih (by omega), hrim] at this
      have hne : (⟨j + (k + 1), hk⟩ : Fin b) ≠ i := fun h => by
        have := congrArg Fin.val h
        simp only at this
        omega
      simp only [hne, false_or, Fin.ext_iff] at this
      generalize F (inr ⟨j + (k + 1), hk⟩) = u at this ⊢
      generalize F (inr j) = w at this ⊢
      split_ifs at this ⊢ <;> first | omega | (revert this u w; decide)
  have h := hround (j' - j) (by omega)
  rw [if_pos (by omega), show (⟨j + (j' - j), _⟩ : Fin b) = j' from Fin.ext (by simp; omega),
    ← hjj] at h
  exact one_ne_zero (left_eq_add.1 h)

/-- The arcs of a state of a planar code do not cross. -/
theorem IsPlanar.stateOtherEnd_noncrossing (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings))
    (i j : Fin b) (h₁ : i < j) (h₂ : j < D.stateOtherEnd B i) :
    ¬ D.stateOtherEnd B i < D.stateOtherEnd B j :=
  stateOtherEnd_noncrossing_of_faceFunction (fun _ hg hc hr => hD.exists_faceFunction hg hc hr)
    B i j h₁ h₂

end Planar

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- On a planar code every cycle of edges modulo two is the boundary of a set of faces, given as
a function of slots. -/
theorem IsPlanar.exists_faceFunction (hD : D.IsPlanar) {g : Fin D.numCrossings × Fin 4 → ZMod 2}
    (hg : ∀ x, g (D.edge x) = g x) (hcross : ∀ c, ∑ s, g (c, s) = 0) :
    ∃ F : Fin D.numCrossings × Fin 4 → ZMod 2,
      (∀ x, F (D.turn x) = F x + g x) ∧ ∀ x, F (D.edge x) = F x + g x := by
  classical
  have ht : Function.Injective D.turn := fun x y h => by
    simpa [turn, Prod.ext_iff] using h
  have hφ : Function.Injective fun x => D.turn (D.edge x) := ht.comp D.edge.injective
  obtain ⟨f, hf⟩ := SurfaceMap.exists_faceBoundary_eq D.edge_edge D.edge_ne ht
    (v := Prod.fst) (fun c => ⟨(c, 0), rfl⟩) (fun x => rfl) (by
      have h := hD
      rw [IsPlanar, numFaces, numClassesUnder_eq_card_quotient hφ Function.injective_id,
        numClassesUnder_eq_card_quotient D.edge.injective ht] at h
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [show generatedSetoid (D.turn ∘ D.edge) id =
        generatedSetoid (fun x => D.turn (D.edge x)) id from rfl]
      omega) hg (fun c => by
      rw [← hcross c, Finset.sum_filter, Fintype.sum_prod_type,
        Fintype.sum_eq_single c fun c' hc' => by simp [hc']]
      simp)
  refine ⟨fun x => f (Quotient.mk'' x), fun x => ?_, fun x => ?_⟩
  · rw [← hf x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · have h : (Quotient.mk'' (D.turn (D.edge x)) : Quotient (generatedSetoid (D.turn ∘ D.edge) id)) =
        Quotient.mk'' x :=
      Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    have := hf (D.edge x)
    rw [h, hg x] at this
    rw [← this, add_comm (f (Quotient.mk'' (D.edge x))), ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]

end Canon.UnorientedDiagram

import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.GaussMoves

/-!
# Moves of Gauss diagrams lift to codes

If the Gauss diagrams of two codes are related by a second or a third move, then so are the codes,
planar or not. Together with `Canon.Lemmas.Knot.GaussMoves` this says that for these two moves
nothing is lost in passing to Gauss diagrams.
-/

namespace Canon

/-- The code drawn from a Gauss diagram follows its circles. -/
theorem GaussDiagram.gaussDiagram_toLinkDiagram_next (G : GaussDiagram)
    (v : Fin G.numArrows × Bool) : G.toLinkDiagram.gaussDiagram.next v = G.next v := by
  show G.toLinkDiagram.visitOfSlot (G.edgeFun (G.outEnd v)) = G.next v
  refine (congrArg G.toLinkDiagram.visitOfSlot (G.edgeFun_outEnd v)).trans ?_
  exact LinkDiagram.visitOfSlot_inSlot G.toLinkDiagram _ _

/-- The code drawn from a Gauss diagram has that Gauss diagram. -/
theorem GaussDiagram.gaussDiagram_toLinkDiagram_eq (G : GaussDiagram) :
    G.toLinkDiagram.gaussDiagram = G := by
  obtain ⟨n, m, next, pos⟩ := G
  exact congrArg (fun p => GaussDiagram.mk n m p pos)
    (Equiv.ext fun v => GaussDiagram.gaussDiagram_toLinkDiagram_next ⟨n, m, next, pos⟩ v)

namespace LinkDiagram

variable {D D' : LinkDiagram}

/-- An edge runs from the exit of a visit to the entrance of the next one. -/
theorem edge_exit (v : Fin D.numCrossings × Bool) :
    D.edge (v.1, D.outSlot v.1 v.2) =
      ((D.gaussDiagram.next v).1, D.inSlot (D.gaussDiagram.next v).1 (D.gaussDiagram.next v).2) :=
  D.edge_outSlot v.1 v.2

/-- The edge from a visit to the next one, with both visits named. -/
theorem edge_of_next {v w : Fin D.numCrossings × Bool} (h : D.gaussDiagram.next v = w) :
    D.edge (v.1, D.outSlot v.1 v.2) = (w.1, D.inSlot w.1 w.2) ∧
      D.edge (w.1, D.inSlot w.1 w.2) = (v.1, D.outSlot v.1 v.2) := by
  have h' := (edge_exit v).trans
    (congrArg (fun y : Fin D.numCrossings × Bool => (y.1, D.inSlot y.1 y.2)) h)
  exact ⟨h', (congrArg D.edge h').symm.trans (D.edge_edge _)⟩

/-- Rubbing out arrows erases the crossings of the code. -/
theorem isErasure_of_gaussDiagram {S : Finset (Fin D.numCrossings)}
    (h : D.gaussDiagram.IsErasure D'.gaussDiagram S) :
    ∃ e, D.IsErasure S D'.toUnorientedDiagram e ∧
      ∀ x, D'.isPositive x = D.isPositive (e x) := by
  obtain ⟨hc, e, hr, hs, hn⟩ := h
  let e' : Fin D'.numCrossings → Fin D.numCrossings := e
  have hs' : ∀ x, D'.isPositive x = D.isPositive (e' x) := hs
  refine ⟨e', ⟨e.injective, hr, fun x => ?_,
    (D'.numCircles_gaussDiagram.symm.trans hc).trans D.numCircles_gaussDiagram⟩, hs'⟩
  rw [UnorientedDiagram.mem_closureUnder_passThrough_iff]
  have hout : ∀ v : Fin D'.numCrossings × Bool,
      D'.outSlot v.1 v.2 = D.outSlot (e' v.1) v.2 ∧ D'.inSlot v.1 v.2 = D.inSlot (e' v.1) v.2 :=
    fun v => ⟨by simp [outSlot, hs'], by simp [inSlot, hs']⟩
  have key : ∀ v : Fin D'.numCrossings × Bool,
      UnorientedDiagram.throughSetoid D.toUnorientedDiagram S
        (Prod.map e' id (v.1, D'.outSlot v.1 v.2))
        (Prod.map e' id ((D'.gaussDiagram.next v).1,
          D'.inSlot (D'.gaussDiagram.next v).1 (D'.gaussDiagram.next v).2)) := by
    intro v
    obtain ⟨k, hk, hk', hj⟩ := hn v
    let f : ℕ → Fin D.numCrossings × Bool := fun j => D.gaussDiagram.next^[j] (Prod.map e' id v)
    have step : ∀ j, j < k → UnorientedDiagram.throughSetoid D.toUnorientedDiagram S
        ((f 0).1, D.outSlot (f 0).1 (f 0).2) ((f (j + 1)).1, D.inSlot (f (j + 1)).1 (f (j + 1)).2) := by
      intro j
      induction j with
      | zero => exact fun _ => .rel _ _ (Or.inl (edge_exit (f 0)))
      | succ j ih =>
        intro hjk
        refine .trans _ _ _ (ih (by omega)) (.trans _ ((f (j + 1)).1,
          D.outSlot (f (j + 1)).1 (f (j + 1)).2) _ (.rel _ _ (Or.inr ?_)) (.rel _ _ (Or.inl ?_)))
        · have hS : (f (j + 1)).1 ∈ S := hj (j + 1) (by omega) hjk
          rw [UnorientedDiagram.passThrough, if_pos hS, ← D.opposite_outSlot,
            D.opposite_involutive]
        · rw [show f (j + 1 + 1) = D.gaussDiagram.next (f (j + 1)) from
            Function.iterate_succ_apply' _ _ _]
          exact edge_exit _
    have := step (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk, show f k = Prod.map e' id (D'.gaussDiagram.next v) from hk'] at this
    simp only [Prod.map, id, (hout v).1, (hout (D'.gaussDiagram.next v)).2]
    exact this
  have hx := D'.eq_slot_of_isOutgoing x
  cases ho : D'.isOutgoing x <;> rw [ho] at hx
  · rw [if_neg Bool.false_ne_true] at hx
    obtain ⟨w, hw⟩ := D'.gaussDiagram.next.surjective (D'.visitOfSlot x)
    change Fin D'.numCrossings × Bool at w
    have he : D'.edge x = (w.1, D'.outSlot w.1 w.2) :=
      (congrArg D'.edge hx).trans (edge_of_next hw).2
    have hin := (congrArg (fun y : Fin D'.numCrossings × Bool => (y.1, D'.inSlot y.1 y.2)) hw).trans
      hx.symm
    rw [he]
    exact .symm _ _ ((congrArg (fun y => UnorientedDiagram.throughSetoid D.toUnorientedDiagram S
      (Prod.map e' id (w.1, D'.outSlot w.1 w.2)) (Prod.map e' id y)) hin).mp (key w))
  · rw [if_pos rfl] at hx
    rw [show D'.edge x = _ from (congrArg D'.edge hx).trans (edge_exit (D'.visitOfSlot x))]
    conv => arg 1; rw [hx]
    exact key (D'.visitOfSlot x)

/-- Two neighbours on a circle are the ends of an edge. -/
theorem edge_of_areAdjacent {a a' : Fin D.numCrossings} {b b' : Bool}
    (h : D.gaussDiagram.AreAdjacent (a, b) (a', b')) :
    D.edge (a, D.outSlot a b) = (a', D.inSlot a' b') ∨
      D.edge (a, D.inSlot a b) = (a', D.outSlot a' b') := by
  rcases h with h | h
  · exact Or.inl (edge_of_next h).1
  · exact Or.inr (edge_of_next h).2

/-- A second move of Gauss diagrams is a second Reidemeister move of the codes. -/
theorem isReidemeisterTwo_of_gaussDiagram (h : D.gaussDiagram.IsSecondMove D'.gaussDiagram) :
    D.IsReidemeisterTwo D' := by
  obtain ⟨a, a', hne, hs, ht, hh, he⟩ := h
  change Fin D.numCrossings at a a'
  obtain ⟨e, he, hsign⟩ := isErasure_of_gaussDiagram he
  have hp : D.isPositive a' = !D.isPositive a := by
    have : D.isPositive a ≠ D.isPositive a' := hs
    cases hq : D.isPositive a <;> simp_all
  obtain ⟨x, hx, hex⟩ : ∃ x : Fin 4, (x = 1 ∨ x = 3) ∧ D.edge (a, x) = (a', x) := by
    rcases edge_of_areAdjacent ht with h | h
    · exact ⟨D.outSlot a true, by cases hq : D.isPositive a <;> simp [outSlot, hq],
        h.trans (by cases hq : D.isPositive a <;> simp [inSlot, outSlot, hp, hq])⟩
    · exact ⟨D.inSlot a true, by cases hq : D.isPositive a <;> simp [inSlot, hq],
        h.trans (by cases hq : D.isPositive a <;> simp [inSlot, outSlot, hp, hq])⟩
  obtain ⟨y, hy, hey⟩ : ∃ y : Fin 4, (y = 0 ∨ y = 2) ∧ D.edge (a, y) = (a', y + 2) := by
    rcases edge_of_areAdjacent hh with h | h
    · exact ⟨2, Or.inr rfl, by simpa [outSlot, inSlot] using h⟩
    · exact ⟨0, Or.inl rfl, by simpa [outSlot, inSlot] using h⟩
  by_cases hxy : y = x + 3
  · refine ⟨a, a', x, x, e, ⟨hne, hex, ?_, rfl⟩, he, hsign⟩
    rw [← hxy, hey, hxy]
    exact Prod.ext rfl (by rcases hx with rfl | rfl <;> rfl)
  · have hyx : y = x + 1 := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    refine ⟨a', a, x, x, e, ⟨hne.symm, by rw [← hex, D.edge_edge], ?_, rfl⟩, ?_, hsign⟩
    · rw [show x + 3 = y + 2 by rcases hx with rfl | rfl <;> subst hyx <;> rfl,
        show x + 1 = y from hyx.symm, ← hey, D.edge_edge]
    · rwa [Finset.pair_comm]

/-- The slots at the three corners of a third move bound a triangle in one of the two cyclic
orders. -/
private theorem triangle_slots : ∀ p q r oT oM oB : Bool, (oM = oB ↔ p = q) → (oT = oM ↔ q = r) →
    let out : Bool → Bool → Fin 4 := fun s b => if b then (if s then 1 else 3) else 2
    let inn : Bool → Bool → Fin 4 := fun s b => if b then (if s then 3 else 1) else 0
    let slot : Bool → Bool → Bool → Fin 4 := fun s b o => if o then out s b else inn s b
    (slot q false oB = slot q true (!oT) + 1 ∧ slot p false oM = slot p true oT + 3 ∧
        slot r true (!oM) = slot r false (!oB) + 1) ∨
      (slot p false oM = slot p true oT + 1 ∧ slot q false oB = slot q true (!oT) + 3 ∧
        slot r false (!oB) = slot r true (!oM) + 1) := by
  intro p q r oT oM oB
  cases p <;> cases q <;> cases r <;> cases oT <;> cases oM <;> cases oB <;> decide

/-- A third move of Gauss diagrams is a third Reidemeister move of the codes. -/
theorem isReidemeisterThree_of_gaussDiagram (h : D.gaussDiagram.IsThirdMove D'.gaussDiagram) :
    D.IsReidemeisterThree D' := by
  obtain ⟨tm, tb, mb, h₁, h₂, h₃, oT, oM, oB, hT, hM, hB, hc₁, hc₂, hfree, e, hs, hn⟩ := h
  change Fin D.numCrossings at tm tb mb
  change Fin D.numCrossings ≃ Fin D'.numCrossings at e
  let out : Fin D.numCrossings → Bool → Bool → Fin 4 := fun c b o =>
    if o then D.outSlot c b else D.inSlot c b
  have hout : ∀ c b o, D.isOutgoing (c, out c b o) = o ∧ D.visitOfSlot (c, out c b o) = (c, b) := by
    intro c b o
    cases o <;>
      simp [out, D.isOutgoing_inSlot, D.isOutgoing_outSlot, D.visitOfSlot_inSlot,
        D.visitOfSlot_outSlot]
  have side : ∀ {c c' : Fin D.numCrossings} {b b' o : Bool},
      (if o then D.gaussDiagram.next (c, b) = (c', b') else D.gaussDiagram.next (c', b') = (c, b)) →
      D.edge (c, out c b o) = (c', out c' b' !o) := by
    intro c c' b b' o h
    cases o
    · exact (edge_of_next (v := (c', b')) (w := (c, b)) h).2
    · exact (edge_of_next (v := (c, b)) (w := (c', b')) h).1
  have eT := side hT
  have eM := side hM
  have eB := side hB
  let τ : Equiv.Perm (Fin D.numCrossings × Bool) := D.gaussDiagram.triangleSwap tm tb mb
  have hslide : ∃ (a b c : Fin D.numCrossings) (s t u : Fin 4), D.IsTriangle a b c s t u ∧
      ∀ z, D.visitOfSlot (D.triangleSlide a b c s t u z) = τ (D.visitOfSlot z) ∧
        D.isOutgoing (D.triangleSlide a b c s t u z) = D.isOutgoing z := by
    have slide : ∀ (a b c : Fin D.numCrossings) (s t u : Fin 4), a ≠ b → b ≠ c → c ≠ a →
        D.edge (a, s) = (b, t) → D.edge (b, t + 1) = (c, u) → D.edge (c, u + 1) = (a, s + 3) →
        ∀ z, D.visitOfSlot (D.triangleSlide a b c s t u z) =
            Equiv.swap (D.visitOfSlot (a, s)) (D.visitOfSlot (b, t))
              (Equiv.swap (D.visitOfSlot (b, t + 1)) (D.visitOfSlot (c, u))
                (Equiv.swap (D.visitOfSlot (c, u + 1)) (D.visitOfSlot (a, s + 3))
                  (D.visitOfSlot z))) ∧
          D.isOutgoing (D.triangleSlide a b c s t u z) = D.isOutgoing z := by
      intro a b c s t u hab hbc hca g₁ g₂ g₃ z
      have o₁ : D.isOutgoing (b, t) = !D.isOutgoing (a, s) := g₁ ▸ D.edge_outgoing (a, s)
      have o₂ : D.isOutgoing (c, u) = !D.isOutgoing (b, t + 1) := g₂ ▸ D.edge_outgoing (b, t + 1)
      have o₃ : D.isOutgoing (a, s + 3) = !D.isOutgoing (c, u + 1) :=
        g₃ ▸ D.edge_outgoing (c, u + 1)
      have e1 : s + 3 + 2 = s + 1 ∧ u + 1 + 2 = u + 3 ∧ t + 1 + 2 = t + 3 := by
        simp only [add_assoc]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨p1, p2⟩ := pairSwap_spec hca (u + 1) (s + 3) o₃ z
      rw [e1.1, e1.2.1] at p1 p2
      obtain ⟨q1, q2⟩ := pairSwap_spec hbc (t + 1) u o₂
        ((Equiv.swap (c, u + 3) (a, s + 3) * Equiv.swap (c, u + 1) (a, s + 1)) z)
      rw [e1.2.2] at q1 q2
      obtain ⟨r1, r2⟩ := pairSwap_spec hab s t o₁
        ((Equiv.swap (b, t + 3) (c, u) * Equiv.swap (b, t + 1) (c, u + 2))
          ((Equiv.swap (c, u + 3) (a, s + 3) * Equiv.swap (c, u + 1) (a, s + 1)) z))
      rw [q1, p1] at r1
      rw [q2, p2] at r2
      simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply] at r1 r2 ⊢
      exact ⟨r1, r2⟩
    have odd : ∀ c o, (out c true o : ℕ) % 2 = 1 := fun c o => by
      cases o <;> cases hp : D.isPositive c <;> simp [out, outSlot, inSlot, hp]
    rcases triangle_slots (D.isPositive tm) (D.isPositive tb) (D.isPositive mb) oT oM oB hc₁ hc₂
      with ⟨i₁, i₂, i₃⟩ | ⟨i₁, i₂, i₃⟩
    · have j₁ : out tb false oB = out tb true (!oT) + 1 := i₁
      have j₂ : out tm false oM = out tm true oT + 3 := i₂
      have j₃ : out mb true (!oM) = out mb false (!oB) + 1 := i₃
      refine ⟨tm, tb, mb, out tm true oT, out tb true (!oT), out mb false (!oB),
        ⟨h₁, h₂, h₃.symm, eT, j₁ ▸ eB, ?_, odd _ _, odd _ _⟩, fun z => ?_⟩
      · rw [← j₃, ← j₂, ← eM, D.edge_edge]
      · obtain ⟨v, w⟩ := slide tm tb mb _ _ _ h₁ h₂ h₃.symm eT (j₁ ▸ eB)
          (by rw [← j₃, ← j₂, ← eM, D.edge_edge]) z
        rw [(hout _ _ _).2, (hout _ _ _).2, ← j₁, ← j₂, ← j₃, (hout _ _ _).2, (hout _ _ _).2,
          (hout _ _ _).2, (hout _ _ _).2] at v
        exact ⟨v.trans (triangleSwap_eq D.gaussDiagram h₁ h₃.symm _).2.symm, w⟩
    · have j₁ : out tm false oM = out tm true oT + 1 := i₁
      have j₂ : out tb false oB = out tb true (!oT) + 3 := i₂
      have j₃ : out mb false (!oB) = out mb true (!oM) + 1 := i₃
      have g₁ : D.edge (tb, out tb true (!oT)) = (tm, out tm true oT) := by
        rw [← eT, D.edge_edge]
      refine ⟨tb, tm, mb, out tb true (!oT), out tm true oT, out mb true (!oM),
        ⟨h₁.symm, h₃, h₂.symm, g₁, j₁ ▸ eM, ?_, odd _ _, odd _ _⟩, fun z => ?_⟩
      · rw [← j₃, ← j₂, ← eB, D.edge_edge]
      · obtain ⟨v, w⟩ := slide tb tm mb _ _ _ h₁.symm h₃ h₂.symm g₁ (j₁ ▸ eM)
          (by rw [← j₃, ← j₂, ← eB, D.edge_edge]) z
        rw [(hout _ _ _).2, (hout _ _ _).2, ← j₁, ← j₂, ← j₃, (hout _ _ _).2, (hout _ _ _).2,
          (hout _ _ _).2, (hout _ _ _).2] at v
        exact ⟨v.trans (triangleSwap_eq D.gaussDiagram h₁.symm h₂.symm _).1.symm, w⟩
  obtain ⟨a, b, c, s, t, u, hTri, hslide⟩ := hslide
  refine ⟨hfree.symm, a, b, c, s, t, u, e, hTri, hs, ?_⟩
  have exit' : ∀ z, D.isOutgoing z = true →
      Prod.map e id (D.triangleSlide a b c s t u (D.edge z)) =
        D'.edge (Prod.map e id (D.triangleSlide a b c s t u z)) := by
    intro z hz
    have hz' := D.eq_slot_of_isOutgoing z
    rw [hz, if_pos rfl] at hz'
    have himg : ∀ (y : Fin D.numCrossings × Fin 4) (o : Bool), D.isOutgoing y = o →
        Prod.map e id y = (e (D.visitOfSlot y).1,
          if o then D'.outSlot (e (D.visitOfSlot y).1) (D.visitOfSlot y).2
          else D'.inSlot (e (D.visitOfSlot y).1) (D.visitOfSlot y).2) := by
      intro y o ho
      have h := D.eq_slot_of_isOutgoing y
      rw [ho] at h
      have hs' : D'.isPositive (e y.1) = D.isPositive y.1 := hs _
      refine (congrArg (Prod.map e id) h).trans ?_
      show ((e y.1), _) = (_, _)
      simp only [id, outSlot, inSlot, visitOfSlot, hs']
      rfl
    have ez : D.edge z = _ := (congrArg D.edge hz').trans (edge_exit (D.visitOfSlot z))
    have hzi : D.isOutgoing (D.edge z) = false := by
      refine (D.edge_outgoing z).trans ?_
      show (!D.isOutgoing z) = false
      rw [hz]; rfl
    have hvz : D.visitOfSlot (D.edge z) = D.gaussDiagram.next (D.visitOfSlot z) :=
      (congrArg D.visitOfSlot ez).trans (D.visitOfSlot_inSlot _ _)
    rw [himg _ _ ((hslide _).2.trans hzi), himg _ _ ((hslide _).2.trans hz), (hslide _).1,
      (hslide _).1, hvz, if_neg Bool.false_ne_true, if_pos rfl]
    refine ((edge_exit (D := D') (Prod.map e id (τ (D.visitOfSlot z)))).trans ?_).symm
    have hn' : D'.gaussDiagram.next (Prod.map e id (τ (D.visitOfSlot z))) =
        Prod.map e id (τ (D.gaussDiagram.next (D.visitOfSlot z))) := by
      refine (hn _).trans (congrArg (Prod.map e id) ?_)
      exact congrArg (fun y => τ (D.gaussDiagram.next y))
        (D.gaussDiagram.triangleSwap_involutive h₁ h₂ h₃ (D.visitOfSlot z))
    exact congrArg (fun y : Fin D'.numCrossings × Bool => (y.1, D'.inSlot y.1 y.2)) hn'
  intro z
  cases hz : D.isOutgoing z
  · have hz' : D.isOutgoing (D.edge z) = true := by
      refine (D.edge_outgoing z).trans ?_
      show (!D.isOutgoing z) = true
      rw [hz]; rfl
    have := exit' (D.edge z) hz'
    rw [D.edge_edge] at this
    rw [this, D'.edge_edge]
  · exact exit' z hz

end LinkDiagram

end Canon

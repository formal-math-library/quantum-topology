import Canon.Other.Proofs.FiniteType.Jacobi.Attach
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class
import Mathlib.Algebra.Algebra.Defs

/-!
# Attaching legs to a circle and the relations between Jacobi diagrams

Moving univalent ends commutes with the moves at internal vertices; attaching legs to a new circle
in every order carries isomorphisms, AS, IHX and STU moves to moves of the same kind.
-/

namespace Canon.FiniteType

open JacobiDiagram

theorem val_finRotate_pow {n : ℕ} (r : ℕ) (p : Fin n) :
    ((finRotate n ^ r) p : ℕ) = (p + r) % n := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt p.2]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have := p.neZero
    rw [finRotate_apply, Fin.val_add, ih]
    simp [Nat.add_assoc]

namespace JacobiDiagram

variable {X Y : Skeleton} {C C' : Type*}

section Reboundary

variable (D : JacobiDiagram X C) {k : Y.Component → ℕ} {l : ℕ} (colour : Fin l → C')
  (b : (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs → (Σ y, Fin (k y)) ⊕ Fin l)
  (hb : Function.Bijective b)

theorem mate_reboundary (a : D.Ends) :
    (D.reboundary colour b hb).mate (Sum.map id b a) = Sum.map id b (D.mate a) :=
  mate_ofBijection ..

theorem reboundary_rewire (g : Equiv.Perm D.Ends)
    (g' : Equiv.Perm (End D.numVertices k l)) (hg : ∀ a, Sum.map id b (g a) = g' (Sum.map id b a)) :
    (D.rewire g).reboundary colour b hb = (D.reboundary colour b hb).rewire g' := by
  refine ext_of_mate rfl (funext fun a => ?_)
  obtain ⟨a, rfl⟩ := (Function.bijective_id.sumMap hb).2 a
  obtain ⟨a, rfl⟩ := g.surjective a
  refine ((D.rewire g).mate_reboundary colour b hb (g a)).trans ?_
  rw [rewire_mate]
  show _ = g' ((D.reboundary colour b hb).mate (g'.symm (Sum.map id b (g a))))
  refine (hg _).trans ((congrArg g' (D.mate_reboundary colour b hb a).symm).trans ?_)
  exact congrArg (fun e => g' ((D.reboundary colour b hb).mate e))
    (by erw [hg a, Equiv.symm_apply_apply]; rfl)

theorem reboundary_swap (u v : (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) :
    (D.rewire (Equiv.swap (.inr u) (.inr v))).reboundary colour b hb =
      (D.reboundary colour b hb).rewire (Equiv.swap (.inr (b u)) (.inr (b v))) :=
  D.reboundary_rewire colour b hb _ _ fun a =>
    ((Function.bijective_id.sumMap hb).1.swap_apply (.inr u) (.inr v) a).symm

theorem HasNoClosedComponent.reboundary {D : JacobiDiagram X C} (h : D.HasNoClosedComponent)
    (colour : Fin l → C') (b : (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs →
      (Σ y, Fin (k y)) ⊕ Fin l) (hb : Function.Bijective b) :
    (D.reboundary colour b hb).HasNoClosedComponent := by
  intro w
  obtain ⟨c, hc⟩ := h w
  refine ⟨b c, hc.lift (Sum.map id b : D.Ends → _) ?_⟩
  rintro x y (h | ⟨u, i, j, rfl, rfl⟩)
  · exact Or.inl ((D.mate_reboundary colour b hb x).trans (congrArg _ h))
  · exact Or.inr ⟨u, i, j, rfl, rfl⟩

end Reboundary

section Attach

variable (D : JacobiDiagram X C) (f : C → Option C')
  (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour)

theorem attachLegs_flipVertex (w : Fin D.numVertices) :
    (D.flipVertex w).attachLegs f o = (D.attachLegs f o).flipVertex w :=
  D.reboundary_rewire (keptColour f D.colour) _ (attachEnd_bijective D.numPoints f D.colour o) _ _
    fun a => ((Function.bijective_id.sumMap (attachEnd_bijective D.numPoints f D.colour o)).1
      |>.swap_apply (vertexEnd w 1) (vertexEnd w 2) a).symm

theorem attachLegs_ihxCycle (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices)
    (j : Fin 3) :
    (D.rewire (D.ihxCycle u i w j)).attachLegs f o =
      (D.attachLegs f o).rewire ((D.attachLegs f o).ihxCycle u i w j) :=
  D.reboundary_rewire (keptColour f D.colour) _ (attachEnd_bijective D.numPoints f D.colour o) _ _
    fun a => by
      have h := (Function.bijective_id (α := Fin D.numVertices × Fin 3)).sumMap
        (attachEnd_bijective D.numPoints f D.colour o)
      exact (h.1.swap_apply (vertexEnd u (i + 1)) (vertexEnd u (i + 2)) _).symm.trans
        (congrArg _ (h.1.swap_apply (vertexEnd u (i + 2)) (vertexEnd w (j + 1)) a).symm)

theorem attachLegs_ihxCycle_sq (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices)
    (j : Fin 3) :
    (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)).attachLegs f o =
      (D.attachLegs f o).rewire
        ((D.attachLegs f o).ihxCycle u i w j * (D.attachLegs f o).ihxCycle u i w j) :=
  ((D.rewire (D.ihxCycle u i w j)).attachLegs_ihxCycle f o u i w j).trans
    (congrArg (fun E : JacobiDiagram X.addCircle C' => E) (by
      show JacobiDiagram.rewire _ _ = _
      rw [← rewire_rewire]
      congr 1
      exact D.attachLegs_ihxCycle f o u i w j))

@[simp]
theorem attachLegs_numVertices : (D.attachLegs f o).numVertices = D.numVertices := rfl

/-- The place of a component of `X` in `X.addCircle`. -/
def attachComponent : X.Component → X.addCircle.Component :=
  Sum.map Fin.castSucc id

theorem attachComponent_injective : Function.Injective (attachComponent (X := X)) :=
  (Fin.castSucc_injective _).sumMap Function.injective_id

theorem attachPoints_attachComponent (k : X.Component → ℕ) (m : ℕ) (x : X.Component) :
    attachPoints k m (attachComponent x) = k x := by
  rcases x with c | i <;> simp [attachPoints, attachComponent]

theorem attachEnd_point (k : X.Component → ℕ) {L : ℕ} (colour : Fin L → C)
    (o : Fin (attachedLegs f colour).card ≃ attachedLegs f colour) (x : X.Component)
    (p : Fin (k x)) :
    attachEnd k f colour o (.inl ⟨x, p⟩) = .inl ⟨attachComponent x,
      Fin.cast (attachPoints_attachComponent k _ x).symm p⟩ := by
  rcases x with c | i <;> rfl

theorem attachLegs_swapPoints (x : X.Component) (p : ℕ) (hp : p + 1 < D.numPoints x) :
    (D.swapPoints x p hp).attachLegs f o = (D.attachLegs f o).swapPoints (attachComponent x) p
      (hp.trans_eq (attachPoints_attachComponent D.numPoints _ x).symm) := by
  have h := D.reboundary_swap (keptColour f D.colour) _
    (attachEnd_bijective D.numPoints f D.colour o) (.inl ⟨x, ⟨p, by omega⟩⟩)
    (.inl ⟨x, ⟨p + 1, hp⟩⟩)
  rw [attachEnd_point f D.numPoints D.colour o, attachEnd_point f D.numPoints D.colour o] at h
  exact h

theorem mate_attachLegs (a : D.Ends) :
    (D.attachLegs f o).mate (Sum.map id (attachEnd D.numPoints f D.colour o) a) =
      Sum.map id (attachEnd D.numPoints f D.colour o) (D.mate a) :=
  D.mate_reboundary _ _ (attachEnd_bijective D.numPoints f D.colour o) a

set_option backward.isDefEq.respectTransparency false in
theorem attachLegs_mergePoints (x : X.Component) (p : ℕ) (hp : p + 1 < D.numPoints x) :
    Nonempty (((D.mergePoints x p hp).attachLegs f o).Iso
      ((D.attachLegs f o).mergePoints (attachComponent x) p
        (hp.trans_eq (attachPoints_attachComponent D.numPoints _ x).symm))) := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin (D.numVertices + 1))) ?_
    (Equiv.refl (Fin (keptLegs f D.colour).card)) (fun _ => rfl) (Sum.map D.mate Fin.rev)
    (Sum.map id (attachEnd (D.mergePoints x p hp).numPoints f D.colour o) ∘ D.mergeEnd x p hp) ?_
    (fun e => (D.attachLegs f o).mergeEnd (attachComponent x) p
      (hp.trans_eq (attachPoints_attachComponent D.numPoints _ x).symm)
      (Sum.map (Sum.map id (attachEnd D.numPoints f D.colour o)) id e))
    (fun e => ?_) (fun e => ?_) (fun e => ?_)⟩
  · funext y
    show attachPoints (fun z => if z = x then D.numPoints z - 1 else D.numPoints z)
        (attachedLegs f D.colour).card y =
      if y = attachComponent x then attachPoints D.numPoints (attachedLegs f D.colour).card y - 1
      else attachPoints D.numPoints (attachedLegs f D.colour).card y
    rcases x with cx | ix <;> rcases y with y | i
    · refine Fin.lastCases ?_ (fun c => ?_) y
      · simp [attachPoints, attachComponent, (Fin.castSucc_lt_last cx).ne']
      · simp [attachPoints, attachComponent]
    · simp [attachPoints, attachComponent]
    · refine Fin.lastCases ?_ (fun c => ?_) y <;> simp [attachPoints, attachComponent]
    · simp [attachPoints, attachComponent]
  · exact (Function.bijective_id.sumMap (attachEnd_bijective _ f D.colour o)).2.comp
      (D.mergeEnd_bijective x p hp).2
  · exact ((D.mergePoints x p hp).mate_attachLegs f o _).trans
      (congrArg (Sum.map id _) (D.mate_mergePoints x p hp e))
  · refine ((D.attachLegs f o).mate_mergePoints _ _ _ _).trans (congrArg _ ?_)
    rcases e with a | i
    · exact congrArg Sum.inl (D.mate_attachLegs f o a)
    · rfl
  · apply endVal_injective
    have hx : ∀ y, attachComponent y = attachComponent x ↔ y = x :=
      fun y => attachComponent_injective.eq_iff
    rcases e with (⟨w, i⟩ | ⟨y, j⟩ | j) | i
    · simp [mergeEnd, relabelEnd, endVal]
      rfl
    · rcases eq_or_ne y x with rfl | hy
      · rcases eq_or_ne (j : ℕ) p with h | h
        · simp [mergeEnd, relabelEnd, endVal, attachEnd_point, h]
          rfl
        rcases eq_or_ne (j : ℕ) (p + 1) with h' | h'
        · simp [mergeEnd, relabelEnd, endVal, attachEnd_point, h']
          rfl
        · simp [mergeEnd, relabelEnd, endVal, attachEnd_point, h, h']
      · simp [mergeEnd, relabelEnd, endVal, attachEnd_point, hy, hx]
    · by_cases hj : j ∈ attachedLegs f D.colour
      · have : ∀ y, (Sum.inl (Fin.last _) : X.addCircle.Component) ≠ attachComponent y := by
          rintro (c | i) <;> simp [attachComponent, (Fin.castSucc_lt_last _).ne']
        simp [mergeEnd, relabelEnd, endVal, attachEnd, hj, this x]
      · simp [mergeEnd, relabelEnd, endVal, attachEnd, hj]
        rfl
    · fin_cases i <;> simp [mergeEnd, relabelEnd, endVal, attachEnd_point]
      rfl

end Attach

section AttachIso

variable {D D' : JacobiDiagram X C} (e : D.Iso D') (f : C → Option C')

theorem Iso.mem_attachedLegs (j : Fin D.numLegs) :
    j ∈ attachedLegs f D.colour ↔ e.legEquiv j ∈ attachedLegs f D'.colour := by
  simp [attachedLegs, e.colour_comp]

theorem Iso.mem_keptLegs (j : Fin D.numLegs) :
    j ∈ keptLegs f D.colour ↔ e.legEquiv j ∈ keptLegs f D'.colour := by
  simp [keptLegs, e.colour_comp]

theorem Iso.card_attachedLegs {D D' : JacobiDiagram X C} (e : D.Iso D') (f : C → Option C') :
    (attachedLegs f D.colour).card = (attachedLegs f D'.colour).card := by
  simpa using Fintype.card_congr (e.legEquiv.subtypeEquiv (e.mem_attachedLegs f))

/-- The order of the attached legs carried along an isomorphism. -/
def Iso.attachOrder :
    (Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) ≃
      (Fin (attachedLegs f D'.colour).card ≃ attachedLegs f D'.colour) :=
  Equiv.equivCongr (finCongr (e.card_attachedLegs f))
    (e.legEquiv.subtypeEquiv (e.mem_attachedLegs f))

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic diagrams stay isomorphic when the legs are attached in corresponding orders. -/
noncomputable def Iso.attachLegs
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) :
    (D.attachLegs f o).Iso (D'.attachLegs f (e.attachOrder f o)) :=
  let kept : Fin (keptLegs f D.colour).card ≃ Fin (keptLegs f D'.colour).card :=
    (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).toEquiv.trans
      ((e.legEquiv.subtypeEquiv (e.mem_keptLegs f)).trans
        (Finset.orderIsoOfFin (keptLegs f D'.colour) rfl).toEquiv.symm)
  let r : Fin (X.numCircles + 1) → ℕ :=
    Fin.snoc (fun c => Classical.choose (e.isRenumbering.1 c)) 0
  { vertexEquiv := e.vertexEquiv
    rotation := e.rotation
    numPoints_eq := by
      show attachPoints D.numPoints (attachedLegs f D.colour).card =
        attachPoints D'.numPoints (attachedLegs f D'.colour).card
      rw [e.numPoints_eq, e.card_attachedLegs f]
    pointPerm := fun y => match y with
      | .inl c => finRotate _ ^ r c
      | .inr _ => 1
    isRenumbering := ⟨fun c => ⟨r c, rfl⟩, fun _ => rfl⟩
    legEquiv := kept
    colour_comp := fun i => by
      show keptColour f D'.colour (kept i) = keptColour f D.colour i
      simp [keptColour, kept, e.colour_comp]
    mate_comm := fun a => by
      obtain ⟨a, rfl⟩ := (Function.bijective_id.sumMap
        (attachEnd_bijective D.numPoints f D.colour o)).2 a
      have key : ∀ a : D.Ends, relabelEnd e.vertexEquiv e.rotation
          (show (D.attachLegs f o).numPoints =
            (D'.attachLegs f (e.attachOrder f o)).numPoints by
              show attachPoints D.numPoints (attachedLegs f D.colour).card =
                attachPoints D'.numPoints (attachedLegs f D'.colour).card
              rw [e.numPoints_eq, e.card_attachedLegs f])
          (fun y => ((match y with
            | .inl c => finRotate _ ^ r c
            | .inr _ => 1 : Equiv.Perm (Fin ((D.attachLegs f o).numPoints y))) : _ → _))
          kept (Sum.map id (attachEnd D.numPoints f D.colour o) a) =
          Sum.map id (attachEnd D'.numPoints f D'.colour (e.attachOrder f o))
            (relabelEnd e.vertexEquiv e.rotation e.numPoints_eq (fun x => e.pointPerm x)
              e.legEquiv a) := by
        intro a
        apply endVal_injective
        rcases a with ⟨w, i⟩ | ⟨c | i, p⟩ | j
        · simp [relabelEnd, endVal]
        · have hr : ((e.pointPerm (.inl c) p : Fin _) : ℕ) =
              (p + r c.castSucc) % D.numPoints (.inl c) := by
            rw [Classical.choose_spec (e.isRenumbering.1 c), val_finRotate_pow]
            simp [r]
          simp [relabelEnd, endVal, attachEnd, hr, val_finRotate_pow]
          congr 1
          exact attachPoints_attachComponent D.numPoints _ (.inl c)
        · simp [relabelEnd, endVal, attachEnd, e.isRenumbering.2 i]
        · by_cases hj : j ∈ attachedLegs f D.colour
          · simp [relabelEnd, endVal, attachEnd, hj, (e.mem_attachedLegs f j).1 hj, r,
              Iso.attachOrder]
            exact congrArg (fun z => (o.symm z : ℕ)) (Subtype.ext (by simp))
          · simp [relabelEnd, endVal, attachEnd, hj, mt (e.mem_attachedLegs f j).2 hj, kept]
      rw [mate_attachLegs]
      refine (key _).trans ?_
      rw [e.mate_comm]
      exact (mate_attachLegs D' f (e.attachOrder f o) _).symm.trans (congrArg _ (key a).symm) }

end AttachIso

end JacobiDiagram

end Canon.FiniteType

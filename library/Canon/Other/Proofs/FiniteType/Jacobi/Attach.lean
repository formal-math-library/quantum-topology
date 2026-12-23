import Canon.Other.Proofs.FiniteType.Skeleton.AddCircle
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Diagram
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Changing the boundary of a Jacobi diagram

The univalent ends of a diagram are moved, along a bijection, to other places on a skeleton or to
other legs; in particular the legs of one colour are attached to a new circle in a given order.

## Main definitions

* `Canon.FiniteType.JacobiDiagram.reboundary`: the diagram with moved univalent ends.
* `Canon.FiniteType.JacobiDiagram.attachLegs`: some legs attached to a new circle in a given order.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

variable {X Y : Skeleton} {C C' : Type*}

/-- The diagram with the internal vertices and edges of `D` whose univalent ends are moved by the
bijection `b`. -/
def reboundary (D : JacobiDiagram X C) {k : Y.Component → ℕ} {l : ℕ} (colour : Fin l → C')
    (b : (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs → (Σ y, Fin (k y)) ⊕ Fin l)
    (hb : Function.Bijective b) : JacobiDiagram Y C' :=
  ofBijection colour D.mate D.mate_involutive D.mate_ne (Sum.map id b : D.Ends → End _ k l)
    (Function.bijective_id.sumMap hb)

variable {L : ℕ}

/-- The legs that `f` sends to `none`. -/
def attachedLegs (f : C → Option C') (colour : Fin L → C) : Finset (Fin L) :=
  Finset.univ.filter fun j => (f (colour j)).isNone

/-- The legs that `f` sends to a colour. -/
def keptLegs (f : C → Option C') (colour : Fin L → C) : Finset (Fin L) :=
  Finset.univ.filter fun j => (f (colour j)).isSome

/-- The numbers of vertices once `m` legs have been put on a new circle. -/
def attachPoints (k : X.Component → ℕ) (m : ℕ) : X.addCircle.Component → ℕ :=
  Sum.elim (Fin.snoc (fun c => k (.inl c)) m) (fun i => k (.inr i))

/-- The place of a univalent end once the legs sent to `none` are on the new circle in the order
`o`; the other legs keep their order. -/
def attachEnd (k : X.Component → ℕ) (f : C → Option C') (colour : Fin L → C)
    (o : Fin (attachedLegs f colour).card ≃ attachedLegs f colour) :
    (Σ x, Fin (k x)) ⊕ Fin L →
      (Σ y, Fin (attachPoints k (attachedLegs f colour).card y)) ⊕ Fin (keptLegs f colour).card
  | .inl ⟨.inl c, p⟩ => .inl ⟨.inl c.castSucc, Fin.cast (by simp [attachPoints]) p⟩
  | .inl ⟨.inr i, p⟩ => .inl ⟨.inr i, p⟩
  | .inr j =>
    if h : j ∈ attachedLegs f colour then
      .inl ⟨.inl (Fin.last _), Fin.cast (by simp [attachPoints]) (o.symm ⟨j, h⟩)⟩
    else .inr ((Finset.orderIsoOfFin (keptLegs f colour) rfl).symm ⟨j, by
      simpa [keptLegs, attachedLegs, Option.isSome_iff_ne_none] using h⟩)

theorem attachEnd_bijective (k : X.Component → ℕ) (f : C → Option C') (colour : Fin L → C)
    (o : Fin (attachedLegs f colour).card ≃ attachedLegs f colour) :
    Function.Bijective (attachEnd k f colour o) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (⟨c | i, p⟩ | j) (⟨c' | i', p'⟩ | j') h <;> simp only [attachEnd] at h
    all_goals (try split_ifs at h)
    all_goals try have hcs := (Fin.castSucc_lt_last c).ne
    all_goals try have hcs' := (Fin.castSucc_lt_last c').ne
    all_goals simp at h
    all_goals first
      | grind
      | (obtain ⟨rfl, h⟩ := h; simp only [heq_eq_eq, Fin.cast_inj] at h; rw [h])
  · have hm : (attachedLegs f colour).card + (keptLegs f colour).card = L := by
      rw [keptLegs, show (Finset.univ.filter fun j => (f (colour j)).isSome) =
        Finset.univ.filter fun j => ¬ (f (colour j)).isNone by
          exact Finset.filter_congr fun j _ => by cases f (colour j) <;> simp]
      exact (Finset.card_filter_add_card_filter_not _).trans (by simp)
    have hsum : ∑ y, attachPoints k (attachedLegs f colour).card y =
        ∑ x, k x + (attachedLegs f colour).card := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
      simp only [attachPoints, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
      exact Nat.add_right_comm ..
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hsum]
    omega

/-- The new colours of the legs not attached. -/
def keptColour (f : C → Option C') (colour : Fin L → C) (i : Fin (keptLegs f colour).card) : C' :=
  (f (colour (Finset.orderIsoOfFin (keptLegs f colour) rfl i).1)).get
    (Finset.mem_filter.1 (Finset.orderIsoOfFin (keptLegs f colour) rfl i).2).2

/-- The diagram with the legs whose colour `f` sends to `none` attached to a new circle in the
order `o`, the other legs getting the colour given by `f`. -/
def attachLegs (D : JacobiDiagram X C) (f : C → Option C')
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) :
    JacobiDiagram X.addCircle C' :=
  D.reboundary (keptColour f D.colour) (attachEnd D.numPoints f D.colour o)
    (attachEnd_bijective D.numPoints f D.colour o)

end JacobiDiagram

end Canon.FiniteType

import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Published3.VirtualTangle.Resolution
import Canon.Published3.VirtualTangle.State

/-!
# The components of a resolution

The components of the complete resolution of a state are the arcs and the closed curves of the
resolution, in which the disk around each crossing is filled with the smoothing of the state.

## Main results

* `Published3.VirtualTangleDiagram.sameComponent_inl_iff`: which ends of the tangle lie on one
  component.
* `Published3.VirtualTangleDiagram.loops_resolution_eq`: the number of closed curves.
* `Published3.VirtualTangleDiagram.card_isClosed`: the number of closed components.
-/

namespace Published3.VirtualTangleDiagram

open BarNatan BarNatan.ArcDiagram

variable {k : ℕ} (D : VirtualTangleDiagram k) (s : Fin D.numCrossings → Bool)

/-- The smoothings that a state picks, as wiring diagrams without inputs. -/
abbrev stateArcs (c : Fin D.numCrossings) : ArcDiagram (Fin 0) (fun i => i.elim0) 4 :=
  (crossingSmoothing (D.oddOver c) (s c)).toArcDiagram

/-- The marked points of the arcs of a diagram and of the smoothings of its crossings. -/
abbrev StateEnd : Type :=
  SubstEnd (Fin D.numCrossings) (fun _ => 4) k (fun _ => Fin 0) fun _ i => i.elim0

/-- The end of an arc of the diagram at a marked point of the arcs or of a smoothing. -/
def seamEnd : D.StateEnd → ArcEnd (Fin D.numCrossings) (fun _ => 4) k
  | Sum.inl x => x
  | Sum.inr ⟨c, Sum.inl p⟩ => Sum.inr ⟨c, p⟩
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

theorem seamEnd_substSeam (z : D.StateEnd) : D.seamEnd (substSeam z) = D.seamEnd z := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · rfl
  · rfl
  · rfl
  · exact y.1.elim0

/-- Only the ends of the tangle are not on a seam. -/
theorem substSeam_eq_self_iff (z : D.StateEnd) :
    substSeam z = z ↔ ∃ q, z = Sum.inl (Sum.inl q) := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · exact iff_of_true rfl ⟨q, rfl⟩
  · exact iff_of_false Sum.inr_ne_inl fun ⟨q, h⟩ => Sum.inr_ne_inl (Sum.inl_injective h)
  · exact iff_of_false Sum.inl_ne_inr fun ⟨q, h⟩ => Sum.inr_ne_inl h
  · exact y.1.elim0

/-- Two marked points lie on one curve through the smoothings exactly when the ends of arcs there
lie on one curve of the state. -/
theorem curveSetoid_iff_sameComponent (z z' : D.StateEnd) :
    (curveSetoid (substArc_involutive D.arcs (D.stateArcs s)) substSeam_involutive).r z z' ↔
      D.sameComponent s (D.seamEnd z) (D.seamEnd z') := by
  rw [curveSetoid_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel x y h =>
      rcases h with rfl | rfl
      · rcases x with x | ⟨c, (p | y)⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact y.1.elim0
      · rw [seamEnd_substSeam]
  · have hseam : ∀ z : D.StateEnd,
        Relation.EqvGen (fun u v => v = substArc D.arcs (D.stateArcs s) u ∨ v = substSeam u) z
          (Sum.inl (D.seamEnd z)) := by
      rintro (x | ⟨c, (p | y)⟩)
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · exact y.1.elim0
    have key : ∀ x y, D.sameComponent s x y → Relation.EqvGen (fun u v =>
        v = substArc D.arcs (D.stateArcs s) u ∨ v = substSeam u)
          (Sum.inl x : D.StateEnd) (Sum.inl y) := by
      intro x y h
      induction h with
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
      | rel x y h =>
        rcases h with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · rcases x with q | ⟨c, p⟩
          · exact Relation.EqvGen.refl _
          · refine Relation.EqvGen.trans _ (Sum.inr ⟨c, Sum.inl p⟩) _
              (Relation.EqvGen.rel _ _ (Or.inr rfl)) ?_
            refine Relation.EqvGen.trans _ (Sum.inr ⟨c, Sum.inl _⟩) _
              (Relation.EqvGen.rel _ _ (Or.inl rfl)) ?_
            exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    intro h
    exact (hseam z).trans _ _ _ ((key _ _ h).trans _ _ _ (hseam z').symm)

/-- The curves through the smoothings and the curves of the state. -/
noncomputable def curveEquiv :
    Quotient (curveSetoid (substArc_involutive D.arcs (D.stateArcs s)) substSeam_involutive) ≃
      Quotient (D.sameComponent s) :=
  Equiv.ofBijective
    (Quotient.map' D.seamEnd fun _ _ h => (D.curveSetoid_iff_sameComponent s _ _).1 h) <| by
    constructor
    · rintro ⟨z⟩ ⟨z'⟩ h
      exact Quotient.sound ((D.curveSetoid_iff_sameComponent s z z').2 (Quotient.exact h))
    · rintro ⟨x⟩
      exact ⟨Quotient.mk _ (Sum.inl x), rfl⟩

/-- **The closed curves of a resolution** are the closed curves of the diagram without crossings and
the curves of the state on which no end of the tangle lies. -/
theorem loops_resolution_eq : (D.resolution s).loops = D.arcs.loops +
    Nat.card {c : Quotient (D.sameComponent s) // ∀ q : Fin k, Quotient.mk _ (Sum.inl q) ≠ c} := by
  have h : ∑ c, (D.stateArcs s c).loops = 0 := Finset.sum_eq_zero fun c _ => Fintype.card_fin 0
  change D.arcs.loops + ∑ c, (D.stateArcs s c).loops +
    Fintype.card (SubstLoop D.arcs (D.stateArcs s)) = _
  rw [h, add_zero, ← Nat.card_eq_fintype_card]
  refine congrArg _ (Nat.card_congr (Equiv.subtypeEquiv (D.curveEquiv s) fun c => ?_))
  constructor
  · intro h q hq
    exact h (Sum.inl (Sum.inl q)) ((D.curveEquiv s).injective hq) rfl
  · intro h z hz hfix
    obtain ⟨q, rfl⟩ := (D.substSeam_eq_self_iff z).1 hfix
    exact h q (congrArg (D.curveEquiv s) hz)

/-- **The closed components of a resolution** are as many as its closed curves. -/
theorem card_isClosed :
    Nat.card {T : D.StateComponent s // T.IsClosed} = (D.resolution s).loops := by
  have e : {T : D.StateComponent s // T.IsClosed} ≃
      {c : Quotient (D.sameComponent s) // ∀ q : Fin k, Quotient.mk _ (Sum.inl q) ≠ c} ⊕
        Fin D.arcs.loops :=
    Equiv.subtypeSum.trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun _ => forall_congr' fun _ => Sum.inl_injective.ne_iff)
      (Equiv.subtypeUnivEquiv fun _ _ => Sum.inl_ne_inr))
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin, loops_resolution_eq, add_comm]

/-- **The arcs of a resolution.**  The curve of a state on which an end of the tangle lies has
exactly one more end, to which the matching of the state joins it. -/
theorem sameComponent_inl_iff (q q' : Fin k) :
    D.sameComponent s (Sum.inl q) (Sum.inl q') ↔ q' = q ∨ q' = D.stateMatching s q := by
  have : IsEmpty (Σ _ : Fin D.numCrossings, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  have h1 : (Sum.inl (Sum.inl (D.stateMatching s q)) : D.StateEnd) =
      through (substArc D.arcs (D.stateArcs s)) substSeam (Sum.inl (Sum.inl q)) := by
    have h2 := substIncl_subst_pair D.arcs (D.stateArcs s) (Sum.inl q)
    rw [← inl_outerPair] at h2
    exact h2
  have hq : substSeam (Sum.inl (Sum.inl q) : D.StateEnd) = Sum.inl (Sum.inl q) := rfl
  refine (D.curveSetoid_iff_sameComponent s (Sum.inl (Sum.inl q))
    (Sum.inl (Sum.inl q'))).symm.trans ?_
  constructor
  · intro h
    rcases eq_or_eq_through_of_curveSetoid (substArc_involutive D.arcs (D.stateArcs s))
      substSeam_involutive hq rfl h with h | h
    · exact Or.inl (Sum.inl_injective (Sum.inl_injective h))
    · exact Or.inr (Sum.inl_injective (Sum.inl_injective (h.trans h1.symm)))
  · rintro (rfl | rfl)
    · exact (curveSetoid _ _).refl _
    · rw [h1]
      exact curveSetoid_through _ _ hq

end Published3.VirtualTangleDiagram

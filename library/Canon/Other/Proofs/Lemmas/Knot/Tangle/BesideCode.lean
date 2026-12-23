import Canon.Other.Proofs.Lemmas.Knot.Tangle.StackedCode

/-!
# States of codes side by side

A code is two codes side by side in a strip when it has the crossings, ends and edges of both, the
ends of the left one first on both lines. Its states are pairs of states, the matching of such a
state is the juxtaposition of the matchings, and its circles are theirs.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum PlanarMatching

variable {n m n' m' : ℕ} (D : UnorientedVirtualTangleDiagram (n + m))
  (E : UnorientedVirtualTangleDiagram (n' + m'))

/-- The ends of two strips side by side. -/
def besideEnd (n m n' m' : ℕ) : Fin (n + m) ⊕ Fin (n' + m') ≃ Fin ((n + n') + (m + m')) :=
  ((Equiv.sumCongr (stripBoundaryEquiv n m) (stripBoundaryEquiv n' m')).symm.trans
    (tensorEquiv n m n' m')).trans (stripBoundaryEquiv (n + n') (m + m'))

/-- The places of two codes side by side. -/
def besidePlace {G : UnorientedVirtualTangleDiagram ((n + n') + (m + m'))}
    (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings) :
    D.Place ⊕ E.Place ≃ G.Place :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
    ((Equiv.sumProdDistrib _ _ _).symm.trans (e.prodCongr (Equiv.refl _))) (besideEnd n m n' m'))

/-- `G` is `D` with `E` on its right, the crossings numbered by `e`. -/
structure IsBeside (G : UnorientedVirtualTangleDiagram ((n + n') + (m + m')))
    (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings) : Prop where
  edge : ∀ x, G.edge (besidePlace D E e x) = besidePlace D E e (Sum.map D.edge E.edge x)
  numFreeCircles : G.numFreeCircles = D.numFreeCircles + E.numFreeCircles

variable {D E} {G : UnorientedVirtualTangleDiagram ((n + n') + (m + m'))}
  {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings}

/-- The crossings with the `B`-smoothing of a pair of states. -/
def besideState (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings) :
    Finset (Fin D.numCrossings) × Finset (Fin E.numCrossings) ≃
      Finset (Fin G.numCrossings) :=
  Finset.sumEquiv.symm.toEquiv.trans e.finsetCongr

theorem smoothPartner_besidePlace (BD : Finset (Fin D.numCrossings))
    (BE : Finset (Fin E.numCrossings)) (x : D.Place ⊕ E.Place) :
    G.smoothPartner (besideState e (BD, BE)) (besidePlace D E e x) =
      besidePlace D E e (Sum.map (D.smoothPartner BD) (E.smoothPartner BE) x) := by
  have hl : ∀ c, e (inl c) ∈ besideState e (BD, BE) ↔ c ∈ BD := fun c =>
    (Finset.mem_map' e.toEmbedding (a := .inl c)).trans Finset.inl_mem_disjSum
  have hr : ∀ c, e (inr c) ∈ besideState e (BD, BE) ↔ c ∈ BE := fun c =>
    (Finset.mem_map' e.toEmbedding (a := .inr c)).trans Finset.inr_mem_disjSum
  rcases x with (⟨c, s⟩ | i) | (⟨c, s⟩ | i) <;> simp [besidePlace, smoothPartner, hl, hr]

namespace IsBeside

variable (H : IsBeside D E G e) (BD : Finset (Fin D.numCrossings))
  (BE : Finset (Fin E.numCrossings))

include H

/-- Two places of a state are joined exactly when they are so in the two states. -/
theorem stateSetoid_iff (x y : D.Place ⊕ E.Place) :
    G.stateSetoid (besideState e (BD, BE)) (besidePlace D E e x) (besidePlace D E e y) ↔
      generatedSetoid (Sum.map D.edge E.edge)
        (Sum.map (D.smoothPartner BD) (E.smoothPartner BE)) x y :=
  generatedSetoid_map_iff (besidePlace D E e) (fun z => (H.edge z).symm)
    fun z => (smoothPartner_besidePlace BD BE z).symm

/-- The matching of a state is the juxtaposition of the matchings. -/
theorem tensor_stripMatching (hD : D.IsPlanar) (hE : E.IsPlanar) (hG : G.IsPlanar) :
    (stripMatching hD BD).tensor (stripMatching hE BE) =
      stripMatching hG (besideState e (BD, BE)) := by
  refine eq_stripMatching hG _ fun z => ?_
  have hp : ∀ w, (inr (stripBoundaryEquiv (n + n') (m + m') (tensorEquiv n m n' m' w)) : G.Place) =
      besidePlace D E e
        (w.map (inr ∘ stripBoundaryEquiv n m) (inr ∘ stripBoundaryEquiv n' m')) := by
    rintro (w | w) <;> simp [besidePlace, besideEnd]
  obtain ⟨w, rfl⟩ := (tensorEquiv n m n' m').surjective z
  rw [PlanarMatching.tensor]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [hp, hp, H.stateSetoid_iff, generatedSetoid_sumMap_iff]
  rcases w with w | w
  · exact .inl ((stateSetoid_stripBoundaryEquiv_iff hD BD).2 (.inr rfl))
  · exact .inr ((stateSetoid_stripBoundaryEquiv_iff hE BE).2 (.inr rfl))

/-- The circles of a state that meet no end are those of the two states. -/
theorem numClosed_eq : G.numClosed (G.smoothPartner (besideState e (BD, BE))) =
    D.numClosed (D.smoothPartner BD) + E.numClosed (E.smoothPartner BE) := by
  let ψ : Quotient (generatedSetoid (Sum.map D.edge E.edge)
      (Sum.map (D.smoothPartner BD) (E.smoothPartner BE))) ≃
      Quotient (G.stateSetoid (besideState e (BD, BE))) :=
    Quotient.congr (besidePlace D E e) fun x y => (H.stateSetoid_iff BD BE x y).symm
  refine (Nat.card_congr (ψ.subtypeEquiv fun q => ?_)).symm.trans
    (card_avoiding_sumMap (fun i : Fin (n + m) => (inr i : D.Place))
      fun i : Fin (n' + m') => (inr i : E.Place))
  induction q using Quotient.inductionOn with | _ x => ?_
  have hp : ∀ w, besidePlace D E e (w.map inr inr) = inr (besideEnd n m n' m' w) := by
    rintro (w | w) <;> rfl
  constructor
  · intro h i hi
    obtain ⟨w, rfl⟩ := (besideEnd n m n' m').surjective i
    rw [← hp] at hi
    exact h w (Quotient.sound ((H.stateSetoid_iff BD BE x _).1 (Quotient.exact hi)))
  · intro h w hw
    exact h (besideEnd n m n' m' w) ((congrArg ψ hw).trans (congrArg (Quotient.mk _) (hp w)))

end IsBeside

end Canon.UnorientedVirtualTangleDiagram

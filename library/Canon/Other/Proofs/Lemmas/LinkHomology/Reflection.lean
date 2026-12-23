import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Reflection
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Transport
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.Transport
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology

/-!
# The cube of resolutions of a diagram turned over

Turning a diagram over carries the circles of each state to those of the same state, and each
edge of the cube, with its sign, to the same edge.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable (D : UnorientedDiagram) (p : Fin D.numCrossings → Bool)

/-- The bijection of marked points. -/
def reflectPoint : MarkedPoint D ≃ MarkedPoint (D.turnedOver p) :=
  Equiv.sumCongr (D.reflectSlots p) (Equiv.refl _)

theorem reflectPoint_inl (x : Fin D.numCrossings × Fin 4) :
    reflectPoint D p (.inl x) = .inl (D.reflectSlots p x) :=
  rfl

theorem circleThrough_turnedOver_eq_iff (B : Finset (Fin D.numCrossings))
    (x y : Fin D.numCrossings × Fin 4) :
    (D.turnedOver p).circleThrough B (D.reflectSlots p x) =
        (D.turnedOver p).circleThrough B (D.reflectSlots p y) ↔
      D.circleThrough B x = D.circleThrough B y := by
  have h : ∀ z, (D.circleSlots B z).image (D.reflectSlots p) =
      (D.turnedOver p).circleSlots B (D.reflectSlots p z) := fun z =>
    closureUnder_map (D.reflectSlots p) (D.reflectSlots_edge p)
      (D.reflectSlots_smoothPartner p B) z
  simp only [circleThrough, Sum.inl.injEq]
  rw [Subtype.ext_iff, Subtype.ext_iff]
  show (D.turnedOver p).circleSlots B _ = (D.turnedOver p).circleSlots B _ ↔ _
  rw [← h, ← h]
  exact (Finset.image_injective (D.reflectSlots p).injective).eq_iff

theorem circleSetoid_reflectPoint (B : Finset (Fin D.numCrossings)) (z w : MarkedPoint D) :
    (D.turnedOver p).circleSetoid B (reflectPoint D p z) (reflectPoint D p w) ↔
      D.circleSetoid B z w := by
  show (D.turnedOver p).circleOf _ _ = (D.turnedOver p).circleOf _ _ ↔
    D.circleOf B z = D.circleOf B w
  rcases z with x | i <;> rcases w with y | j
  · exact circleThrough_turnedOver_eq_iff D p B x y
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · show (Sum.inr i : (D.turnedOver p).Circle B) = Sum.inr j ↔ (Sum.inr i : D.Circle B) = Sum.inr j
    exact ⟨fun h => congrArg _ (Sum.inr.inj h), fun h => congrArg _ (Sum.inr.inj h)⟩

/-- The bijection of the circles of a state. -/
def reflectCircle (B : Finset (Fin D.numCrossings)) : D.Circle B ≃ (D.turnedOver p).Circle B :=
  Equiv.ofBijective
    (fun C => (D.turnedOver p).circleOf B
      (reflectPoint D p (Function.surjInv (D.circleOf_surjective B) C)))
    ⟨fun C C' h => by
      have := (circleSetoid_reflectPoint D p B _ _).1 h
      exact (Function.surjInv_eq (D.circleOf_surjective B) C).symm.trans
        (this.trans (Function.surjInv_eq (D.circleOf_surjective B) C')),
    fun C => by
      obtain ⟨z, rfl⟩ := (D.turnedOver p).circleOf_surjective _ C
      obtain ⟨w, rfl⟩ := (reflectPoint D p).surjective z
      exact ⟨D.circleOf B w,
        (circleSetoid_reflectPoint D p B _ _).2 (Function.surjInv_eq _ _)⟩⟩

theorem reflectCircle_circleOf (B : Finset (Fin D.numCrossings)) (z : MarkedPoint D) :
    reflectCircle D p B (D.circleOf B z) = (D.turnedOver p).circleOf B (reflectPoint D p z) :=
  (circleSetoid_reflectPoint D p B _ _).2 (Function.surjInv_eq _ _)

/-- The bijection of generators. -/
def reflectGenerator : KhovanovGenerator D ≃ KhovanovGenerator (D.turnedOver p) :=
  (equivSigma D).trans <|
    (Equiv.sigmaCongrRight fun B => Equiv.arrowCongr (reflectCircle D p B) (Equiv.refl _)).trans
      (equivSigma (D.turnedOver p)).symm

theorem reflectGenerator_label (g : KhovanovGenerator D) (x : Fin D.numCrossings × Fin 4) :
    (reflectGenerator D p g).label
        ((D.turnedOver p).circleThrough g.state (D.reflectSlots p x)) =
      g.label (D.circleThrough g.state x) := by
  show g.label ((reflectCircle D p g.state).symm
    ((D.turnedOver p).circleOf g.state (reflectPoint D p (.inl x)))) = _
  rw [← reflectCircle_circleOf, Equiv.symm_apply_apply]
  rfl

theorem reflectGenerator_labelling (B : Finset (Fin D.numCrossings))
    (l : D.Circle B → KhovanovLabel) (z : MarkedPoint D) :
    (labellingEquiv (D := D.turnedOver p) B (reflectGenerator D p ⟨B, l⟩).label).1
        (reflectPoint D p z) =
      (labellingEquiv B l).1 z := by
  show l ((reflectCircle D p B).symm ((D.turnedOver p).circleOf B (reflectPoint D p z))) =
    l (D.circleOf B z)
  rw [← reflectCircle_circleOf, Equiv.symm_apply_apply]

theorem bracketDegree_reflectGenerator (g : KhovanovGenerator D) :
    (reflectGenerator D p g).bracketDegree = g.bracketDegree := by
  show (∑ C, ((reflectGenerator D p g).label C).degree) + (g.state.card : ℤ) = _
  refine congrArg (· + (g.state.card : ℤ)) ?_
  exact Fintype.sum_equiv (reflectCircle D p g.state).symm _ _ fun _ => rfl

/-- The slots `0` and `2` of a crossing lie, in the reflected diagram, on the circles of the
images of those slots. -/
theorem turnedOver_marked_pair (a : Fin D.numCrossings) (B : Finset (Fin D.numCrossings)) :
    let u : MarkedPoint (D.turnedOver p) := .inl (a, 0)
    let v : MarkedPoint (D.turnedOver p) := .inl (a, 2)
    ((D.turnedOver p).circleSetoid B u (reflectPoint D p (.inl (a, 0))) ∧
        (D.turnedOver p).circleSetoid B v (reflectPoint D p (.inl (a, 2)))) ∨
      ((D.turnedOver p).circleSetoid B u (reflectPoint D p (.inl (a, 2))) ∧
        (D.turnedOver p).circleSetoid B v (reflectPoint D p (.inl (a, 0)))) := by
  intro u v
  have hpartner : ∀ s : Fin 4, (D.turnedOver p).circleSetoid B (.inl (a, s))
      (.inl (a, if a ∈ B then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s)) := fun s =>
    ((D.turnedOver p).circleSetoid_inl_iff B).2 (.rel _ _ (Or.inr rfl))
  have h0 := hpartner 0
  have h2 := hpartner 2
  by_cases hp : p a <;> by_cases hb : a ∈ B <;>
    simp [reflectPoint_inl, reflectSlots_apply, hp, hb, u, v] at h0 h2 ⊢ <;>
    first
      | exact Or.inl ⟨h0, h2⟩
      | exact Or.inr ⟨h0, h2⟩

variable {R : Type*} [CommRing R]

/-- Each edge of the cube keeps its coefficient. -/
theorem edgeCoeff_reflectGenerator (h t : R) (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {g k : KhovanovGenerator D} (ha : a ∉ g.state) (hk : k.state = insert a g.state) :
    edgeCoeff h t (D := D.turnedOver p) a (reflectGenerator D p g) (reflectGenerator D p k) =
      edgeCoeff h t a g k := by
  obtain ⟨B, l⟩ := g
  obtain ⟨B₁, l₁⟩ := k
  obtain rfl : B₁ = insert a B := hk
  have hs := hD.isSaddle ha
  have hs' := (hD.turnedOver D p).isSaddle (a := a) ha
  rw [edgeCoeff_eq_saddleMatrix h t hs,
    ← saddleMatrix_transport h t (reflectPoint D p) (circleSetoid_reflectPoint D p B)
      (circleSetoid_reflectPoint D p (insert a B)) hs (turnedOver_marked_pair D p a _)
      (turnedOver_marked_pair D p a _) (labellingEquiv B l) (labellingEquiv _ l₁)
      (labellingEquiv _ (reflectGenerator D p ⟨B, l⟩).label)
      (labellingEquiv _ (reflectGenerator D p ⟨insert a B, l₁⟩).label)
      (reflectGenerator_labelling D p B l) (reflectGenerator_labelling D p _ l₁)]
  exact edgeCoeff_eq_saddleMatrix h t hs' _ _

theorem differentialCoeff_reflectGenerator (h t : R) (hD : D.IsPlanar)
    (g k : KhovanovGenerator D) :
    differentialCoeff h t (reflectGenerator D p g) (reflectGenerator D p k) =
      differentialCoeff h t g k := by
  unfold differentialCoeff
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : a ∉ g.state ∧ k.state = insert a g.state
  · exact (if_pos hc).trans ((congrArg _ (edgeCoeff_reflectGenerator D p h t hD hc.1 hc.2)).trans
      (if_pos hc).symm)
  · exact (if_neg hc).trans (if_neg hc).symm

end Canon.LinkHomology

end

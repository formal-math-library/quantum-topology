import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.JoinedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SaddleStep
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# The circles that the surfaces of steps join

Points carried along join the circles through them exactly as the formal surface of the step
does, and so do those of a saddle.

## Main results

* `ClarkMorrisonWalker.IsCarried.linkClass_eq_of_carriedStrands`;
* `ClarkMorrisonWalker.BandStrands.linkClass_eq_of_joined`,
  `ClarkMorrisonWalker.BandStrands.exists_joined_of_saddle`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- Linked points lie on linked circles. -/
theorem linkClass_eq_of_rel (R : MarkedPoint D.toUnorientedDiagram →
      MarkedPoint D'.toUnorientedDiagram → Prop)
    {P : MarkedPoint D.toUnorientedDiagram} {Q : MarkedPoint D'.toUnorientedDiagram} (h : R P Q) :
    Cobordism.linkClass (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hD' B' q = C') (endCircle hD hD' (inl P)) =
      Cobordism.linkClass (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hD' B' q = C') (endCircle hD hD' (inr Q)) :=
  Cobordism.linkClass_eq_of_link _ ⟨P, Q, h, rfl, rfl⟩

/-- The arc of the oriented resolution is that of a state off its disoriented crossings. -/
theorem closedCircleOf_orientedPartner {x : Fin D.numCrossings × Fin 4}
    (h : ¬IsDisorientedAt D B x.1) :
    closedCircleOf hD B (inl (orientedPartner D x)) = closedCircleOf hD B (inl x) :=
  closedCircleOf_eq_of_cutSetoid (Setoid.symm' _ (cutSetoid_orientedPartner h))

/-- The ends of carried strands have linked circles. -/
theorem IsCarried.linkClass_eq_of_carriedStrands
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {E : Type}
    {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
    {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {slot : Fin D.numCrossings × Fin 4 → E}
    (h : IsCarried σ p q slot) (R : MarkedPoint D.toUnorientedDiagram →
      MarkedPoint D'.toUnorientedDiagram → Prop)
    (hR : ∀ e P Q, p e = some P → q e = some Q → R P Q) {e e' : E} {z z' : EndPoint D D'}
    (he : carriedStrands slot (fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D' B' (σ c)) e e')
    (hz : IsEndAt p q e z) (hz' : IsEndAt p q e' z') :
    Cobordism.linkClass (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hD' B' q = C') (endCircle hD hD' z) =
      Cobordism.linkClass (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hD' B' q = C') (endCircle hD hD' z') := by
  set L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop := fun C C' =>
    ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'
  let Φ : E → Finset (Atom (stateSmoothing hD B) (stateSmoothing hD' B')) := fun e =>
    (p e).elim ((q e).elim ∅ fun Q => Cobordism.linkClass L (endCircle hD hD' (inr Q)))
      fun P => Cobordism.linkClass L (endCircle hD hD' (inl P))
  have hΦ : ∀ {e z}, IsEndAt p q e z → Φ e = Cobordism.linkClass L (endCircle hD hD' z) := by
    rintro e (P | Q) hz <;> simp only [IsEndAt, Sum.elim_inl, Sum.elim_inr] at hz
    · simp [Φ, hz]
    · rcases hP : p e with _ | P
      · simp [Φ, hz, hP]
      · simp only [Φ, hP, Option.elim]
        exact linkClass_eq_of_rel R (hR e P Q hP hz)
  have hlow : ∀ x, Φ (slot x) = Cobordism.linkClass L (inl (closedCircleOf hD B (inl x))) :=
    fun x => hΦ (z := inl (inl x)) (h.lower_slot x)
  have hupp : ∀ x, Φ (slot x) =
      Cobordism.linkClass L (inr (inl (closedCircleOf hD' B' (inl (Prod.map σ id x))))) :=
    fun x => hΦ (z := inr (inl (Prod.map σ id x))) (h.upper_slot x)
  rw [← hΦ hz, ← hΦ hz']
  refine Setoid.ker_def.1 ((carriedStrands_le_iff (s := Setoid.ker Φ)).2
    ⟨fun x => Setoid.ker_def.2 ?_, fun x hx => Setoid.ker_def.2 ?_⟩ he)
  · exact (hlow x).trans ((congrArg (fun C => Cobordism.linkClass L (inl C))
      (closedCircleOf_eq_of_cutSetoid (hD := hD) (cutSetoid_edge x))).trans (hlow _).symm)
  · rcases not_and_or.1 hx with hx | hx
    · exact (hlow x).trans ((congrArg (fun C => Cobordism.linkClass L (inl C))
        (closedCircleOf_orientedPartner hx).symm).trans (hlow _).symm)
    · refine (hupp x).trans (Eq.trans ?_ (hupp _).symm)
      exact congrArg (fun C => Cobordism.linkClass L (inr (inl C)))
        ((closedCircleOf_orientedPartner (x := Prod.map σ id x) hx).symm.trans
          (congrArg (fun y => closedCircleOf hD' B' (inl y)) (h.orientedPartner_eq x)))

namespace BandStrands

variable {band : D.SaddleBand} {hS : (ofLinkDiagram (D.saddle band)).IsPlanar}

/-- The links of a saddle. -/
abbrev bandLink (band : D.SaddleBand) (p : MarkedPoint D.toUnorientedDiagram)
    (q : MarkedPoint (D.saddle band).toUnorientedDiagram) : Prop :=
  q = band.point p ∨
    ((p = band.ends.1 ∨ p = band.ends.2) ∧ (q = band.newEnds.1 ∨ q = band.newEnds.2))

/-- Every common point links its two ends. -/
theorem bandLink_point (band : D.SaddleBand) (x : BandPoint D) :
    bandLink band (pointBefore band x) (pointAfter band x) := by
  rcases x with z | (_ | _)
  exacts [.inl rfl, .inr ⟨.inl rfl, .inl rfl⟩, .inr ⟨.inr rfl, .inr rfl⟩]

/-- The ends of joined strands at a saddle have linked circles. -/
theorem linkClass_eq_of_joined {e e' : BandPoint D} {z z' : EndPoint D (D.saddle band)}
    (he : joined band (IsDisorientedAt D B) e e')
    (hz : IsEndAt (lowerPoint band) (upperPoint band) e z)
    (hz' : IsEndAt (lowerPoint band) (upperPoint band) e' z') :
    Cobordism.linkClass (fun C C' => ∃ p q, bandLink band p q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hS B q = C') (endCircle hD hS z) =
      Cobordism.linkClass (fun C C' => ∃ p q, bandLink band p q ∧ closedCircleOf hD B p = C ∧
        closedCircleOf hS B q = C') (endCircle hD hS z') := by
  set L : (stateSmoothing hD B).Circle → (stateSmoothing hS B).Circle → Prop := fun C C' =>
    ∃ p q, bandLink band p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hS B q = C'
  let Φ : BandPoint D → Finset (Atom (stateSmoothing hD B) (stateSmoothing hS B)) := fun x =>
    Cobordism.linkClass L (endCircle hD hS (inl (pointBefore band x)))
  have hΦ : ∀ {x z}, IsEndAt (lowerPoint band) (upperPoint band) x z →
      Φ x = Cobordism.linkClass L (endCircle hD hS z) := by
    rintro x (P | Q) hz
    · obtain rfl := Option.some.inj hz
      rfl
    · obtain rfl := Option.some.inj hz
      exact linkClass_eq_of_rel _ (bandLink_point band x)
  rw [← hΦ hz, ← hΦ hz']
  refine Setoid.ker_def.1 (joinPair_le (r := before band (IsDisorientedAt D B)) (s := Setoid.ker Φ)
    (fun x y hxy => Setoid.ker_def.2 ?_) (Setoid.ker_def.2 ?_) he)
  · exact congrArg (fun C => Cobordism.linkClass L (inl C)) (closedCircleOf_eq_of_cutSetoid hxy)
  · exact (linkClass_eq_of_rel (bandLink band) (.inr ⟨.inl rfl, .inl rfl⟩)).trans
      (linkClass_eq_of_rel (bandLink band) (P := band.ends.2) (.inr ⟨.inr rfl, .inl rfl⟩)).symm

/-- Linked circles of a saddle have joined points. -/
theorem exists_joined_of_saddle {C : (stateSmoothing hD B).Circle}
    {C' : (stateSmoothing hS B).Circle}
    (h : ∃ p q, bandLink band p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hS B q = C') :
    ∃ e e' P Q, joined band (IsDisorientedAt D B) e e' ∧ lowerPoint band e = some P ∧
      upperPoint band e' = some Q ∧ closedCircleOf hD B P = C ∧ closedCircleOf hS B Q = C' := by
  obtain ⟨P, Q, hPQ | ⟨hP, hQ⟩, hC, hC'⟩ := h
  · exact ⟨inl P, inl P, P, Q, Setoid.refl' _ _, rfl, congrArg some hPQ.symm, hC, hC'⟩
  · obtain ⟨s, rfl⟩ : ∃ s, pointBefore band (inr s) = P :=
      hP.elim (fun e => ⟨false, e.symm⟩) fun e => ⟨true, e.symm⟩
    obtain ⟨t, rfl⟩ : ∃ t, pointAfter band (inr t) = Q :=
      hQ.elim (fun e => ⟨false, e.symm⟩) fun e => ⟨true, e.symm⟩
    have hab := joinPair_rel (before band (IsDisorientedAt D B)) (.inr false) (.inr true)
    refine ⟨inr s, inr t, _, _, ?_, rfl, rfl, hC, hC'⟩
    cases s <;> cases t
    exacts [Setoid.refl' _ _, hab, Setoid.symm' _ hab, Setoid.refl' _ _]

end BandStrands

end Canon.ClarkMorrisonWalker

end

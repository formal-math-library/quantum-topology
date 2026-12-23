import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Cylinders
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Twin

/-!
# Links carried between twins

Two links between states are carried to one another if the points of twins take the one to the
other, up to circles. The cylinders then commute with their surfaces.

## Main definitions

* `LinkHomology.Twin.CarriedLink`.

## Main results

* `LinkHomology.Twin.cylinder_comp_linkEntry`;
* `LinkHomology.Twin.carriedLink_of_circlesAgree`: maps of points that agree on one point of
  every circle.
-/

noncomputable section

namespace Canon.LinkHomology.Twin

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' E E' : LinkDiagram} {τ : Twin D D'} {τ' : Twin E E'}
  {B : Finset (Fin D.numCrossings)} {C : Finset (Fin E.numCrossings)}

/-- The points of the twins take two links between states to one another, up to circles. -/
def CarriedLink (τ : Twin D D') (τ' : Twin E E') (B : Finset (Fin D.numCrossings))
    (C : Finset (Fin E.numCrossings)) :
    Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint E.toUnorientedDiagram → Prop) →
      Option (MarkedPoint D'.toUnorientedDiagram → MarkedPoint E'.toUnorientedDiagram → Prop) →
        Prop
  | none, none => True
  | some R, some R' =>
      (∀ p q, R p q → ∃ p' q', R' p' q' ∧
        markedCircle p' (τ.state B) = markedCircle (τ.point p) (τ.state B) ∧
          markedCircle q' (τ'.state C) = markedCircle (τ'.point q) (τ'.state C)) ∧
      ∀ p' q', R' p' q' → ∃ p q, R p q ∧
        markedCircle (τ.point p) (τ.state B) = markedCircle p' (τ.state B) ∧
          markedCircle (τ'.point q) (τ'.state C) = markedCircle q' (τ'.state C)
  | _, _ => False

/-- Turned round, carried links are carried. -/
theorem CarriedLink.flip {l l'} (h : CarriedLink τ τ' B C l l') :
    CarriedLink τ' τ C B (l.map _root_.flip) (l'.map _root_.flip) := by
  rcases l with _ | R <;> rcases l' with _ | R'
  · trivial
  · exact h
  · exact h
  · refine ⟨fun q p hR => ?_, fun q' p' hR => ?_⟩
    · obtain ⟨p', q', h', hp, hq⟩ := h.1 p q hR
      exact ⟨q', p', h', hq, hp⟩
    · obtain ⟨p, q, h', hp, hq⟩ := h.2 p' q' hR
      exact ⟨q, p, h', hq, hp⟩

/-- Carried links are both there or both missing. -/
theorem CarriedLink.eq_none_iff {l l'} (h : CarriedLink τ τ' B C l l') : l = none ↔ l' = none := by
  rcases l with _ | R <;> rcases l' with _ | R'
  exacts [iff_of_true rfl rfl, h.elim, h.elim, iff_of_false nofun nofun]

variable {k : Type*} [CommRing k] {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
  {hE' : (ofLinkDiagram E').IsPlanar}

/-- The cylinders commute with the entries of carried links. -/
theorem cylinder_comp_linkEntry {l l'} (h : CarriedLink τ τ' B C l l') :
    (τ.cylinder k B ≫ linkEntry k hD' hE' (τ.state B) (τ'.state C) l' :
        StateHom k hD hE' B (τ'.state C)) =
      linkEntry k hD hE B C l ≫ τ'.cylinder k C := by
  rcases l with _ | R <;> rcases l' with _ | R'
  · simp [linkEntry]
  · exact h.elim
  · exact h.elim
  · exact pointSurface_comp_eq_comp k hD hD' hE hE' (τ.markedCircle_point B) τ.point.surjective
      (τ'.markedCircle_point C) τ'.point.surjective h.1 h.2

/-- Maps of points that keep the circles are carried to one another if on each circle there is a
point at which the twins take the one to the other. -/
theorem carriedLink_of_circlesAgree
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint E.toUnorientedDiagram}
    {φ' : MarkedPoint D'.toUnorientedDiagram → MarkedPoint E'.toUnorientedDiagram}
    (hφ : CirclesAgree φ B C) (hφ' : CirclesAgree φ' (τ.state B) (τ'.state C))
    (h : ∀ p, ∃ p₀, markedCircle p₀ B = markedCircle p B ∧ τ'.point (φ p₀) = φ' (τ.point p₀)) :
    (∀ p, markedCircle (τ'.point (φ p)) (τ'.state C) =
      markedCircle (φ' (τ.point p)) (τ'.state C)) ∧
      CarriedLink τ τ' B C (some fun p q => q = φ p) (some fun p q => q = φ' p) := by
  have key : ∀ p, markedCircle (τ'.point (φ p)) (τ'.state C) =
      markedCircle (φ' (τ.point p)) (τ'.state C) := fun p => by
    obtain ⟨p₀, hp₀, e⟩ := h p
    exact ((τ'.markedCircle_point C _ _).2 ((hφ _ _).2 hp₀.symm)).trans
      ((congrArg (markedCircle · _) e).trans ((hφ' _ _).2 ((τ.markedCircle_point B _ _).2 hp₀)))
  refine ⟨key, fun p q e => ⟨τ.point p, φ' (τ.point p), rfl, rfl, ?_⟩,
    fun p' q' e => ⟨τ.point.symm p', φ (τ.point.symm p'), rfl, ?_, ?_⟩⟩
  · exact (e ▸ key p).symm
  · rw [Equiv.apply_symm_apply]
  · rw [e, key, Equiv.apply_symm_apply]

end Canon.LinkHomology.Twin

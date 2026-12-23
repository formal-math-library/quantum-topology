import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedColour

/-!
# Chains of a pushed state and their colours

A chain off the curve of a leaf stays off it and either leads to the origin of a point of the
pushed state or is a circle. Colours are constant on chains and vanish at endpoints.

## Main results

* `Canon.Flyping.Leaf.exists_face_source`, `Canon.Flyping.Leaf.exists_hole_source`
* `Canon.Flyping.Leaf.colour_endpoint`
-/

namespace Canon.Flyping.Leaf

open Relation

variable {C : Type} {F : Frame C} {S : State F} {L : Leaf S}

/-- What passes chords and joins is constant along a chain in white faces. -/
theorem apply_faceChain {β : Type*} (f : S.FaceItem → β) (h₁ : ∀ p, f (S.faceMate p) = f p)
    (h₂ : ∀ p, f (L.partner p) = f p) {p q : S.FaceItem} (h : EqvGen L.FaceChain p q) :
    f p = f q :=
  Setoid.eqvGen_le (s := Setoid.ker f)
    (by rintro p q (rfl | rfl); exacts [(h₁ p).symm, (h₂ p).symm]) h

/-- What passes chords, joins and cancelled pairs is constant along a chain in black faces. -/
theorem apply_holeChain {β : Type*} (f : S.HoleItem → β) (h₁ : ∀ q, f (S.holeMate q) = f q)
    (h₂ : ∀ q, f (L.holePartner q) = f q) {p q : S.HoleItem} (h : EqvGen L.HoleChain p q) :
    f p = f q :=
  Setoid.eqvGen_le (s := Setoid.ker f)
    (by rintro p q (rfl | rfl); exacts [(h₁ p).symm, (h₂ p).symm]) h

/-- A chain in white faces stays on or off the curve. -/
theorem curve_faceChain {p q : S.FaceItem} (h : EqvGen L.FaceChain p q) :
    L.Curve (.inl p) ↔ L.Curve (.inl q) := by
  refine Eq.to_iff (apply_faceChain (fun p => L.Curve (.inl p))
    (fun p => propext (L.curve_faceMate p)) (fun p => propext ⟨fun h => ?_, fun h => ?_⟩) h)
  · by_contra h'
    exact L.not_curve_partner h' h
  · by_contra h'
    have := L.not_curve_partner h'
    rw [L.partner_partner] at this
    exact this h

/-- A chain in black faces stays on or off the curve. -/
theorem curve_holeChain {p q : S.HoleItem} (h : EqvGen L.HoleChain p q) :
    L.Curve (S.holeTop p) ↔ L.Curve (S.holeTop q) := by
  refine Eq.to_iff (apply_holeChain (fun p => L.Curve (S.holeTop p))
    (fun p => propext (L.curve_holeMate p)) (fun p => propext ⟨fun h => ?_, fun h => ?_⟩) h)
  · by_contra h'
    exact L.not_curve_holePartner h' h
  · by_contra h'
    have := L.not_curve_holePartner h'
    rw [L.holePartner_holePartner] at this
    exact this h

/-- Every chain in a white face off the curve leads to an origin or is a circle. -/
theorem exists_face_source {p : S.FaceItem} (hp : ¬ L.Curve (.inl p)) :
    ∃ x : L.pushedMarks.FaceItem ⊕ L.FaceCircle,
      EqvGen L.FaceChain (x.elim L.origin fun c => c.1.out) p := by
  by_cases h : ∃ x, EqvGen L.FaceChain (L.origin x) p
  · exact ⟨.inl h.choose, h.choose_spec⟩
  push Not at h
  let c : Quotient (EqvGen.setoid L.FaceChain) := Quotient.mk _ p
  refine ⟨.inr ⟨c, fun p' hp' => ⟨fun hc => hp ?_, fun x hx => h x ?_⟩⟩, ?_⟩
  · exact (curve_faceChain (Quotient.exact hp')).1 hc
  · exact hx ▸ Quotient.exact hp'
  · exact Quotient.exact c.out_eq

/-- Every chain in a black face off the curve leads to an origin or is a circle. -/
theorem exists_hole_source {q : S.HoleItem} (hq : ¬ L.Curve (S.holeTop q)) :
    ∃ x : L.pushedMarks.HoleItem ⊕ L.HoleCircle,
      EqvGen L.HoleChain (x.elim L.holeOrigin fun c => c.1.out) q := by
  by_cases h : ∃ x, EqvGen L.HoleChain (L.holeOrigin x) q
  · exact ⟨.inl h.choose, h.choose_spec⟩
  push Not at h
  let c : Quotient (EqvGen.setoid L.HoleChain) := Quotient.mk _ q
  refine ⟨.inr ⟨c, fun q' hq' => ⟨fun hc => hq ?_, fun x hx => h x ?_⟩⟩, ?_⟩
  · exact (curve_holeChain (Quotient.exact hq')).1 hc
  · exact hx ▸ Quotient.exact hq'
  · exact Quotient.exact c.out_eq

/-- The colours are constant on the chains in white faces. -/
theorem colour_faceChain (g : L.colours) {p p' : S.FaceItem} (h : EqvGen L.FaceChain p p') :
    g.1.1 p = g.1.1 p' :=
  apply_faceChain g.1.1 (fun p => (g.2.1 p).1) (fun p => (g.2.1 p).2) h

/-- The colours are constant on the chains in black faces. -/
theorem colour_holeChain (g : L.colours) {q q' : S.HoleItem} (h : EqvGen L.HoleChain q q') :
    g.1.2 q = g.1.2 q' :=
  apply_holeChain g.1.2 (fun q => (g.2.2.1 q).1) (fun q => (g.2.2.1 q).2) h

/-- A colour vanishes at the endpoints. -/
theorem colour_endpoint (g : L.colours) (e : S.Endpoint) : g.1.1 (.inl e) = 0 := by
  obtain ⟨⟨g₁, g₂⟩, -, -, h₃, -, h₅, -⟩ := g
  by_cases hc : L.Curve (.inl (.inl e))
  · exact h₃ _ hc
  obtain ⟨x, hx⟩ := L.exists_origin hc (L.partner_eq_self_iff.2 fun ⟨q, hq⟩ => by
    rcases hq with ⟨k, a, b, he, -⟩ | ⟨k, a, b, -, he, -⟩ <;> cases he)
  rcases x with x | v
  · exact (congrArg g₁ hx).symm.trans (h₅ x)
  · obtain ⟨j, hj, -⟩ := L.origin_inr_cases v.1 v.2
    rw [hj] at hx
    cases hx

end Canon.Flyping.Leaf

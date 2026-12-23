import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.SurfaceOfPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Published3.PolyhedralGluing.Coorientation

/-!
# Transverse orientations of patterns

The certificate of knottedness orients a surface transversely by saying at every point of its
pattern whether the dart there crosses the surface upwards. These are the official transverse
orientations, whose sign is positive at such a point, with the same intersection numbers.

## Main results

* `Published3.Links.PatternedComplex.isCoorientation_iff`: the transverse orientations.
* `Published3.Links.PatternedComplex.exists_isCoorientation`: all of them arise in this way.
* `Published3.Links.PatternedComplex.signedCount_eq`: the intersection numbers.
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex PolyhedralGluing

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- **Transverse orientations**: a choice of the points that are crossed upwards is one of the
proofs exactly when the signs of the crossings form an official one. -/
theorem isCoorientation_iff : P.IsCoorientation s ↔
    ∃ o : (surface P).Coorientation, ∀ p, o.sign p = if s p then 1 else -1 := by
  have hnot : ∀ b c : Bool, (if b then (1 : ℤˣ) else -1) = -(if c then 1 else -1) ↔ b = !c := by
    decide
  constructor
  · intro h
    exact ⟨⟨fun p => if s p then 1 else -1,
      fun p => (hnot _ _).2 ((congrArg s (reverse_flip P p)).trans (h.flip p)),
      fun p hp => have hp' := (C.glue_ne_iff _).1 hp
        (hnot _ _).2 ((congrArg s (reverse_glue P hp')).trans (h.glue p hp')),
      fun p => (hnot _ _).2 (h.arc p)⟩, fun _ => rfl⟩
  · rintro ⟨o, ho⟩
    have key : ∀ {p q : Point P.count}, o.sign q = -o.sign p → s q = !s p := fun {p q} h =>
      (hnot _ _).1 ((ho q).symm.trans (h.trans (congrArg _ (ho p))))
    exact ⟨fun p => key (reverse_flip P p ▸ o.sign_flip p), fun p => key (o.sign_arc p),
      fun p hp => key (reverse_glue P hp ▸ o.sign_glue p ((C.glue_ne_iff _).2 hp))⟩

/-- Every official transverse orientation comes from one of the proofs. -/
theorem exists_isCoorientation (o : (surface P).Coorientation) :
    ∃ s, P.IsCoorientation s ∧ ∀ p, o.sign p = if s p then 1 else -1 := by
  have h : ∀ p, o.sign p = if decide (o.sign p = 1) then 1 else -1 := fun p => by
    rcases Int.units_eq_one_or (o.sign p) with h | h <;> simp [h]
  exact ⟨_, isCoorientation_iff.2 ⟨o, h⟩, h⟩

/-- **The intersection numbers** of the edges agree. -/
theorem signedCount_eq {o : (surface P).Coorientation} (h : ∀ p, o.sign p = if s p then 1 else -1)
    (d : Fin C.size) : P.signedCount s d = o.signedCount d :=
  have key : ∀ b : Bool, Pattern.sideSign b = ((if b then 1 else -1 : ℤˣ) : ℤ) := by decide
  Finset.sum_congr rfl fun i _ => (key _).trans (congrArg Units.val (h ⟨d, i⟩)).symm

end Published3.Links.PatternedComplex

import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSkein

/-!
# The bracket on classical diagrams

The bracket with value `1` on a circle, taken on nonempty classical diagrams and `0` elsewhere,
is unchanged by regular isotopy, gets `-A^(±3)` from a curl and has the bracket recursion at a
crossing and at the switched one. So it is a model for the axioms of Kauffman's invariants.
-/

noncomputable section

open LaurentPolynomial

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

open Classical in
/-- The bracket that is `1` on a circle on nonempty classical diagrams, `0` elsewhere. -/
def classicalBracket (D : UnorientedDiagram) : ℤ[T;T⁻¹] :=
  if D.IsPlanar ∧ D.numComponents ≠ 0 then D.reducedKauffmanBracket else 0

/-- The curl factor `-A³` of the bracket, as a unit. -/
def curlFactor : (ℤ[T;T⁻¹])ˣ :=
  ⟨-T 3, -T (-3), by rw [neg_mul_neg, ← T_add]; simp, by rw [neg_mul_neg, ← T_add]; simp⟩

/-- On nonempty classical diagrams the classical bracket is the bracket. -/
theorem classicalBracket_of_isPlanar (hD : D.IsPlanar) (hne : D.numComponents ≠ 0) :
    D.classicalBracket = D.reducedKauffmanBracket := by
  rw [classicalBracket, if_pos ⟨hD, hne⟩]

/-- The classical bracket of `n ≥ 1` circles is `δ ^ (n - 1)`. -/
theorem classicalBracket_circles {n : ℕ} (hn : n ≠ 0) :
    (circles n).classicalBracket = circleValue ^ (n - 1) := by
  have : IsEmpty (Fin (circles n).numCrossings) := Fin.isEmpty
  have hp : (circles n).IsPlanar := show (circles 0).IsPlanar by unfold IsPlanar; decide
  rw [classicalBracket_of_isPlanar hp ((numComponents_ne_zero_iff _).2 (Or.inr hn)),
    reducedKauffmanBracket,
    sum_state_eq_of_isEmpty]
  have e : (circles n).stateCircles ∅ = n := by
    show numClassesUnder (circles 0).edge ((circles 0).smoothPartner ∅) + n = n
    rw [show numClassesUnder (circles 0).edge ((circles 0).smoothPartner ∅) = 0 by decide,
      zero_add]
  rw [e]
  show T ((0 : ℤ) - 2 * ((0 : ℕ) : ℤ)) * _ = _
  simp

/-- The classical bracket is invariant under regular isotopy of planar codes. -/
theorem classicalBracket_eq_of_regularEquiv {D' : UnorientedDiagram} (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (h : D.RegularEquiv D') : D.classicalBracket = D'.classicalBracket := by
  by_cases hne : D.numComponents = 0
  · rw [classicalBracket, classicalBracket, if_neg fun h' => h'.2 hne,
      if_neg fun h' => h'.2 (h.numComponents_eq ▸ hne)]
  · rw [classicalBracket_of_isPlanar hD hne,
      classicalBracket_of_isPlanar hD' (h.numComponents_eq ▸ hne), h.reducedKauffmanBracket_eq]

/-- A curl multiplies the classical bracket by `-A³` or its inverse. -/
theorem IsKink.classicalBracket_eq {D' : UnorientedDiagram} {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hk : D.IsKink c s) (he : D.IsErasure {c} D' e) :
    D.classicalBracket = (if Even (s : ℕ) then (curlFactor : ℤ[T;T⁻¹])
      else ↑curlFactor⁻¹) * D'.classicalBracket := by
  have hne : D.numComponents ≠ 0 := D.numComponents_ne_zero_iff.2 (Or.inl (Fin.pos c).ne')
  rw [classicalBracket_of_isPlanar hD hne,
    classicalBracket_of_isPlanar hD' (he.numComponents_eq ▸ hne),
    hk.reducedKauffmanBracket_eq he]
  simp only [Nat.even_iff]
  rfl

/-- The classical bracket vanishes off the nonempty classical diagrams. -/
theorem classicalBracket_eq_zero (h : ¬(D.IsPlanar ∧ D.numComponents ≠ 0)) :
    D.classicalBracket = 0 := by
  rw [classicalBracket, if_neg h]

/-- The bracket recursion at a crossing and at the switched crossing. -/
theorem classicalBracket_skein (hD : D.IsPlanar) (c : Fin D.numCrossings) :
    D.classicalBracket = T 1 * (D.smooth c false).classicalBracket +
        T (-1) * (D.smooth c true).classicalBracket ∧
      (D.switchCrossing c).classicalBracket = T 1 * (D.smooth c true).classicalBracket +
        T (-1) * (D.smooth c false).classicalBracket := by
  have hne : D.numComponents ≠ 0 := D.numComponents_ne_zero_iff.2 (Or.inl (Fin.pos c).ne')
  have hne' : (D.switchCrossing c).numComponents ≠ 0 :=
    (D.switchCrossing c).numComponents_ne_zero_iff.2 (Or.inl (Fin.pos c).ne')
  have hs : ∀ b, (D.smooth c b).classicalBracket = (D.smooth c b).reducedKauffmanBracket :=
    fun b => classicalBracket_of_isPlanar (hD.smooth c b)
      ((numComponents_ne_zero_iff _).2 (D.smooth_numCrossings_ne_zero_or c b))
  rw [classicalBracket_of_isPlanar hD hne,
    classicalBracket_of_isPlanar
      (show (D.switchCrossing c).IsPlanar from (D.isPlanar_rotate_iff _).2 hD) hne', hs, hs]
  exact ⟨D.reducedKauffmanBracket_eq_smooth c, D.reducedKauffmanBracket_switchCrossing c⟩

end Canon.UnorientedDiagram

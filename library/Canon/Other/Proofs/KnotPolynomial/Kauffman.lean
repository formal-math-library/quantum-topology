import Canon.Other.Proofs.KnotPolynomial.Skein
import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# The Kauffman polynomials

The two-variable polynomial of Kauffman starts from a regular isotopy invariant `Λ` of unoriented
diagrams, which a positive curl multiplies by `a`; the writhe corrects it to an invariant `F` of
oriented links. Its Dubrovnik form differs in the signs of the skein relation. The polynomial `Q`
of Brandt, Lickorish, Millett and Ho is the invariant of unoriented links with the same relation
and no framing variable.

At a crossing, the slots `0` and `2` are under and `A` joins `0` to `1`. A monogon between the
slots `s` and `s + 1` is therefore a positive curl exactly when `s` is even, whatever the
orientation.
-/

noncomputable section

namespace Canon

variable {R : Type*} [CommRing R]

/-- A regular isotopy invariant with curl factor `a`: a function of unoriented diagrams that is
unchanged by the second and third moves and gets the factor `a` from a positive curl and `a⁻¹`
from a negative one.

-/
structure IsRegularInvariant (a : Rˣ) (Φ : UnorientedDiagram → R) : Prop where
  /-- Renumbering a code and the second and third moves do not change the value. -/
  invariant : ∀ (D D' : UnorientedDiagram), D.IsPlanar → D'.IsPlanar →
    D.IsIso D' ∨ D.IsReidemeisterTwo D' ∨ D.IsReidemeisterThree D' → Φ D = Φ D'
  /-- Removing a curl. -/
  curl : ∀ (D D' : UnorientedDiagram) (c : Fin D.numCrossings) (s : Fin 4) e,
    D.IsPlanar → D'.IsPlanar → D.IsKink c s → D.IsErasure {c} D' e →
    Φ D = (if Even (s : ℕ) then (a : R) else (↑a⁻¹ : R)) * Φ D'
  /-- The value outside the domain. -/
  eq_zero_of_not_isPlanar : ∀ D, ¬D.IsPlanar → Φ D = 0

/-- Kauffman's invariant `Λ` with parameters `a` and `z`: a regular isotopy invariant with curl
factor `a` that is `1` on a circle and for which a crossing plus the switched crossing is `z`
times the sum of the two smoothings.

-/
structure IsKauffmanLambda (a : Rˣ) (z : R) (Φ : UnorientedDiagram → R) : Prop
    extends IsRegularInvariant a Φ where
  /-- The value on a circle is `1`. -/
  circle : Φ (.circles 1) = 1
  /-- The value on the empty diagram. -/
  eq_zero_of_numComponents_eq_zero : ∀ D, D.numComponents = 0 → Φ D = 0
  /-- The skein relation. -/
  skein : ∀ D : UnorientedDiagram, D.IsPlanar → ∀ c,
    Φ D + Φ (D.switchCrossing c) = z * (Φ (D.smooth c false) + Φ (D.smooth c true))

/-- The Dubrovnik form of Kauffman's invariant with parameters `a` and `z`: as `Λ`, with the
relation that a crossing minus the switched crossing is `z` times the `A`-smoothing minus the
`B`-smoothing, and with the factor `(a - a⁻¹) / z + 1` for a circle beside a diagram.

-/
structure IsDubrovnikPolynomial (a : Rˣ) (z : R) (Φ : UnorientedDiagram → R) : Prop
    extends IsRegularInvariant a Φ where
  /-- The value on a circle is `1`. -/
  circle : Φ (.circles 1) = 1
  /-- The value on the empty diagram. -/
  eq_zero_of_numComponents_eq_zero : ∀ D, D.numComponents = 0 → Φ D = 0
  /-- The skein relation. -/
  skein : ∀ D : UnorientedDiagram, D.IsPlanar → ∀ c,
    Φ D - Φ (D.switchCrossing c) = z * (Φ (D.smooth c false) - Φ (D.smooth c true))
  /-- A circle beside a diagram has the factor `(a - a⁻¹) / z + 1`, multiplied out by `z`. -/
  split_circle : ∀ D : UnorientedDiagram, D.IsPlanar → D.numComponents ≠ 0 →
    z * (Φ D.addCircle - Φ D) = ((a : R) - (↑a⁻¹ : R)) * Φ D

/-- A Kauffman polynomial with parameters `a` and `z`: a function of nonempty oriented link types
that is `a^(-w(D)) Λ(D)` for every diagram `D` of the link, `w` being the writhe and `Λ` taken on
the diagram without its orientation.
-/
def IsKauffmanPolynomial (a : Rˣ) (z : R) (F : NonemptyLinkType → R) : Prop :=
  ∃ Φ, IsKauffmanLambda a z Φ ∧ ∀ (L : Link) (h : L.numComponents ≠ 0) (D : LinkDiagram),
    D.Represents L → F (.of L h) = (↑(a ^ (-D.writhe)) : R) * Φ D.toUnorientedDiagram

/-- A regular isotopy invariant takes the same value on regularly isotopic codes. -/
theorem IsRegularInvariant.regular {a : Rˣ} {Φ : UnorientedDiagram → R}
    (h : IsRegularInvariant a Φ) (D D' : UnorientedDiagram) (hD : D.IsPlanar) (_hD' : D'.IsPlanar)
    (he : D.RegularEquiv D') : Φ D = Φ D' := by
  suffices key : (D.IsPlanar ↔ D'.IsPlanar) ∧ (D.IsPlanar → Φ D = Φ D') from key.2 hD
  clear hD _hD'
  induction he with
  | rel x y r =>
    rcases r with r | ⟨x', y', hx, hy, px, py, r⟩
    · exact ⟨r.isPlanar_iff, fun p => h.invariant x y p (r.isPlanar_iff.1 p) (Or.inl r)⟩
    · have qx := hx.isPlanar_iff.2 px
      have qy := hy.isPlanar_iff.2 py
      refine ⟨iff_of_true qx qy, fun _ => ?_⟩
      rw [h.invariant x x' qx px (Or.inl hx), h.invariant y y' qy py (Or.inl hy)]
      exact r.elim (fun r => h.invariant _ _ px py (Or.inr r))
        fun r => (h.invariant _ _ py px (Or.inr r)).symm
  | refl x => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun p => (ih.2 (ih.1.2 p)).symm⟩
  | trans x y z _ _ ih ih' => exact ⟨ih.1.trans ih'.1, fun p => (ih.2 p).trans (ih'.2 (ih.1.1 p))⟩

/-- Kauffman's `Λ` is `0` off nonempty classical diagrams. -/
theorem IsKauffmanLambda.eq_zero {a : Rˣ} {z : R} {Φ : UnorientedDiagram → R}
    (h : IsKauffmanLambda a z Φ) (D : UnorientedDiagram)
    (hD : ¬(D.IsPlanar ∧ D.numComponents ≠ 0)) : Φ D = 0 :=
  (not_and_or.1 hD).elim (h.eq_zero_of_not_isPlanar D) fun hn =>
    h.eq_zero_of_numComponents_eq_zero D (not_not.1 hn)

/-- The Dubrovnik polynomial is `0` off nonempty classical diagrams. -/
theorem IsDubrovnikPolynomial.eq_zero {a : Rˣ} {z : R} {Φ : UnorientedDiagram → R}
    (h : IsDubrovnikPolynomial a z Φ) (D : UnorientedDiagram)
    (hD : ¬(D.IsPlanar ∧ D.numComponents ≠ 0)) : Φ D = 0 :=
  (not_and_or.1 hD).elim (h.eq_zero_of_not_isPlanar D) fun hn =>
    h.eq_zero_of_numComponents_eq_zero D (not_not.1 hn)

/-- A `Q` invariant with parameter `z`: a function of nonempty unoriented link types that is `1`
on the unknot and satisfies `Q₊ + Q₋ = z (Q_A + Q_B)` on every skein quadruple.
-/
structure IsQInvariant (z : R) (Q : NonemptyUnorientedLinkType → R) : Prop where
  /-- The value on the unknot is `1`. -/
  unknot : ∀ (L : Link) (h : L.numComponents ≠ 0), L.IsUnknot → Q (.of L h) = 1
  /-- The skein relation. -/
  skein : ∀ (L₁ L₂ LA LB : Link) (h₁ : L₁.numComponents ≠ 0) (h₂ : L₂.numComponents ≠ 0)
    (hA : LA.numComponents ≠ 0) (hB : LB.numComponents ≠ 0), L₁.IsSkeinQuadruple L₂ LA LB →
    Q (.of L₁ h₁) + Q (.of L₂ h₂) = z * (Q (.of LA hA) + Q (.of LB hB))

end Canon

/-
Lescop's global surgery formula: proofs.
-/
import Canon.Bridge.Proofs.Lescop.WellDefined
import Canon.Lescop.Invariant.Statements

/-!
# The Casson–Walker–Lescop invariant: proofs

The formula has one value on every framed link, and `(-1)^(b₋) F` is kept by isotopy and by
Fenn–Rourke moves, so it is an invariant of closed connected oriented 3-manifolds.  The comparison
with Walker's invariant is in `Canon.Lescop.Invariant.Proofs.Walker`, the values for positive
first Betti number in `Canon.Lescop.Invariant.Proofs.Alexander`.
-/

open scoped Manifold

namespace Lescop

/-- **Well-definedness of Lescop's global surgery formula.**

Route: Vogel's moves identify the coefficient `ζ` read from any diagram with that of the
Alexander–Conway function of the link in space (`Lescop.isZeta_iff`), so the formula has one
value on every framed link and forgets numbering and directions.  At a Fenn–Rourke blow-down the
change of meridians along the unknot relates the potential functions of the sublinks with an
auxiliary knot (`Kirby.IsFennRourkeBlowDown.exists_twistData`).  These functions satisfy Torres'
relation (`Canon.Link.IsSublinkNumerator.torres`), and an identity of power series gives the change
of the sum (`Lescop.formulaSum_blowDown`).  The theorems of Fenn–Rourke
(`Kirby.fennRourkeEquivalent_of_diffeomorphic`) and Lickorish–Wallace (`Aarhus.exists_isSurgery`)
give the invariant of manifolds.
Departure: invariance is proved by blow-downs from the transformation of the Alexander
polynomial, not by Lescop's study of surgeries in rational homology spheres. -/
theorem globalSurgeryFormula_wellDefined_proved :
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃! x : ℚ, IsFormulaValue L x) ∧
    (∀ (n n' : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (M M' : BordismB.ClosedOrientedManifold 3),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
      M.orientation.Diffeomorphic M'.orientation →
      ∀ x x' : ℚ, IsFormulaValue L x → IsFormulaValue L' x' →
        (-1) ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia * x =
          (-1) ^ ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia * x') ∧
    ∀ M : BordismB.ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      (∃! z : ℚ, IsLescopInvariant M z) ∧
        ∀ M' : BordismB.ClosedOrientedManifold 3, M.orientation.Diffeomorphic M'.orientation →
          ∀ z : ℚ, IsLescopInvariant M z ↔ IsLescopInvariant M' z :=
  wellDefined

end Lescop

/-
Towers of handles agree on the objects of pairs of handlebodies with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.PairModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandlePushes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowersAgree

/-!
# Towers of handles for pairs with signs

When the objects of a theory of surfaces have residually finite groups of automorphisms, towers of
handles give the same maps in any order.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceNecks.towersAgree`: towers of handles agree.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy Bruschlinsky
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {C : Type u} [Category.{v} C]
  {T : SurfaceTheory f C}

/-- **Towers of handles agree** on the objects of pairs of handlebodies when the automorphisms of
the objects of paths are residually finite groups. -/
theorem SurfaceNecks.towersAgree (B : SurfaceNecks T)
    (hT : ∀ {E : PointedDiagram} (m : Fin E.k) (κ : H1 E.Surface) {S : TupleSystem E}
      {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
      {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface} (r : CirclePath S ha hb hx Z),
      Group.ResiduallyFinite (Aut ((T.on E m κ).obj r))) :
    B.pairModel.toBendTheory.TowersAgree := by
  obtain ⟨h, h'⟩ := B.pairModel.toBendTheory.commutes_and_birthsAgree fun {F} P => by
    obtain ⟨g, Q, e⟩ : ∃ (g : ℕ) (Q : SignedPair (modelSurface g)),
      B.pairModel.toBendTheory.obj P = modelObj T Q := ⟨_, _, rfl⟩
    rw [e]
    match g with
    | 0 => exact (isEmpty_bodyPair.false Q.chern).elim
    | g + 1 => exact hT _ _ _
  exact BendTheory.towersAgree h h'

end RefinedNotions.SignedNaturality

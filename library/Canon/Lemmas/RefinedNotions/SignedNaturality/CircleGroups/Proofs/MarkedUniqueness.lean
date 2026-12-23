/-
Uniqueness of the changes of circles over marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideUniqueness
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceComplexes

/-!
# Uniqueness of changes of circles over marked surfaces

Over a marked surface the edges on the lower families count for the twist of the signs.  Each two
regular paths have at most one change of the lower circles.

## Main results

* `RefinedNotions.SignedNaturality.eq_lower_marked`: uniqueness.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis
open FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {i j l : Fin N} {T T' : Set (Fin N)}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} (H : IsSideSetting M m .hat T T' S)
  {W : C(M.Surface, Circle)} {X : MarkedSurface M.Surface} {B : MultiAnalyticData (markedMulti M X)}
  {P Q R : MarkedPath (M := M) X} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
include H

/-- **Changes of the lower circles** are unique. -/
theorem eq_lower_marked (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
    (hQ : B.IsRegularPath 3 j l hjl Q) (hR : B.IsRegularPath 3 i l hil R)
    {φ φ' : (SignRule.pathComplex (D := markedMulti M X) (sideRule W T X) m Q
      (markedPoint M X j l '' S j l)).group ⟶ (SignRule.pathComplex (D := markedMulti M X)
        (sideRule W T X) m R (markedPoint M X i l '' S i l)).group}
    (hφ : SignRule.IsLowerHom (D := markedMulti M X) (sideRule W T X) B m hij Q R φ)
    (hφ' : SignRule.IsLowerHom (D := markedMulti M X) (sideRule W T X) B m hij Q R φ') : φ = φ' :=
  have h : ∀ b ∈ T', (markedMulti M X).curve b ∉ (markedMulti M X).curve '' T := fun b hb h =>
    H.ne b ((injective_curve (markedMulti M X)).mem_set_image.1 h) b hb rfl
  eq_lower_of_isSideSetting (H.marked X) hi hj hl (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
    (h l hl) hQ hR hφ hφ'

end RefinedNotions.SignedNaturality

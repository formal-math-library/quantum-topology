import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space

/-!
# Loops of a field theory at the unit

The framed bordisms have a point over the empty pointed set, and loops which receive a levelwise
equivalence from a classifying diagram have each point in the component of an object.

## Main results

* `Canon.PBordFr.nonempty_extend_zero`;
* `Canon.exists_object_of_classifyingGamma`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- A diagram receiving framed bordisms has a point over the empty pointed set. -/
theorem PBordFr.nonempty_extend_zero {n : ℕ} {B : GammaSpace.{0} n} (η : PBordFr n ⟶ B) :
    Nonempty (((GammaSpace.extend (B ⋙ SSet.uliftFunctor.{u + 1, 0})).obj
      (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) := by
  let b : ((PBordFr n).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌ :=
    ((PBordFr n).map (X := (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌))
      (Y := (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) (⟨fun _ ↦ none⟩, 𝟙 _)).app (op ⦋0⦌)
        (PBordFr.point n)
  exact ⟨ULift.up.{u + 1} (α := (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) b)⟩

/-- Under a levelwise weak equivalence from the classifying diagram of a symmetric monoidal
quasicategory every point is in the component of an object. -/
theorem exists_object_of_classifyingGamma {S : SymmetricMonoidalQuasicategory.{u}}
    {L : GammaSpace.{u} 1}
    (w : classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram) ⟶ L)
    (hw : IsLevelwiseWeakEquivalence w) (b : L.Object) :
    ∃ s : (classifyingDiagram S.underlying).Object,
      SSet.π₀.mk (X := L.obj (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌))
          ((w.app (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk b := by
  obtain ⟨c, hc⟩ := (hw (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk b)
  induction c with | mk s =>
  exact ⟨s, hc⟩

end Canon

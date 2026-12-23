import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.Modifications
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros

/-!
# Base changes of sections with finitely many zeros

## Main result

* `MainEquivalence.SectionOfLine.HasDegree.of_mapOver`: base changes have the same degree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {S A : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}

/-- **Base changes of a section** have as many zeros. -/
theorem SectionOfLine.HasDegree.of_mapOver {m : ℕ} (hs : s.HasDegree m) {f : S ⟶ A}
    (e : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (he : e.hom ≫ s.toFun = s'.toFun) :
    s'.HasDegree m := fun K _ _ _ y => by
  obtain ⟨x, hx⟩ := hs K (y ≫ (algSpec (.of k)).map f.op)
  exact ⟨x, hx.of_mapOver (MonoidalCategory.whiskerLeft_comp _ _ _) (.ofPullback ℓ _)
    ((MapOver.ofPullback L (X ◁ y)).compOver e rfl) rfl
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) he))⟩

end MainEquivalence

end

import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.EdgeValues

/-!
# Test points with parts of their operations

Let test points lie over operations and let a space over the operations have a point for each test
point with a part of its operation, functorially.  For a chain of operators the test points with a
map from their operation to a part of the chain then give points over the parts.

## Main definitions

* `SatakeTheory.PartTest o σ`: the test points with parts of a chain.
* `SatakeTheory.testPoints`: their points.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n m : ℕ}
  {T : Type (u + 1)} [Category.{u} T] (o : T ⥤ Operation π)

/-- The test points with a map from their operation to a part of a chain. -/
abbrev PartTest (σ : ComposableArrows O n) : Type (u + 1) :=
  Comma o (SubOperation.toOperation σ)

/-- The test points with a part of their operation. -/
abbrev OperationTest : Type (u + 1) :=
  Comma o (𝟭 (Operation π))

namespace PartTest

variable (σ : ComposableArrows O n)

/-- The part of the operation of a test point. -/
def toOperationTest : PartTest o σ ⥤ OperationTest o where
  obj c := ⟨c.left, (SubOperation.toOperation σ).obj c.right, c.hom⟩
  map f := ⟨f.left, (SubOperation.toOperation σ).map f.right, f.w⟩

/-- Parts of a face of a chain are parts of the chain. -/
def restrict (τ : Fin (m + 1) →o Fin (n + 1)) :
    PartTest o (σ.whiskerLeft τ.monotone.functor) ⥤ PartTest o σ where
  obj c := ⟨c.left, (SubOperation.restrict σ τ).obj c.right, c.hom⟩
  map f := ⟨f.left, (SubOperation.restrict σ τ).map f.right, f.w⟩

end PartTest

variable {o} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) (σ : ComposableArrows O n)

/-- **The points over the parts of a chain** of test points with parts. -/
def testPoints : nerve (PartTest o σ) ⟶ partPoints ω σ :=
  pullback.lift (smallNerveMap (Comma.snd _ _)) (nerveMap (PartTest.toOperationTest o σ) ≫ G)
    (by rw [Category.assoc, hG]; rfl)

theorem testPoints_fst : testPoints hG σ ≫ pullback.fst _ _ = smallNerveMap (Comma.snd _ _) :=
  pullback.lift_fst _ _ _

theorem testPoints_snd :
    testPoints hG σ ≫ pullback.snd _ _ = nerveMap (PartTest.toOperationTest o σ) ≫ G :=
  pullback.lift_snd _ _ _

/-- The points over the parts of a face. -/
theorem testPoints_restrict (τ : Fin (m + 1) →o Fin (n + 1)) :
    testPoints hG (σ.whiskerLeft τ.monotone.functor) ≫ partPoints.restrict ω σ τ =
      nerveMap (PartTest.restrict o σ τ) ≫ testPoints hG σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · rw [Category.assoc, Category.assoc, testPoints_fst, partPoints.restrict]
    erw [pullback.lift_fst, ← Category.assoc, testPoints_fst]
    rfl
  · rw [Category.assoc, Category.assoc, testPoints_snd, partPoints.restrict]
    erw [pullback.lift_snd, testPoints_snd]
    rfl

end SatakeTheory

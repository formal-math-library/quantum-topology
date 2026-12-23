import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.MainEquivalence.Lines.DegreeDifference

/-!
# Chains whose bundles differ by a given degree

A representation of dimension one gives a line on each bundle. The chains of the action of a colour
whose first bundle has a degree that is larger by a given number than the degree of the last one are
open and closed.

## Main definitions and results

* `MainEquivalence.losesDegree`, `MainEquivalence.losesDegreeι`: these chains.
* `MainEquivalence.cutOut_losesDegree`: they are cut out.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsSpectral SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.ModuleFibre (rootedTuples)

namespace MainEquivalence

section Degrees

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {n s : ℕ} (e : Fin (n + 1) → Fin s)
  (W : FDComod.{u, u} k H) (w : ℤ)

/-- The chains whose first bundle has degree `w` more than the last one, along the line of a
character `W`. -/
def losesDegree : ObjectProperty (labelsActionFibre L e).obj := fun z =>
  ∀ ⦃z'⦄ (_ : z ⟶ z'), IsField ((labelsActionFibre L e).p.obj z') → ∀ d,
    HasFibreDegree (((labelsLast L e).obj z').fst.point.torsor.associatedBundle W) d →
      HasFibreDegree (((labelsFirst L e).obj z').fst.point.torsor.associatedBundle W) (d + w)

/-- Changes of the base keep this property. -/
theorem losesDegree.of_hom {z z' : (labelsActionFibre L e).obj} (f : z ⟶ z')
    (h : losesDegree L e W w z) : losesDegree L e W w z' := fun _ g => h (f ≫ g)

/-- The inclusion of these chains. -/
abbrev losesDegreeι : (restrictPoints (labelsActionFibre L e) (losesDegree L e W w)
    (losesDegree.of_hom L e W w)).toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory :=
  restrictPointsι _ _ _

end Degrees

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {n s : ℕ} (e : Fin (n + 1) → Fin s)
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) (w : ℤ)

include hW

/-- **Chains whose bundles differ by a given degree are cut out.** -/
theorem cutOut_losesDegree : CutOut (labelsActionFibre L e)
    {z | losesDegree L e W w z} (avoiding _ {z | losesDegree L e W w z}) := by
  let p : (rootedTuples L s).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
    (ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal
      (pointsStack X (ULift.{u} (Fin s))).toFinal).comp (squareRootGerbeProj L)
  exact cutOut_degree_eq_add hW ((labelsLast L e).comp p) ((labelsFirst L e).comp p)
    fun _ => Iff.rfl

end MainEquivalence

end

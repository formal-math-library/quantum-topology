import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.QuotientStack
import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.StackificationPoints
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.InvertingLocusStack

/-!
# Quotients by groups over open subsets of the base

For a family `c` of elements of `k` the algebras in which the `c i` generate the unit ideal are
the points of the union of the open subsets `c i ≠ 0` of `Spec k`.  Over a classifying stack
`pt/G` they cut out a derived stack, the quotient by `G` of the corresponding subset of the fibre
at the base point.  For the empty family this quotient is of the empty scheme, on which every
sheaf is ample.  For infinitely many variables the union is not quasi-compact, and no sheaf is
ample on the fibre.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.UnitLocusQuotient

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {ι : Type}

/-- A fibre of a map of prestacks at a point is a prestack. -/
theorem leftFibrations_fibre {Z BG : Prestack k} (f : Z.obj ⟶ BG.obj) (b : BG.obj.left _⦋0⦌) :
    leftFibrations (basePointFibre f b).hom := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  have h : leftHornInclusions.{u + 1}.rlp ((pointFibreProduct f.left b).ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback
      (isPullback_fibreProduct f.left (altSlice.forget (SSet.const b : Δ[0] ⟶ BG.obj.left))).flip
      (altSlice.leftFibrations_forget _)
  change leftHornInclusions.{u + 1}.rlp ((pointFibreProduct f.left b).ι ≫ fst _ _ ≫ Z.obj.hom)
  rw [← Category.assoc]
  exact MorphismProperty.comp_mem _ _ _ h Z.property

open Prestack

end SatakeTheory.RankOne.DerivedGeometry.UnitLocusQuotient

end

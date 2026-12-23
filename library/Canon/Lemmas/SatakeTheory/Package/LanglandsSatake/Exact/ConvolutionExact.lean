import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DegreeZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.TwistedCharts

/-!
# Convolution is exact on the levels it adds

For a Satake module `A` of level `N` in the window `M + N` and a Satake module `B` of level `M`
the convolution `A ⋆ B` is a Satake module of the window `M + N` in degree zero.

## Main results

* `LanglandsSatake.exists_convolution_iso_single_of_vanishesOffLevel`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

open LanglandsStatement (MatrixRealisation)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

include hG in
/-- **Convolution adds levels exactly.** The convolution of a Satake module of level `N` in the
window `M + N` with one of level `M` is a Satake module in degree zero. -/
theorem exists_convolution_iso_single_of_vanishesOffLevel {M N : ℕ}
    (A : ρ.SatakeModule P (M + N)) (B : ρ.SatakeModule P M)
    (hA : VanishesOffLevel ρ P N (M + N) A.obj) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)))
    ∃ C : ρ.SatakeModule P (M + N), Nonempty
      (((convolution ρ M (M + N)).obj A.obj).obj B.obj ≅ (singleFunctor _ 0).obj C.obj) := by
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * M)
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  exact exists_convolution_iso_single hG ρ P (Nat.le_add_right M N) A B
    (hasTwistedCharts_externalProduct ρ hG P I A.property.1 hA.isZeroOn_boundedPoints_compl
      B.property.1 B.property.2.2)

end SatakePackage.LanglandsSatake

end

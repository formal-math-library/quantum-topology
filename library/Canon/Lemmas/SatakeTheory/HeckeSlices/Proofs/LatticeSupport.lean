import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.IntermediateCrystals
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeCrystal

/-!
# The crystals of intersection cohomology on lattices

The crystal of the intersection cohomology of a weight vanishes outside the closure of the orbit of
the weight, and locally on the orbit it is a shifted structure sheaf.

## Main results

* `SatakeTheory.HeckeSlices.isZero_pull_latticeCrystal`
* `SatakeTheory.HeckeSlices.exists_pull_latticeCrystal_iso`
-/

noncomputable section

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsTheory HopfAlgebra SatakeTheory.Transforms
open SatakeTheory.OneLabel (ambientSmooth)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)} (hE : AreComparisons E) {I : DModule (ambientSmooth ρ N).obj}
  (hI : ρ.IsIntersectionCohomology T N l I.obj)

include hE hI

/-- **The crystal of a weight vanishes** outside the closure of the orbit. -/
theorem isZero_pull_latticeCrystal {Y : Over (Spec (CommRingCat.of k))}
    (v : Y ⟶ ρ.latticeAmbient N k) (hv : Disjoint (Set.range v.left) (ρ.schubertVariety T N l)) :
    IsZero ((Crystals.pull (schemeMap v)).obj (latticeCrystal N E I)) :=
  isZero_pull_singleCrystal hE _ hI.2.2.1 v ((Set.subset_compl_iff_disjoint_right.2 hv).trans
    (Set.compl_subset_compl.2 (closure_minimal Set.sdiff_subset isClosed_closure)))

/-- **The crystal of a weight near a point of the orbit** is a shifted structure sheaf there. -/
theorem exists_pull_latticeCrystal_iso {y : (ρ.latticeAmbient N k).left}
    (hy : y ∈ ρ.schubertCell T N l) :
    ∃ (U : (ρ.latticeAmbient N k).left.Opens) (n : ℤ), y ∈ U ∧
      ∀ {Y : Over (Spec (CommRingCat.of k))} [IsReduced Y.left] (v : Y ⟶ ρ.latticeAmbient N k),
        Set.range v.left ⊆ ρ.schubertCell T N l ∩ U →
          Nonempty ((Crystals.pull (schemeMap v)).obj (latticeCrystal N E I) ≅ (𝟙_ _)⟦n⟧) :=
  let ⟨U, n, hyU, h⟩ := exists_pull_singleCrystal_iso hE _ (ρ.isLocallyClosed_schubertCell T l)
    hI.2 hy
  ⟨U, n, hyU, fun v hv => h v hv⟩

end SatakeTheory.HeckeSlices

end

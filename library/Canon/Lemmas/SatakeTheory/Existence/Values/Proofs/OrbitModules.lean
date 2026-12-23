import Canon.Lemmas.LanglandsSatake.Weight.SelfDual
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues

/-!
# Supports of the intersection cohomology modules

The intersection cohomology module of a dominant cocharacter is a simple quasi-coherent D-module on
the lattice ambient of its levels, zero off the Schubert variety and not zero off the boundary of
the orbit.

## Main results

* `SatakeTheory.dModulesOff_iff_isZeroOn`: D-modules without sections over an open part.
* `SatakeTheory.simple_intersectionCohomology`, `SatakeTheory.dModulesOff_intersectionCohomology`,
  `SatakeTheory.not_dModulesOff_boundary`, `SatakeTheory.isIntersectionCohomology_of_iso_duality`.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry Opposite
open DerivedCategory (singleFunctor)
open SatakeTheory.OneLabel (ambientSmooth)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k]

/-- The D-modules without sections over the affine opens in an open part are zero on it. -/
theorem dModulesOff_iff_isZeroOn {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {U : X.obj.left.Opens} {M : DModule X.obj} : dModulesOff X U M ↔ IsZeroOn M.obj U := by
  have := X.property.1
  refine ⟨fun h => isZeroOn_of_subsingleton fun V _ _ hV => ?_, fun h W hW hWU => ?_⟩
  · have h' : Subsingleton ((SmoothCrystals.openSections V.2).obj M) :=
      ModuleCat.subsingleton_of_isZero (h V.1 V.2 hV)
    exact h'
  · have : Subsingleton ((SmoothCrystals.openSections hW).obj M) := h W hWU
    exact ModuleCat.isZero_of_subsingleton _

variable [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) {N : ℕ} {l : Λ →+ ℤ} (hl : P.IsDominant l)
  {M : DModule (ambientSmooth ρ N).obj} (hM : ρ.IsIntersectionCohomology P N l M.obj)

include hG hl hM

/-- The intersection cohomology module is simple. -/
theorem simple_intersectionCohomology : Simple M :=
  (MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hl hM).2

/-- It is zero off the Schubert variety. -/
theorem dModulesOff_intersectionCohomology : dModulesOff (ambientSmooth ρ N)
    ⟨(ρ.schubertVariety P N l)ᶜ, isClosed_closure.isOpen_compl⟩ M :=
  dModulesOff_iff_isZeroOn.2 fun V hV => hM.2.2.1 V (hV.trans fun _ hy h => hy
    ((ρ.closure_schubertCell hG P hl).subset h))

/-- It is not zero off the boundary of the orbit. -/
theorem not_dModulesOff_boundary : ¬ dModulesOff (ambientSmooth ρ N)
    ⟨(closure (ρ.levelPoints N (closure (P.arcOrbit l) \ P.arcOrbit l)))ᶜ,
      isClosed_closure.isOpen_compl⟩ M := fun h => by
  have := ρ.smooth_latticeAmbient N k
  have hirr := ρ.isIrreducible_schubertCell hG P hl hM.1
  obtain ⟨y, hy⟩ := hirr.nonempty
  exact hy.2 (hM.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P l) hirr isClosed_closure
    (dModulesOff_iff_isZeroOn.1 h) hy)

omit hM in
/-- A module dual to the intersection cohomology module is isomorphic to it. -/
theorem isIntersectionCohomology_of_iso_duality
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N l A)
    (e : (duality (ρ.latticeAmbient N k)).obj (op ((singleFunctor _ 0).obj A)) ≅
      (singleFunctor _ 0).obj B) : ρ.IsIntersectionCohomology P N l B := by
  obtain ⟨i⟩ := LanglandsSatake.nonempty_duality_iso_intersectionCohomology hG P ρ hl hA
  exact ⟨hA.1, hA.2.of_iso ((singleFunctor _ 0).preimageIso (i.symm ≪≫ e))⟩

end SatakeTheory

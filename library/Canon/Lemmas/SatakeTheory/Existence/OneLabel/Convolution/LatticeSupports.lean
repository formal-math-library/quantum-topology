import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs

/-!
# The supports of intersection cohomology modules of one level

The Schubert variety of a weight whose loop has level `N` lies in the lattices of loops of this
level, in the windows of all levels.

## Main results

* `SatakeTheory.OneLabel.schubertVariety_subset_latticeLocus`
* `SatakeTheory.OneLabel.isZeroOn_compl_latticeLocus`: the modules vanish off these lattices.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  HopfAlgebra
open ClassicalLanglands (IsZeroOn)

namespace SatakeTheory.OneLabel

attribute [local instance] zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}

include hH

/-- The Schubert variety of a weight of level `N` lies in the lattices of this level. -/
theorem schubertVariety_subset_latticeLocus {N b : ℕ} {l : X →+ ℤ}
    (hl : ρ.IsBounded N (P.loopPoint l)) :
    ρ.schubertVariety P b l ⊆ latticeLocus ρ N b := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨g, ⟨hg, hgl⟩, rfl⟩
  obtain ⟨g₁, hg₁, hg₁e⟩ := ρ.exists_isBounded_of_mem_closure hH P (N := N)
    ⟨_, P.loopPoint l, ⟨hl, 1, by simp⟩, rfl⟩ (subset_closure hgl)
  exact subset_closure ⟨g, ρ.isBounded_of_class_eq hH P hg₁e hg₁, rfl⟩

/-- **Intersection cohomology modules of level `N`** vanish off the lattices of this level. -/
theorem isZeroOn_compl_latticeLocus {N b : ℕ} {l : X →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l))
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : ρ.IsIntersectionCohomology P b l A) : IsZeroOn A (latticeLocus ρ N b).compl := fun V hV =>
  hA.2.2.1 V fun _ hz hcl => hV hz (schubertVariety_subset_latticeLocus hH hl
    (closure_minimal Set.sdiff_subset isClosed_closure hcl))

end SatakeTheory.OneLabel

end

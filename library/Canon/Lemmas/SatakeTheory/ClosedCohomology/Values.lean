import Canon.Lemmas.SatakeTheory.ClosedCohomology.Grassmannian
import Canon.Lemmas.SatakeTheory.GrassmannianBetti.GLTwo
import Canon.Lemmas.SatakeTheory.GrassmannianBetti.RankOne

/-!
# The Betti numbers of the affine Grassmannian and of its parts

The values of the cohomology of the parts of the levels and of the affine Grassmannian, carried over
from the description by functionals.

## Main results

* `SatakeTheory.finrank_closedCohomology_part`: the Betti numbers of the part of a level.
* `SatakeTheory.finrank_grassmannianCohomology_eq`: those of the affine Grassmannian.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {T : Type u} [AddCommGroup T] [Module.Free ℤ T] [Module.Finite ℤ T]
  (P : HopfAlgebra.BorelTorus k H T) {ρ : MatrixRealisation k H} {a : ℕ}

include hG P in
/-- **The Betti numbers of the part of a level.** -/
theorem finrank_closedCohomology_part (n : ℕ) :
    FiniteDimensional k
      (closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) ∧
    Module.finrank k
      (closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) =
      {l : T →+ ℤ | ρ.IsBounded n (P.loopPoint l) ∧ (a : ℤ) = 2 * iwahoriDim P l}.ncard := by
  let e := (exists_equiv_isCupProduct_iff (ρ.latticeAmbient n k)
    (isClosed_grassmannianPart ρ n) a).choose
  obtain ⟨hfin, hrank⟩ := finrank_closedCohomology_grassmannianPart hG P ρ n a
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans hrank⟩

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n))

/-- The comparison of the two descriptions of the cohomology of the affine Grassmannian. -/
def pairedCohomology : grassmannianCohomology ρ γ a ≃ₗ[k] Paired.grassmannianCohomology ρ γ a :=
  (pairedLevels ρ a).ofSubmodules _ _ (Submodule.ext fun x => by
    obtain ⟨y, rfl⟩ := (pairedLevels ρ a).surjective x
    rw [← mem_grassmannianCohomology_iff hG P hγ]
    exact ⟨fun ⟨z, hz, h⟩ => (pairedLevels ρ a).injective h ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩)

include hG P hγ in
/-- **The Betti numbers of the affine Grassmannian.** -/
theorem finrank_grassmannianCohomology_eq :
    Module.finrank k (grassmannianCohomology ρ γ a) =
      {l : T →+ ℤ | (a : ℤ) = 2 * iwahoriDim P l}.ncard :=
  (pairedCohomology hG P hγ).finrank_eq.trans (finrank_grassmannianCohomology hG P hγ)

end SatakeTheory

end

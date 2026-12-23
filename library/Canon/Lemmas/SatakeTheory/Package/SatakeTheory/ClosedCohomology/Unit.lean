import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.ClosedUnit
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Levels

/-!
# The unit of the cohomology of the affine Grassmannian

The identities of the constant sheaves on the levels are a class on the affine Grassmannian, and it
acts as the identity.

## Main definitions

* `SatakeTheory.unitFamily`: the unit of the cohomology of the affine Grassmannian.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation DerivedCategory

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The unit of the cohomology of the affine Grassmannian. -/
def unitFamily : LevelClasses ρ 0 :=
  fun n => closedUnit (isClosed_grassmannianPart ρ n)

variable {ρ} [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- It is a class on the affine Grassmannian. -/
theorem unitFamily_mem : unitFamily ρ ∈ grassmannianCohomology ρ γ 0 :=
  fun _ => isRestriction_closedUnit _ _ _

variable {T : Type u} [AddCommGroup T] [Module.Free ℤ T] [Module.Finite ℤ T]
  (P : HopfAlgebra.BorelTorus k H T)

/-- **The unit acts as the identity.** -/
theorem isActionOf_unitFamily : IsActionOf ρ γ P (unitFamily ρ) (𝟙 _) := fun A n hn hM e h => by
  have hL := livesOnPart_of_isSatakeModule hM
  have key : ∀ (e' : ℤ) (he : e' = e), levelClass ρ γ P A hn e h = levelClass ρ γ P A hn e'
      fun p m => h p ⟨m.1, m.2.trans (congrArg _ he)⟩ := by
    rintro _ rfl
    rfl
  exact ⟨_, isCupProduct_closedUnit _ hL.1 hL.2 h, key _ (add_zero e)⟩

end SatakePackage.SatakeTheory

end

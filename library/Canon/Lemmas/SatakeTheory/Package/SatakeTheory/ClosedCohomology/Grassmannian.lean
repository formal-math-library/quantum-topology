import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.CupProduct
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Levels

/-!
# The cohomology of the affine Grassmannian, in both descriptions

The comparison of the two descriptions of the cohomology of a closed subset, on all levels of the
affine Grassmannian, takes the classes on it to the classes on it and keeps their action on the
cohomology of the Satake category.

## Main results

* `SatakeTheory.pairedLevels`: the comparison.
* `SatakeTheory.mem_grassmannianCohomology_iff`, `SatakeTheory.isActionOf_iff`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a : ℕ)

/-- The comparison of the two descriptions of classes, on all levels. -/
def pairedLevels : LevelClasses ρ a ≃ₗ[k] Paired.LevelClasses ρ a :=
  LinearEquiv.piCongrRight fun n => (exists_equiv_isCupProduct_iff (ρ.latticeAmbient n k)
    (isClosed_grassmannianPart ρ n) a).choose

variable {ρ a}

/-- It keeps cup products on the modules that live on the part of a level. -/
theorem isCupProduct_iff_pairedLevels {n : ℕ}
    (x : closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : LivesOnPart ρ n M) (e : ℤ) (h : (pointPushforward _ e).obj M)
    (h' : (pointPushforward _ (e + a)).obj M) :
    IsCupProduct x h h' ↔ Paired.IsCupProduct ((exists_equiv_isCupProduct_iff
      (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a).choose x) h h' :=
  (exists_equiv_isCupProduct_iff (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n)
    a).choose_spec x M hM.1 hM.2 e h h'

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {T : Type u} [AddCommGroup T] [Module.Free ℤ T] [Module.Finite ℤ T]

/-- **It keeps actions.** -/
theorem isActionOf_iff (P : HopfAlgebra.BorelTorus k H T) {x : LevelClasses ρ a}
    {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} :
    IsActionOf ρ γ P x η ↔ Paired.IsActionOf ρ γ P (pairedLevels ρ a x) η :=
  forall₄_congr fun _ n _ hM => forall₂_congr fun e h => exists_congr fun h' =>
    and_congr_left' (isCupProduct_iff_pairedLevels (x n) (livesOnPart_of_isSatakeModule hM) e h h')

/-- **It keeps the classes on the affine Grassmannian** of a connected reductive group. -/
theorem mem_grassmannianCohomology_iff [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H T)
    (hγ : ∀ n, IsFundamentalClass (γ n)) {x : LevelClasses ρ a} :
    x ∈ grassmannianCohomology ρ γ a ↔
      pairedLevels ρ a x ∈ Paired.grassmannianCohomology ρ γ a := by
  refine Iff.trans (forall_congr' fun n => ?_) (forall_isRestriction_iff
    (fun n x M hM e h h' => isCupProduct_iff_pairedLevels x hM e h h') hG P hγ x)
  have key : inclusionClass ρ γ n = ⟨d n, γ n⟩ := if_pos (hγ n)
  rw [key]

end SatakePackage.SatakeTheory

end

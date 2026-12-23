import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.InvariantClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.UnitClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.WindowProducts

/-!
# The second object of a pair at its level

At a level from which an object of the Satake category is given by a Satake module, its classes are
invariant under the jets, and its bottom classes out of the point of the system of smooth spaces are
inverse images of the classes of the level.  Readings of pairs take both from their second object.

## Main results

* `SatakeTheory.hasInvariantClasses_obj`
* `SatakeTheory.exists_bottomClasses_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

open ClassicalLanglands hiding gradedMap

namespace SatakePackage.SatakeTheory

attribute [local instance] hasModuleExt smooth_latticeAmbient smooth_graphAmbient
  zariskiTopologyPoints isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H) {a : ℕ} {B : ρ.SatakeCategory P}

/-- An object of the Satake category of a connected reductive group has invariant classes at its
level. -/
theorem hasInvariantClasses_obj [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H]
    (hG : IsReductive k H) (hB : HasSatakeLevel ρ P B a) :
    HasInvariantClasses ρ a (StableSystem.obj B.obj a) :=
  exists_invariance_classes ρ hG P (hB.2 a le_rfl).1

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 a))]
  [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 a))]

/-- The bottom classes out of the point of the system are inverse images of the classes of the
level. -/
theorem exists_bottomClasses_eq (hB : HasSatakeLevel ρ P B a) :
    ∃ (θ : Iso (C := SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a)))
        ((modulePullback (graphLattice ρ 0 a)).obj (StableSystem.obj B.obj a))
        (windowObj ρ P B 0 a))
      (z₀ : Iso (C := SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a)))
        (((smoothPullbackSystem k).pull
          ((systemPoints k).terminal.from (windowSpace ρ 0 a))).obj (systemPoints k).O)
        (structureModule (graphAmbient ρ 0 a))),
      ∀ y, bottomClasses ρ (bottomTheta ρ)
          (windowKappa ρ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) a).hom γ hγ B y =
        gradedPre z₀.hom (gradedPre (transferPullbackEvalIso (graphLattice ρ 0 a)).inv
          (gradedPost (gradedMap (modulePullback (graphLattice ρ 0 a))
            (cohomologyClasses ρ γ hγ B a y)) θ.hom)) :=
  have h := supportedModules_of_isSatakeModule ρ (hB.2 a le_rfl).1
  ⟨(bottomTheta ρ a).app ⟨_, h⟩, (bottomUnitIso ρ a).symm,
    fun y => bottomClasses_eq_gradedPre ρ γ hγ _ hB.1 h y⟩

end SatakePackage.SatakeTheory

end

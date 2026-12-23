import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.CohomologyExact

/-!
# Cohomology gives all classes on the bottom windows

From some level on every class of a member of an object on the bottom window comes from exactly one
element of the cohomology of the object.

## Main results

* `LanglandsSatake.exists_bijective_windowBottom`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {T : SmoothSpace k}
  (t : ∀ b, windowSpace ρ 0 b ⟶ T)
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- **The bottom classes are bijective** from some level on. -/
theorem exists_bijective_windowBottom (A : ρ.SatakeCategory P) :
    ∃ n, ∀ b, n ≤ b → Function.Bijective (windowBottom ρ γ hγ t A b) := by
  obtain ⟨a, ha⟩ := A.property
  have := finite_cohomology hG P ρ γ hγ A
  exact ⟨a + StableSystem.start A.obj, fun b hb => bijective_bottomClassesOn ρ γ hγ (A := A)
    (Y := (windowSpace ρ 0 b).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (M := windowObj ρ P A 0 b) HEq.rfl HEq.rfl (windowKappa ρ t b).hom
    (bijective_bottomClasses ρ (bottomTheta ρ) (windowKappa ρ t b).hom γ hγ A (by omega)
      (supportedModules_of_isSatakeModule ρ (ha b (by omega))))⟩

end SatakePackage.LanglandsSatake

end

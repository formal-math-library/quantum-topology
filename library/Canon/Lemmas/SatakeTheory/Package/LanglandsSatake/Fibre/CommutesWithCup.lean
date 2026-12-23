import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DeterminantGysin

/-!
# The determinant classes commute with the Gysin maps

## Main results

* `LanglandsStatement.MatrixRealisation.commutesWithCup_determinantClass`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Abelian DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

set_option synthInstance.maxHeartbeats 400000

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (j : Fin ρ.count)

variable {d : ℕ → ℕ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]

/-- **The determinant classes commute with every family of Gysin maps.** -/
theorem commutesWithCup_determinantClass
    (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)) :
    ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n) := fun n => by
  obtain ⟨c, δ, -, hδ⟩ := ρ.exists_levelTransition_eq γ n
  rw [hδ]
  exact LanglandsSatake.pointPushforwardCup_comp_totalGysinMap (ρ.ambientInclusion n k) δ _ _
    (ρ.classOfDim_determinantClass_comp j n δ)

end SatakePackage.LanglandsStatement.MatrixRealisation

end

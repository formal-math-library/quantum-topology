import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.SatakeTheory.SatakeObjects.DiscAction
import Canon.Lemmas.SatakeTheory.SatakeObjects.EventualMembers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Automorphisms of the disc on the objects of the Satake category

The intersection cohomology modules are equivariant for the automorphisms of the disc. Once the
Satake category is semisimple all its objects are, being sums of them.

## Main results

* `SatakeTheory.AutDisc.isInvariantAlong_discAction`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open scoped ZeroObject

namespace SatakeTheory.AutDisc

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- **The objects of the Satake category are equivariant for the automorphisms of the disc** when
the category is semisimple. -/
theorem isInvariantAlong_discAction [IsSemisimpleCategory (ρ.SatakeCategory P)]
    (A : ρ.SatakeCategory P) : ∃ N₀, ∀ N, N₀ ≤ N →
      IsInvariantAlong (discAction ρ N) (ρ.ambientProjection N (DiscJets k (2 * N)))
        (StableSystem.obj A.obj N) := by
  let Q (N : ℕ) : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient N k))) :=
    IsInvariantAlong (discAction ρ N) (ρ.ambientProjection N (DiscJets k (2 * N)))
  have (N : ℕ) : (Q N).IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e⟩
  have := isClosedUnderFiniteProducts_holdsEventually k
    (fun n => pushforwardDModule (ρ.ambientInclusion n k)) Q
    (fun N => isInvariantAlong_of_zero _ _ (isZero_zero _)) fun N M M' h h' => h.biprod h'
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := IsPresemisimple.isSemisimpleObject A
  have h : holdsEventually k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) Q b.pt.obj :=
    ObjectProperty.prop_of_isLimit_fan _ (isBilimitOfPreserves (ρ.IsSatakeSystem P).ι hb).isLimit
      fun j => by
        have := hS j
        obtain ⟨m, hm, N, hN⟩ :=
          MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P ρ (S j)
        exact ⟨N, fun n hn => isInvariantAlong_discAction_of_isIntersectionCohomology hG P ρ hm
          (hN n hn)⟩
  exact (holdsEventually k _ Q).prop_of_iso ((ρ.IsSatakeSystem P).ι.mapIso φ) h

end SatakeTheory.AutDisc

end

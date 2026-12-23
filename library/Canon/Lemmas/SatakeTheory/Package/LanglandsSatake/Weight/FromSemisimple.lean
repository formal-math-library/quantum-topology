import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundaryExtensionDual
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundaryVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.FromBoundary
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.SystemExtension

/-!
# Weight functors in a semisimple Satake category

In a semisimple Satake category `IC_m` extends from the complement of the boundary of its cell, so
it has no extensions by modules on the boundary; hence on the smaller cells the extensions by `O`
with supports vanish one degree beyond the strict bound, and the weight functors count components.

## Main results

* `LanglandsSatake.weightFunctors_of_isSemisimpleCategory`: the dimension of `F_l(IC_m)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DirectSum ClassicalLanglands
  LanglandsStatement Semipurity

namespace SatakePackage.LanglandsSatake

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (N : ℕ)

include hG in
/-- **Weight functors of `IC_m` count components**, when the Satake category is semisimple. -/
theorem weightFunctors_of_isSemisimpleCategory
    (hss : IsSemisimpleCategory (ρ.SatakeCategory P)) :
    ∀ m : X →+ ℤ, P.IsDominant m → (ρ.schubertPoints P N m).Nonempty →
      (∃ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A) ∧
      ∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A → ∀ l : X →+ ℤ,
          Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
          Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
          Module.finrank k ((ρ.weightFunctor P N l).obj A) =
            Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  weightFunctors_of_boundary hG P ρ N fun _ _ hm hA l _ =>
    vanishBelow_boundary_stratum_of_subsingleton_ext hG P ρ hm hA (l := l) fun _ hQ hQW =>
      subsingleton_ext_one_intersectionCohomology hG P ρ hm hA
        (bijective_restriction_of_isSemisimpleCategory hG P ρ hss hm hA) hQ hQW

end SatakePackage.LanglandsSatake

end

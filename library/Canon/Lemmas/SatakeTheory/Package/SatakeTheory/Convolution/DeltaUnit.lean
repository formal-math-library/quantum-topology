import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DeltaMoveUniversal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPentagonSystem

/-!
# A right unit of convolution on the windows

The delta object at the base point has level zero, and multiplying by it leaves the modules of the
windows as they are. The pentagon for exterior products, on which the products of the windows rest,
is stated here too.

## Main results

* `SatakeTheory.isPentagon_smoothAssociatorSystem`
* `SatakeTheory.exists_delta_unit`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

/-- The associativity of external products of D-modules satisfies the pentagon on graded
classes. -/
theorem isPentagon_smoothAssociatorSystem {k : Type u} [Field k] [CharZero k] :
    (smoothAssociatorSystem k).IsPentagon :=
  fun X Y Z T => pentagon_smoothAssociatorSystem X Y Z T

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  {hpent : (smoothAssociatorSystem k).IsPentagon}
  (U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal)

include hG in
/-- **The delta object is a right unit of the products of the windows**: it has level `0`, and the
product with its member at the windows `(0, a)` is the inclusion of the windows `(a, b)`. -/
theorem exists_delta_unit :
    ∃ (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0),
      IsDeltaAtBasePoint ρ P one ∧
        Nonempty (∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
          (U.product.tensor 0 a b).flip.obj
              ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
            windowModulesInclusion ρ P a b) := by
  obtain ⟨one, hone, -, hdelta⟩ := exists_delta_satakeLevel_zero ρ P hG
  exact ⟨one, hone, hdelta, ⟨fun {a b} _ hab => (nonempty_product_delta_iso hG ρ P
    (smoothAssociatorSystem k) hpent U hab.le hone hdelta).some⟩⟩

end SatakePackage.SatakeTheory

end

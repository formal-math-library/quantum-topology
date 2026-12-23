import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FlagOpen

/-!
# Weights along a family of direct sums

Off the central fibre a family on the lattices of level `b` is the image by the sum of the
products of the levels `a` and `c` with the parameters. Products of classes of weights `l` and `m`
vanish off the products of their flag closures, which the sum carries into that of `l + m`; so a
class of the family that is there the image of such a product restricts to each fibre whose class
factors through a module determined there, as the central fibre and the fibres in that part do, as
a class of weight `l + m`.

## Main results
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement

namespace SatakePackage.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {P : BorelTorus k H X} (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}
  [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]

/-- The open of the pairs where a coordinate avoids its flag closure. -/
def pairFlagOpen (l m : X →+ ℤ) : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left.Opens :=
  (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹ᵁ flagOpen hG F a l ⊔
    (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹ᵁ flagOpen hG F c m

end SatakePackage.LanglandsSatake

end

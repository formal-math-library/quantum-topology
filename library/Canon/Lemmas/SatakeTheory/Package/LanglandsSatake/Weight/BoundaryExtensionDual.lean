import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundarySplitting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.SelfDual

/-!
# Extensions of `IC_m` by holonomic modules on the boundary

When the sections of `IC_m` are determined on an open `W`, such as the complement of the boundary
of its cell, self-duality turns the vanishing of the extensions by `IC_m` of the modules zero on
`W` into that of the extensions of `IC_m` by the holonomic ones.

## Main results

* `LanglandsSatake.subsingleton_ext_one_intersectionCohomology`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  SatakePackage.LanglandsStatement Opposite TopologicalSpace Abelian

namespace SatakePackage.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient zariskiTopologyPoints
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG in
/-- **No extensions of `IC_m` by holonomic modules zero where it is determined.** -/
theorem subsingleton_ext_one_intersectionCohomology {m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) {W : (ρ.latticeAmbient N k).left.Opens}
    (hAW : ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Function.Bijective (A.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    {Q : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hQ : IsHolonomicDModule Q) (hQW : IsZeroOn Q W) : Subsingleton (Ext.{u} A Q 1) := by
  have : Algebra.Smooth k H := hG.1
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
  obtain ⟨e⟩ := nonempty_duality_iso_intersectionCohomology hG P ρ hm hA
  exact subsingleton_ext_one_of_selfDual
    (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hm hA).1 e hAW hQ hQW

end SatakePackage.LanglandsSatake

end

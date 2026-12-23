import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.LanglandsSatake.Exact.RelativeDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.DualityInvariance

/-!
# The dual of an object of the Satake category

At a level the dual of an object of the Satake category is an object of the Satake category in
degree zero.

## Main results

* `LanglandsSatake.exists_isSatakeModule_iso_duality`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement Opposite

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))]

/-- **The dual of an object of the Satake category at a level is one, in degree zero.** -/
theorem exists_isSatakeModule_iso_duality
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule P N M) :
    ∃ M', ρ.IsSatakeModule P N M' ∧ Nonempty ((duality (ρ.latticeAmbient N k)).obj
        (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M') := by
  obtain ⟨hhol, ⟨S, hS⟩, hinv⟩ := hM
  obtain ⟨M', hM', ⟨e⟩⟩ := exists_isHolonomicDModule_iso_duality hhol
  have : Algebra.FiniteType k H := inferInstance
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨d, ha, hp⟩ := exists_smoothOfRelativeDimension_ambientAction ρ N
  have := ρ.smooth_latticeAmbient_jets (k := k) N
  let _ : HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))).obj
        (ρ.latticeAmbient N (JetAlgebra k H (2 * N)))))) := HasDerivedCategory.standard _
  exact ⟨M', ⟨hM', ⟨S, fun V hV => isZeroOn_of_iso_duality hhol e (hS V hV)⟩,
    isInvariantAlong_of_iso_duality (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) d d hhol hM'.1.1 hinv e⟩, ⟨e⟩⟩

end SatakePackage.LanglandsSatake

end

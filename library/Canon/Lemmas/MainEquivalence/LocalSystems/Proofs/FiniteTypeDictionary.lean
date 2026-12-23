import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.MainEquivalence.LocalSystems.Proofs.Dictionary

/-!
# Local systems of affine groups of finite type

The bundles with connection for an affine group of finite type over a field of characteristic zero,
connected or not, are the points of its stack of local systems.

## Main result

* `LanglandsStatement.exists_isLocalSystemDictionary_of_finiteType`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat.mappingFibration

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}

/-- **Dictionaries exist** for each affine group of finite type. -/
theorem exists_isLocalSystemDictionary_of_finiteType {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ∃ f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj, IsLocalSystemDictionary η f := by
  obtain ⟨ψ, h, hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (schemeDeRham X).property
  obtain ⟨f, hf, hfR⟩ :=
    exists_classifyingFamily_connectionTorsors (H := H) (X := X) ⊤ ψ hψ ρ hρ hρc
  exact ⟨f, ⟨ψ, ρ, hρ, h, hρc, hf⟩, fun R => hfR R fun _ _ => trivial⟩

end LanglandsStatement

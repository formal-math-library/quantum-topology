/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Satake.Abelian
import Canon.Lemmas.SatakeTheory.Unique.BigModules.CoherentSubmodules

/-!
# Equivariant D-modules of any size on the affine Grassmannian at a level

The objects of the Satake category at a level without the condition of finiteness: quasi-coherent
D-modules that vanish off finitely many Schubert varieties and are equivariant for the jets. They
are closed under submodules, quotients and direct sums.

## Main definitions and results

* `SatakeTheory.IsBigSatakeModule`
* `SatakeTheory.IsBigSatakeModule.of_mono`, `SatakeTheory.IsBigSatakeModule.of_epi`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  Opposite

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

/-- A D-module on the ambient variety of level `N` is a big Satake module if it is quasi-coherent,
vanishes off finitely many Schubert varieties and is equivariant for the jets. -/
def IsBigSatakeModule [CharZero k] :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :=
  fun M => isQuasicoherentDModule (ρ.latticeAmbient N k) M ∧
    (∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
        IsZeroOn M V) ∧
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M

variable {ρ P N} [CharZero k] [IsDomain H] [Algebra.Smooth k H]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- A quasi-coherent submodule of a big Satake module is one. -/
theorem IsBigSatakeModule.of_mono (h : IsBigSatakeModule ρ P N M) (f : M' ⟶ M) [Mono f]
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') : IsBigSatakeModule ρ P N M' :=
  ⟨hM', h.2.1.imp fun _ hS V hV => (hS V hV).of_mono f,
    ρ.isInvariantAlong_of_mono N h.1 hM' f h.2.2⟩

/-- A quasi-coherent quotient of a big Satake module is one. -/
theorem IsBigSatakeModule.of_epi (h : IsBigSatakeModule ρ P N M) (f : M ⟶ M') [Epi f]
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') : IsBigSatakeModule ρ P N M' :=
  ⟨hM', h.2.1.imp fun _ hS V hV => (hS V hV).of_epi f h.1 hM',
    ρ.isInvariantAlong_of_epi N h.1 hM' f h.2.2⟩

omit [IsDomain H] [Algebra.Smooth k H] in
/-- The objects of the Satake category at a level are the holonomic big Satake modules. -/
theorem isSatakeModule_iff :
    ρ.IsSatakeModule P N M ↔ IsHolonomicDModule M ∧ IsBigSatakeModule ρ P N M :=
  ⟨fun h => ⟨h.1, h.1.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end SatakeTheory

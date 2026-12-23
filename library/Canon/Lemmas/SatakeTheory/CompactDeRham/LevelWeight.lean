import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.SatakeTheory.CompactDeRham.LevelPoints
import Canon.Lemmas.SatakeTheory.CompactDeRham.LevelPushforward

/-!
# The weight functors do not depend on the level

The weight functor of level `N + 1` takes the same value on the direct image of a module as that
of level `N` on the module, naturally and compatibly with the maps to the cohomology of the closure
of the semi-infinite orbit and with the restriction of de Rham cohomology to it.

## Main results

* `SatakeTheory.LevelTransfer.exists_weightFunctorIso`
* `SatakeTheory.LevelTransfer.nonempty_weightFunctorIso`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation HopfAlgebra

namespace SatakeTheory.LevelTransfer

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)
  (ρ : MatrixRealisation k H) (N : ℕ)

include hG in
/-- **The weight functors of a level and of the next** agree on direct images, compatibly with the
maps to the cohomology of the closure and, through the Gysin map, with restriction to it. -/
theorem exists_weightFunctorIso
    [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion N k))]
    [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion N k))] {d : ℕ}
    (hd : ∀ n, dimensionLocus (ρ.latticeAmbient N k) n ≤
      (ρ.ambientInclusion N k).left ⁻¹ᵁ dimensionLocus (ρ.latticeAmbient (N + 1) k) (n + d))
    {γ : Ext (structureModule (ρ.latticeAmbient (N + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj (structureModule (ρ.latticeAmbient N k)))
      d} (hγ : IsFundamentalClass γ) (l : X →+ ℤ) :
    ∃ (Ψ : pushforwardDModule (ρ.ambientInclusion N k) ⋙ ρ.weightFunctor P (N + 1) l ≅
        ρ.weightFunctor P N l)
      (Ψ' : pushforwardDModule (ρ.ambientInclusion N k) ⋙
          compactDeRham (ρ.latticeAmbient (N + 1) k)
            (ρ.isClosed_semiInfiniteClosure P (N + 1) l).isLocallyClosed (l P.twoRho) ≅
        compactDeRham (ρ.latticeAmbient N k)
          (ρ.isClosed_semiInfiniteClosure P N l).isLocallyClosed (l P.twoRho)),
      (pushforwardDModule (ρ.ambientInclusion N k)).whiskerLeft
          (ρ.weightFunctorToClosure P (N + 1) l) ≫ Ψ'.hom =
        Ψ.hom ≫ ρ.weightFunctorToClosure P N l ∧
      gysinMap γ (l P.twoRho) ≫ (pushforwardDModule (ρ.ambientInclusion N k)).whiskerLeft
          (deRhamRestriction (ρ.latticeAmbient (N + 1) k)
            (ρ.isClosed_semiInfiniteClosure P (N + 1) l) (l P.twoRho)) ≫ Ψ'.hom =
        deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
          (l P.twoRho) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  exact exists_compactDeRhamIso (ρ.ambientInclusion N k) hd hγ
    (ρ.isLocallyClosed_semiInfiniteCell P N l) (ρ.isLocallyClosed_semiInfiniteCell P (N + 1) l)
    (ρ.isClosed_semiInfiniteClosure P N l) (ρ.isClosed_semiInfiniteClosure P (N + 1) l)
    (ρ.isClosed_semiInfiniteClosure_diff_cell P N l)
    (ρ.isClosed_semiInfiniteClosure_diff_cell P (N + 1) l) Set.sdiff_subset
    (fun _ => mem_semiInfiniteCell_iff ρ hG P) (fun _ => mem_semiInfiniteClosure_iff ρ hG P) _

include hG in
/-- **The weight functor does not depend on the level.** -/
theorem nonempty_weightFunctorIso (l : X →+ ℤ) :
    Nonempty (pushforwardDModule (ρ.ambientInclusion N k) ⋙ ρ.weightFunctor P (N + 1) l ≅
      ρ.weightFunctor P N l) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (ρ.ambientInclusion N k)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (ρ.ambientInclusion N k)
  obtain ⟨γ, hγ⟩ := LanglandsSatake.exists_isFundamentalClass (ρ.ambientInclusion N k)
    (ρ.dimensionLocus_le_preimage_ambientInclusion N)
  obtain ⟨Ψ, -⟩ := exists_weightFunctorIso hG P ρ N
    (ρ.dimensionLocus_le_preimage_ambientInclusion N) hγ l
  exact ⟨Ψ⟩

end SatakeTheory.LevelTransfer

end

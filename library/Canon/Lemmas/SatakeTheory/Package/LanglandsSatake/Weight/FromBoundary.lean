import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.Rank

/-!
# Weight functors from the vanishing on the smaller cells

If on each cell below `m` the extensions of `IC_m` by `O` with supports vanish one degree beyond
the strict bound, `F_l(IC_m)` counts the components of `S_l ∩ Gr^{≤m}`.

## Main results

* `LanglandsSatake.weightFunctors_of_boundary`: the dimension of `F_l(IC_m)` from that vanishing.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DirectSum ClassicalLanglands
  LanglandsStatement Semipurity

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (N : ℕ)

include hG in
/-- **Weight functors of `IC_m` count components**, from the vanishing on the smaller cells. -/
theorem weightFunctors_of_boundary
    (hν : ∀ (m : X →+ ℤ)
      (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      P.IsDominant m → ρ.IsIntersectionCohomology P N m A → ∀ (l : X →+ ℤ),
      ∀ ν, P.IsDominant ν → P.DominanceLE ν m → ν ≠ m → ∀ n q : ℕ,
        (q : ℤ) = n - l P.twoRho → ∀ Y : Set (ρ.latticeAmbient N k).left, IsLocallyClosed Y →
          Y ⊆ (dimensionLocus (ρ.latticeAmbient N k) n : Set (ρ.latticeAmbient N k).left) ∩
            (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N ν) →
          VanishBelow.{u} A (structureModule (ρ.latticeAmbient N k)) (q + 2) Y) :
    ∀ m : X →+ ℤ, P.IsDominant m → (ρ.schubertPoints P N m).Nonempty →
      (∃ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A) ∧
      ∀ A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)),
        ρ.IsIntersectionCohomology P N m A → ∀ l : X →+ ℤ,
          Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
          Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
          Module.finrank k ((ρ.weightFunctor P N l).obj A) =
            Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  fun _ hm hne =>
    ⟨ρ.exists_isIntersectionCohomology_isSatakeModule hG P hm
      ((ρ.schubertPoints_nonempty_iff P).1 hne),
    fun A hA l => finite_and_finrank_weightFunctor_eq_card hG P ρ hm hA l (hν _ A hm hA l)⟩

end SatakePackage.LanglandsSatake

end

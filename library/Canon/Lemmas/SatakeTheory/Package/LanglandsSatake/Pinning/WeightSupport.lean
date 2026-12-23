import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SystemWeights

/-!
# The weights of the intersection cohomology objects

If at every level the weight functors of `IC_μ` count the components of `S_χ ∩ Gr^{≤μ}`, then the
weights of the cohomology of the object `IC_μ` of the Satake category are the `χ` with `t^χ` in the
closure of `Gr^μ`, as this intersection is non-empty exactly then and the transition maps carry
weights onto weights.

## Main results

* `LanglandsSatake.closureWeightsTotal_ne_bot_iff`: the weights at a level.
* `LanglandsSatake.closureWeightPart_ne_bot_iff`: the weights of `IC_μ`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

open LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- When the weight functor of a Satake module at level `N` counts the components of
`S_l ∩ Gr^{≤m}`, its part of weight `l` is not zero exactly when `t^l` lies in `Gr^{≤m}`. -/
theorem closureWeightsTotal_ne_bot_iff {N : ℕ} {l m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A)
    (hcount : Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
      Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
      Module.finrank k ((ρ.weightFunctor P N l).obj A) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)))) :
    ρ.closureWeightsTotal P N l A ≠ ⊥ ↔ P.grassmannianPoint l ∈ closure (P.arcOrbit m) := by
  obtain ⟨_, _, hcard⟩ := hcount
  obtain ⟨hmap, hres⟩ := weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l
  have hpos : 0 < Nat.card
      (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ↔
        P.grassmannianPoint l ∈ closure (P.arcOrbit m) := by
    rw [← (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).1, Nat.card_pos_iff,
      and_iff_left (inferInstance : Finite _), nonempty_subtype]
    refine ⟨fun ⟨C, hC⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
    · obtain ⟨x, -⟩ := hC.1.nonempty
      exact ⟨x.1, x.2⟩
    · exact ⟨_, irreducibleComponent_mem_irreducibleComponents (⟨x, hx⟩ : ↥(_ : Set _))⟩
  rw [← hpos, ← hcard, Module.finrank_pos_iff, closureWeightsTotal, Submodule.ne_bot_iff]
  refine ⟨?_, fun _ => ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hx0⟩
    obtain ⟨y, hy⟩ := hmap.2 (((deRhamRestriction (ρ.latticeAmbient N k)
      (ρ.isClosed_semiInfiniteClosure P N l) (l P.twoRho)).app A).hom x)
    refine nontrivial_of_ne y 0 fun h0 => hx0 ?_
    exact (congrArg _ (hres.injOn hx (Submodule.zero_mem _)
      (by rw [← hy, h0, map_zero, map_zero]))).trans (map_zero _)
  · obtain ⟨y, hy⟩ := exists_ne (0 : (ρ.weightFunctor P N l).obj A)
    obtain ⟨x, hx, hxy⟩ := hres.surjOn (Set.mem_univ
      (((ρ.weightFunctorToClosure P N l).app A).hom y))
    refine ⟨_, Submodule.mem_map_of_mem hx, fun h0 => hy (hmap.1 ?_)⟩
    rw [← hxy, DirectSum.of_injective _ (h0.trans (map_zero _).symm), map_zero, map_zero]

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

/-- **The weights of `IC_μ`** are the `χ` with `t^χ` in the closure of `Gr^μ`, given the count of
components at the levels. -/
theorem closureWeightPart_ne_bot_iff (hγ : ∀ n, IsFundamentalClass (γ n)) {μ : X →+ ℤ}
    (hμ : P.IsDominant μ) {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P μ A) (χ : X →+ ℤ)
    (hcount : ∀ (n : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      ρ.IsIntersectionCohomology P n μ M →
        Finite (irreducibleComponents ↥(P.semiInfiniteOrbit χ ∩ closure (P.arcOrbit μ))) ∧
        Module.Finite k ((ρ.weightFunctor P n χ).obj M) ∧
        Module.finrank k ((ρ.weightFunctor P n χ).obj M) =
          Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit χ ∩ closure (P.arcOrbit μ)))) :
    ρ.closureWeightPart P γ A χ ≠ ⊥ ↔ P.grassmannianPoint χ ∈ closure (P.arcOrbit μ) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := A.property
  let m := max (max a b) (StableSystem.start A.obj)
  have hbm : b ≤ m := (le_max_right a b).trans (le_max_left _ _)
  rw [← map_closureWeightsTotal_cohomologyLevel hG P ρ γ hγ A (N := m) (le_max_right _ _)
    (fun n hn => hb n (hbm.trans hn)) χ]
  exact ((Submodule.map_injective_of_injective
    (bijective_cohomologyLevel P ρ γ hγ A (n := m) (le_max_right _ _)).1).ne_iff'
      (Submodule.map_bot _)).trans
      (closureWeightsTotal_ne_bot_iff hG P ρ hμ (hb m hbm)
        (hcount m _ (ha m ((le_max_left a b).trans (le_max_left _ _)))))

end SatakePackage.LanglandsSatake

end

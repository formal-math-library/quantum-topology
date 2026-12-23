import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SystemWeights

/-!
# Cup product at one level

For fundamental classes a class of weight `l` at one level that cup product does not kill gives
one of weight `l` in the cohomology on the Satake category that cup product does not kill.

## Main results

* `LanglandsSatake.exists_mem_closureWeightPart_cup_ne_zero`: from a level to the category.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ}
  {c : ∀ n, Ext (structureModule (ρ.latticeAmbient n k)) (structureModule (ρ.latticeAmbient n k)) a}

include hG hγ in
/-- **A class of weight `l` at a level that cup product does not kill gives one in the cohomology
on the Satake category.** -/
theorem exists_mem_closureWeightPart_cup_ne_zero (hc : ρ.CommutesWithCup γ c)
    (A : ρ.SatakeCategory P) (l : X →+ ℤ) {N : ℕ} (hN : StableSystem.start A.obj ≤ N)
    (hsat : ∀ n, N ≤ n → ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    {v : (totalPointPushforward (ρ.latticeAmbient N k)).obj (StableSystem.obj A.obj N)}
    (hv : v ∈ ρ.closureWeightsTotal P N l (StableSystem.obj A.obj N))
    (hcv : ((pointPushforwardCup (ρ.latticeAmbient N k) (c N)).app _).hom v ≠ 0) :
    ∃ x ∈ ρ.closureWeightPart P γ A l, ((ρ.classCupMap P hc).app A).hom x ≠ 0 :=
  ⟨cohomologyLevel γ A hN v, map_closureWeightsTotal_cohomologyLevel hG P ρ γ hγ A hN hsat l ▸
    Submodule.mem_map_of_mem hv, fun h0 => hcv ((bijective_cohomologyLevel P ρ γ hγ A hN).1
      ((classCupMap_cohomologyLevel γ hc A hN v).symm.trans (h0.trans (map_zero _).symm)))⟩

end SatakePackage.LanglandsSatake

end

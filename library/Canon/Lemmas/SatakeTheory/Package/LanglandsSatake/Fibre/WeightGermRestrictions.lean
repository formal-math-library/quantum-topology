import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SystemWeights

/-!
# The restrictions of a class of weight `l` at the late levels

For fundamental classes the transition maps carry the weight subspaces of the members onto one
another, so a class of cohomology of weight `l` comes at every late level from the weight subspace
of `l`: there it restricts to zero on the closures of the semi-infinite orbits of the other
cocharacters of its degree.

## Main results

* `LanglandsSatake.exists_mem_closureWeightsTotal_of_isSatakeModule`
* `LanglandsSatake.exists_mem_closureWeightsTotal_of_mem_closureWeightPart`
* `LanglandsSatake.exists_deRhamRestriction_eq_zero_of_mem_closureWeightPart`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.StableSystemCat AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ in
/-- **A class of weight `l` comes from the weight subspace of `l` at every level from which on the
members are Satake modules.** -/
theorem exists_mem_closureWeightsTotal_of_isSatakeModule (A : ρ.SatakeCategory P) {N : ℕ}
    (hN : StableSystem.start A.obj ≤ N)
    (hsat : ∀ n, N ≤ n → ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    {l : X →+ ℤ} {x : (ρ.cohomology P γ).obj A} (hx : x ∈ ρ.closureWeightPart P γ A l) :
    ∃ y ∈ ρ.closureWeightsTotal P N l (StableSystem.obj A.obj N), cohomologyLevel γ A hN y = x :=
  (map_closureWeightsTotal_cohomologyLevel hG P ρ γ hγ A hN hsat l).ge hx

include hG hγ in
/-- **A class of weight `l` comes at all late levels from the weight subspace of `l`.** -/
theorem exists_mem_closureWeightsTotal_of_mem_closureWeightPart (A : ρ.SatakeCategory P)
    {l : X →+ ℤ} {x : (ρ.cohomology P γ).obj A} (hx : x ∈ ρ.closureWeightPart P γ A l) :
    ∃ n₀, ∀ N, n₀ ≤ N → ∀ hN : StableSystem.start A.obj ≤ N,
      ∃ y ∈ ρ.closureWeightsTotal P N l (StableSystem.obj A.obj N),
        cohomologyLevel γ A hN y = x := by
  obtain ⟨a, ha⟩ := A.property
  exact ⟨a, fun N hN₀ hN => exists_mem_closureWeightsTotal_of_isSatakeModule hG P ρ γ hγ A hN
    (fun n hn => ha n (hN₀.trans hn)) hx⟩

include hG hγ in
/-- **A class of weight `l` restricts to zero at all late levels on the closures of the
semi-infinite orbits of the other cocharacters of its degree.** -/
theorem exists_deRhamRestriction_eq_zero_of_mem_closureWeightPart (A : ρ.SatakeCategory P)
    {l : X →+ ℤ} {w : (ρ.cohomology P γ).obj A} (hw : w ∈ ρ.closureWeightPart P γ A l) :
    ∃ n₀, ∀ N, n₀ ≤ N →
      ∀ (hN : StableSystem.start A.obj ≤ N)
        (v : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj
          (StableSystem.obj A.obj N)),
        cohomologyLevel γ A hN (DirectSum.lof k ℤ (fun e =>
          ((pointPushforward (ρ.latticeAmbient N k) e).obj
            (StableSystem.obj A.obj N) : Type u)) (l P.twoRho) v) = w →
        ∀ m : X →+ ℤ, m ≠ l → m P.twoRho = l P.twoRho →
          ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N m)
            (l P.twoRho)).app (StableSystem.obj A.obj N)).hom v = 0 := by
  obtain ⟨a, ha⟩ :=
    exists_mem_closureWeightsTotal_of_mem_closureWeightPart hG P ρ γ hγ A hw
  refine ⟨a, fun N hN₀ hN v hv m hm hd => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := ha N hN₀ hN
  obtain rfl : y = v := DirectSum.of_injective (l P.twoRho)
    ((bijective_cohomologyLevel P ρ γ hγ A hN).1 (hz.trans hv.symm))
  simp only [MatrixRealisation.closureWeights, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, SetLike.mem_coe] at hy
  exact hy.2 m hm hd

end SatakePackage.LanglandsSatake

end

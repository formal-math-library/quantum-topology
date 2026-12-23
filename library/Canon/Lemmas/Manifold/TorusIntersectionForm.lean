import Canon.Lemmas.Bordism.TorusHomologyPairing
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Manifold.HomologyIntersectionForm

/-!
# The intersection form of the flat torus

* `Manifold.FlatTorus.isHomologyIntersectionForm_homologyForm`: the pairing of the two circles by
  Poincaré duality is the intersection form of the flat torus with its standard orientation.
-/

noncomputable section

namespace Manifold.FlatTorus

open scoped Manifold
open AlgebraicTopology CategoryTheory

/-- On the torus every cochain is relative to the empty boundary. -/
theorem mem_relativeCochains_boundary_int {n : ℕ} (φ : singularCochain (FlatTorus 2) ℤ n) :
    φ ∈ relativeCochains ℤ (FlatTorus 2) ℤ ((𝓡 2).boundary (FlatTorus 2)) n := by
  refine LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℤ).2 fun σ hσ => ?_)
  have h := hσ stdSimplex.barycenter
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact absurd h (Set.notMem_empty _)

/-- A class of a cap product with a fundamental cycle of the torus is the Poincaré dual. -/
theorem eq_dualMap_of_isCapClass {μ : singularChain (FlatTorus 2) (1 + 1)}
    (hμ : IsFundamentalCycle (FlatTorus.orientation 2) μ)
    (α : singularCocyclesB ℤ (FlatTorus 2) ℤ 1)
    {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))}
    (hx : IsHomologyIntersectionForm.IsCapClass μ α.1 x) :
    x = dualMap (Submodule.Quotient.mk α) := by
  obtain ⟨c, rfl, hc⟩ := hx
  refine (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap
    (M := BordismB.flatTorus) (q := 1) (p := 1) _).eq ?_ |>.symm
  exact ⟨μ, α, c, hμ, rfl, hc, rfl⟩

/-- **The torus.**  The pairing of its two circles by Poincaré duality is the intersection form
of the flat torus with its standard orientation. -/
theorem isHomologyIntersectionForm_homologyForm :
    IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) homologyForm := by
  refine ⟨⟨fundamentalCycle, isFundamentalCycle_fundamentalCycle,
    fun x => ?_⟩, fun μ α β x y hμ hx hy => ?_⟩
  · obtain ⟨γ, rfl⟩ := dualMap_surjective x
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
    obtain ⟨c, hc, hcl⟩ := exists_cycles_singularChainEval_eq_cochainCup (p := 1) α.1
      (mem_singularCocycles.1 α.2) fundamentalCycle
      (isFundamentalCycle_fundamentalCycle.boundary_eq_zero)
    exact ⟨⟨α.1, mem_relativeCochains_boundary_int _, α.2⟩, c, hcl.trans
      ((BordismB.ClosedOrientedManifold.isPoincareDual_mk_iff (M := BordismB.flatTorus) (q := 1)
        (p := 1) α isFundamentalCycle_fundamentalCycle).1
          (BordismB.ClosedOrientedManifold.isPoincareDual_poincareDualMap _)).symm, hc⟩
  · have hx' := eq_dualMap_of_isCapClass hμ ⟨α.1, (Submodule.mem_inf.1 α.2).2⟩ hx
    have hy' := eq_dualMap_of_isCapClass hμ ⟨β.1, (Submodule.mem_inf.1 β.2).2⟩ hy
    rw [hy.eq_singularCocycleEval ⟨α.1, (Submodule.mem_inf.1 α.2).2⟩, hx', hy']
    exact (homologyForm_dualMap _ _).trans (kronecker_dualMap _ _).symm

end Manifold.FlatTorus

end

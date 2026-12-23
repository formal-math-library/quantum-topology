/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.IndexGap.RetractRank
import Canon.TensorCat.Basic

/-!
# The relative commutant of a subalgebra and the bimodule `M`

For a subalgebra `N` of a complex algebra `M`, an element `x` of `M` that commutes with `N` acts
on the `N`-`N`-bimodule `M` by left multiplication, and this action is an endomorphism of the
bimodule (`Subfactor.inclusionBimodule.mulLeft`).  So the relative commutant of `N` in `M` embeds
into the endomorphisms of the even bimodule `M`; when the even bimodules form a fusion category
these are finite-dimensional.

## Main results

* `Subfactor.finiteDimensional_centralizer_of_isFusion`: the relative commutant of `N` in `M` is
  finite-dimensional when the even bimodules form a fusion category.
-/

open CategoryTheory ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- When the even bimodules of `N` in `M` form a fusion category, the elements of `M` that
commute with `N` form a finite-dimensional algebra: they are endomorphisms of the bimodule `M`. -/
theorem finiteDimensional_centralizer_of_isFusion (hfus : TensorCat.IsFusion ℂ (EvenBimod N)) :
    FiniteDimensional ℂ ↥(Subalgebra.centralizer ℂ (N : Set M)) := by
  let X : EvenBimod N := ⟨inclusionBimodule N, isEvenBimodule_inclusionBimodule N⟩
  have hfin : Module.Finite ℂ (inclusionBimodule N ⟶ inclusionBimodule N) :=
    (hfus.finite_hom X X).equiv InducedCategory.homLinearEquiv
  have hc : ∀ x : ↥(Subalgebra.centralizer ℂ (N : Set M)), ∀ n ∈ N, n * (x : M) = x * n :=
    fun x n hn => (Subalgebra.mem_centralizer_iff ℂ).mp x.2 n hn
  let f : ↥(Subalgebra.centralizer ℂ (N : Set M)) →ₗ[ℂ]
      (inclusionBimodule N ⟶ inclusionBimodule N) :=
    { toFun := fun x => inclusionBimodule.mulLeft N (x : M) (hc x)
      map_add' := fun x y => by
        refine ModuleCat.hom_ext (M := (inclusionBimodule N).toModuleCat)
          (N := (inclusionBimodule N).toModuleCat) (LinearMap.ext fun m => ?_)
        obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective m
        refine (inclusionBimodule.mulLeft_apply N _ _ m).trans ?_
        rw [Subalgebra.coe_add, add_mul, map_add]
        exact congrArg₂ (· + ·) (inclusionBimodule.mulLeft_apply N _ (hc x) m).symm
          (inclusionBimodule.mulLeft_apply N _ (hc y) m).symm
      map_smul' := fun c x => by
        refine ModuleCat.hom_ext (M := (inclusionBimodule N).toModuleCat)
          (N := (inclusionBimodule N).toModuleCat) (LinearMap.ext fun m => ?_)
        obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective m
        refine (inclusionBimodule.mulLeft_apply N _ _ m).trans ?_
        rw [Subalgebra.coe_smul, smul_mul_assoc, ← inclusionBimodule.base_smul_equiv]
        exact congrArg (fun z : (inclusionBimodule N).toModuleCat => c • z)
          (inclusionBimodule.mulLeft_apply N _ (hc x) m).symm }
  refine FiniteDimensional.of_injective f fun x y hxy => Subtype.ext ?_
  have h : (inclusionBimodule.mulLeft N (x : M) (hc x)).hom (inclusionBimodule.equiv N 1) =
      (inclusionBimodule.mulLeft N (y : M) (hc y)).hom (inclusionBimodule.equiv N 1) :=
    congrArg (fun g : inclusionBimodule N ⟶ inclusionBimodule N =>
      g.hom (inclusionBimodule.equiv N 1)) hxy
  rw [inclusionBimodule.mulLeft_apply, inclusionBimodule.mulLeft_apply, mul_one, mul_one] at h
  exact (inclusionBimodule.equiv N).injective h

end Subfactor

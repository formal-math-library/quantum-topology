import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The direct sum of a complex of modules

The terms of a cochain complex of modules, unbounded in both directions, have a direct sum with one
differential.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Detect.sumObj`: the direct sum.
* `SatakeTheory.CoarseFunctor.Detect.sumDiff`: its differential, with alternating signs.
* `SatakeTheory.CoarseFunctor.Detect.eventually_sum_sumπ`: elements are the sums of their components.
-/

universe u

noncomputable section

open CategoryTheory Limits
open scoped DirectSum

namespace SatakeTheory.CoarseFunctor.Detect

variable {D : Type u} [Ring D] (K : CochainComplex (ModuleCat.{u} D) ℤ)

/-- The direct sum of a complex. -/
abbrev sumObj : ModuleCat.{u} D := ModuleCat.of D (⨁ i, K.X i)

/-- The inclusion of a term in the direct sum of a complex. -/
def sumι (i : ℤ) : K.X i ⟶ sumObj K := ModuleCat.ofHom (DirectSum.lof D ℤ (fun i => K.X i) i)

/-- The projection to a term from the direct sum of a complex. -/
def sumπ (i : ℤ) : sumObj K ⟶ K.X i :=
  ModuleCat.ofHom (DirectSum.component D ℤ (fun i => K.X i) i)

/-- The differential on the direct sum of a complex, with alternating signs. -/
def sumDiff : sumObj K ⟶ sumObj K :=
  ModuleCat.ofHom (DirectSum.toModule D ℤ _ fun i =>
    ((i + 1).negOnePow • K.d i (i + 1) ≫ sumι K (i + 1)).hom)

@[reassoc]
theorem sumι_sumDiff {i j : ℤ} (h : i + 1 = j) :
    sumι K i ≫ sumDiff K = j.negOnePow • K.d i j ≫ sumι K j := by
  subst h
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact DirectSum.toModule_lof D (N := sumObj K) (φ := fun i =>
    ((i + 1).negOnePow • K.d i (i + 1) ≫ sumι K (i + 1)).hom) i x

@[reassoc]
theorem sumι_sumπ (i : ℤ) : sumι K i ≫ sumπ K i = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    DirectSum.component.lof_self D (M := fun i => K.X i) i x)

@[reassoc]
theorem sumι_sumπ_of_ne {i j : ℤ} (h : i ≠ j) : sumι K i ≫ sumπ K j = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    (DirectSum.component.of D (M := fun i => K.X i) j i x).trans (dif_neg h))

/-- Maps out of the direct sum of a complex are equal if they are so on its terms. -/
theorem sumObj_hom_ext {M : ModuleCat.{u} D} {f g : sumObj K ⟶ M}
    (h : ∀ i, sumι K i ≫ f = sumι K i ≫ g) : f = g :=
  ModuleCat.hom_ext (DirectSum.linearMap_ext D fun i => congrArg ModuleCat.Hom.hom (h i))

theorem sumDiff_sumπ {i j : ℤ} (h : i + 1 = j) :
    sumDiff K ≫ sumπ K j = j.negOnePow • sumπ K i ≫ K.d i j := by
  refine sumObj_hom_ext K fun l => ?_
  rw [sumι_sumDiff_assoc K rfl, Linear.units_smul_comp, Category.assoc, Linear.comp_units_smul]
  by_cases hl : l = i
  · subst hl
    subst h
    rw [sumι_sumπ, sumι_sumπ_assoc, Category.comp_id]
  · rw [sumι_sumπ_of_ne_assoc K hl, sumι_sumπ_of_ne K (by omega), zero_comp, comp_zero, smul_zero,
      smul_zero]

open Filter in
/-- An element of the direct sum of a complex is the sum of its components. -/
theorem eventually_sum_sumπ (c : ℤ) (x : sumObj K) : ∀ᶠ F : Finset ℤ in atTop,
    ∑ n ∈ F, (sumπ K (n - c) ≫ sumι K (n - c)).hom x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    refine (eventually_ge_atTop {i + c}).mono fun F hF => ?_
    rw [Finset.sum_eq_single_of_mem (i + c) (hF (Finset.mem_singleton_self _))]
    · rw [add_sub_cancel_right]
      exact congrArg (sumι K i).hom
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sumι_sumπ K i)) x)
    · intro n _ hn
      exact (congrArg (sumι K (n - c)).hom (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (sumι_sumπ_of_ne K (i := i) (j := n - c) (by omega))) x)).trans (map_zero _)
  | add x y hx hy =>
    refine (hx.and hy).mono fun F hF => ?_
    simp only [map_add, Finset.sum_add_distrib, hF.1, hF.2]

end SatakeTheory.CoarseFunctor.Detect

end

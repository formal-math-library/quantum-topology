/-
Homology classes of singular cycles given by their coefficients.
-/
import Canon.AlgebraicTopology.SingularChainHom
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Homology classes of singular cycles given by their coefficients

An integral singular chain given as a finitely supported integer function `z` on the singular
simplices is the chain `∑ z σ • σ` of Mathlib's singular chain complex, picked by the morphism
`singularChainHom z`.  This file computes with the homology classes of such chains.

## Main results

* `AlgebraicTopology.singularChainHom_comp_d`: a chain without boundary is a cycle of Mathlib's
  chain complex.
* `AlgebraicTopology.liftCycles_singularChainHom_homologyπ`: the class of the lift of
  `singularChainHom z` to the cycles is the homology class of the chain of `z`.
* `AlgebraicTopology.cycleClass_symm_eq_iff`: two singular cycles have the same homology class
  exactly when they differ by a boundary.
* `AlgebraicTopology.homologyMap_cycleClass_symm`: the map on homology of a continuous map sends
  the class of a cycle to the class of its image.
* `AlgebraicTopology.kronecker_mk_cycleClass_symm`: the Kronecker pairing of the class of a
  cocycle with the class of a cycle is the value of the cocycle on the cycle.
-/

universe u w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {d : ℕ}

/-- The chain picked by `singularChainHom z` is the sum of the chains of the simplices of `z`
with their coefficients. -/
theorem singularChainHom_hom_apply (z : singularChain X d) :
    (singularChainHom z).hom (ULift.up 1) = z.sum fun σ n => n • singularSimplexChain ℤ σ := by
  rw [singularChainHom, Finsupp.sum, Finsupp.sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ModuleCat.hom_zsmul]
  rfl

/-- The chain picked by `singularChainHom z` corresponds to the finitely supported function
`z`. -/
theorem singularChainLinearEquivFinsupp_singularChainHom (z : singularChain X d) :
    singularChainLinearEquivFinsupp ℤ X d ((singularChainHom z).hom (ULift.up 1)) = z := by
  rw [singularChainHom_hom_apply, Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- A singular chain whose boundary vanishes is a cycle of Mathlib's singular chain complex. -/
theorem singularChainHom_comp_d (z : singularChain X d)
    (hz : singularChainBoundary X d z = 0) (j : ℕ) :
    singularChainHom z ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ (ULift.{u} ℤ))).d d j = 0 := by
  by_cases hj : j + 1 = d
  · subst hj
    have h1 : singularChainBoundary X (j + 1)
        (singularChainLinearEquivFinsupp ℤ X (j + 1) ((singularChainHom z).hom (ULift.up 1))) =
        singularChainLinearEquivFinsupp ℤ X j
          ((((TopCat.toSSet.obj (TopCat.of X)).chainComplex
            (ModuleCat.of ℤ (ULift.{u} ℤ))).d (j + 1) j).hom
              ((singularChainHom z).hom (ULift.up 1))) :=
      LinearMap.congr_fun
        (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) j) _
    rw [singularChainLinearEquivFinsupp_singularChainHom, hz] at h1
    have h2 := (singularChainLinearEquivFinsupp ℤ X j).injective (h1.symm.trans (map_zero _).symm)
    ext a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} ℤ) := by
      apply ULift.ext
      simp
    rw [ha, map_zsmul, ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    erw [h2]
    exact zsmul_zero _
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hj), Limits.comp_zero]

/-- A singular chain whose boundary vanishes gives a cycle of Mathlib's singular chain
complex. -/
theorem isCycle_singularChainLinearEquivFinsupp_symm (z : singularChain X d)
    (hz : singularChainBoundary X d z = 0) :
    IsCycle ℤ (singularChainComplexB ℤ X) d ((singularChainLinearEquivFinsupp ℤ X d).symm z) := by
  cases d with
  | zero => exact isCycle_zero ℤ _
  | succ n =>
    rw [isCycle_succ_iff]
    apply (singularChainLinearEquivFinsupp ℤ X n).injective
    have h1 := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n)
      ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [← h1, hz, map_zero]

/-- The morphism `singularChainHom z` picks the chain that corresponds to `z`. -/
theorem singularChainHom_eq_gen (z : singularChain X d) :
    @Eq (ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (singularChainComplexB ℤ X).X d) (singularChainHom z)
      (Hurewicz.gen (coeffEquiv.{u} ℤ) ((singularChainLinearEquivFinsupp ℤ X d).symm z)) := by
  have h : (singularChainHom z).hom (ULift.up 1) =
      (singularChainLinearEquivFinsupp ℤ X d).symm z :=
    (LinearEquiv.eq_symm_apply _).2 (singularChainLinearEquivFinsupp_singularChainHom z)
  exact Hurewicz.gen_ext (coeffEquiv.{u} ℤ)
    (h.trans (Hurewicz.gen_apply (coeffEquiv.{u} ℤ) _).symm)

/-- The class of the lift to the cycles of `singularChainHom z` is the homology class of the
chain that corresponds to `z`. -/
theorem liftCycles_singularChainHom_homologyπ (z : singularChain X d)
    (h : singularChainHom z ≫ (singularChainComplexB ℤ X).d d ((ComplexShape.down ℕ).next d) = 0) :
    ((singularChainComplexB ℤ X).liftCycles (singularChainHom z) _ rfl h ≫
        (singularChainComplexB ℤ X).homologyπ d).hom (ULift.up 1) =
      cycleClass ℤ (singularChainComplexB ℤ X) d
        ((singularChainLinearEquivFinsupp ℤ X d).symm z) := by
  have key : ∀ (f : ModuleCat.of ℤ (ULift.{u} ℤ) ⟶ (singularChainComplexB ℤ X).X d)
      (x : (singularChainComplexB ℤ X).X d) (_ : f = Hurewicz.gen (coeffEquiv.{u} ℤ) x)
      (h1 : f ≫ (singularChainComplexB ℤ X).d d ((ComplexShape.down ℕ).next d) = 0),
      ((singularChainComplexB ℤ X).liftCycles f _ rfl h1 ≫
        (singularChainComplexB ℤ X).homologyπ d).hom (ULift.up 1) =
      cycleClass ℤ (singularChainComplexB ℤ X) d x := by
    intro f x hf h1
    subst hf
    rw [← gen_cycleClass ℤ d x _ rfl h1]
    exact Hurewicz.gen_apply (coeffEquiv.{u} ℤ) _
  exact key _ _ (singularChainHom_eq_gen z) _

/-- **Two singular cycles have the same homology class exactly when they differ by a
boundary.** -/
theorem cycleClass_symm_eq_iff (z z' : singularChain X d)
    (hz : singularChainBoundary X d z = 0) (hz' : singularChainBoundary X d z' = 0) :
    cycleClass ℤ (singularChainComplexB ℤ X) d ((singularChainLinearEquivFinsupp ℤ X d).symm z) =
        cycleClass ℤ (singularChainComplexB ℤ X) d
          ((singularChainLinearEquivFinsupp ℤ X d).symm z') ↔
      ∃ a : singularChain X (d + 1), singularChainBoundary X (d + 1) a = z - z' := by
  rw [cycleClass_eq_cycleClass_iff ℤ d _ _ (isCycle_singularChainLinearEquivFinsupp_symm z hz)
    (isCycle_singularChainLinearEquivFinsupp_symm z' hz')]
  have h1 : ∀ w : (singularChainComplexB ℤ X).X (d + 1),
      singularChainBoundary X (d + 1) (singularChainLinearEquivFinsupp ℤ X (d + 1) w) =
        singularChainLinearEquivFinsupp ℤ X d (((singularChainComplexB ℤ X).d (d + 1) d).hom w) :=
    fun w => LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) d) w
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨singularChainLinearEquivFinsupp ℤ X (d + 1) w, ?_⟩
    rw [h1, hw, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · rintro ⟨a, ha⟩
    refine ⟨(singularChainLinearEquivFinsupp ℤ X (d + 1)).symm a, ?_⟩
    apply (singularChainLinearEquivFinsupp ℤ X d).injective
    rw [← h1, LinearEquiv.apply_symm_apply, ha, map_sub, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

/-- The chain map of a continuous map sends the chain that corresponds to `z` to the chain that
corresponds to the image of `z`. -/
theorem singularChainMap_symm_apply {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (z : singularChain X d) :
    ((singularChainMap ℤ f).f d).hom ((singularChainLinearEquivFinsupp ℤ X d).symm z) =
      (singularChainLinearEquivFinsupp ℤ Y d).symm (singularChainPush d f z) := by
  apply (singularChainLinearEquivFinsupp ℤ Y d).injective
  have h1 := LinearMap.congr_fun (lmapDomain_comp_singularChainLinearEquivFinsupp f d)
    ((singularChainLinearEquivFinsupp ℤ X d).symm z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  rw [LinearEquiv.apply_symm_apply]
  exact h1.symm

/-- **The map on homology of a continuous map** sends the class of a singular cycle to the class
of its image. -/
theorem homologyMap_cycleClass_symm {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (z : singularChain X d) (hz : singularChainBoundary X d z = 0) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) d).hom
        (cycleClass ℤ (singularChainComplexB ℤ X) d
          ((singularChainLinearEquivFinsupp ℤ X d).symm z)) =
      cycleClass ℤ (singularChainComplexB ℤ Y) d
        ((singularChainLinearEquivFinsupp ℤ Y d).symm (singularChainPush d f z)) := by
  rw [homologyMap_cycleClass ℤ _ _ _ (isCycle_singularChainLinearEquivFinsupp_symm z hz),
    singularChainMap_symm_apply]

/-- The Kronecker pairing of the class of a cocycle with the class of a singular cycle is the
value of the cocycle on the cycle. -/
theorem kronecker_mk_cycleClass_symm {A : Type w} [AddCommGroup A]
    (φ : singularCocyclesB ℤ X A d) (z : singularChain X d)
    (hz : singularChainBoundary X d z = 0) :
    singularCohomologyB.kronecker ℤ X A d (Submodule.Quotient.mk φ)
        (cycleClass ℤ (singularChainComplexB ℤ X) d
          ((singularChainLinearEquivFinsupp ℤ X d).symm z)) =
      Finsupp.linearCombination ℤ (φ : singularCochain X A d) z := by
  have hx := isCycle_singularChainLinearEquivFinsupp_symm z hz
  rw [cycleClass_of_isCycle ℤ d _ hx]
  refine (singularCohomologyB.kronecker_mk_homologyπ ℤ φ _).trans ?_
  have h1 : (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles d).hom
      (((singularChainComplexB ℤ X).sc d).moduleCatCyclesIso.inv.hom
        ⟨(singularChainLinearEquivFinsupp ℤ X d).symm z, hx⟩)) =
      (singularChainLinearEquivFinsupp ℤ X d).symm z :=
    iCycles_moduleCatCyclesIso_inv ℤ d _ hx
  rw [h1]
  simp [singularChainEval, Finsupp.linearCombination_apply, Finsupp.sum]

end AlgebraicTopology

/-
First lemmas: singular cohomology and the singular chain complex.
-/
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Instances.RatLemmas

/-!
# Singular cohomology and the singular chain complex: first lemmas

## Main results

* `AlgebraicTopology.singularCochainMap_sub_mem_singularCoboundaries`: the cochain-level
  statement.
* `AlgebraicTopology.singularCohomologyB.map_eq_of_homotopic`: homotopic maps induce the same
  map on cohomology.
* `AlgebraicTopology.subsingleton_singularCohomology_of_contractibleSpace`: the cohomology
  of a contractible space vanishes in positive degrees.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section Homotopy

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u}
  [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A]

/-- The pull-backs of a cocycle along two homotopic maps differ by a coboundary. -/
theorem singularCochainMap_sub_mem_singularCoboundaries (n : ℕ) {f g : C(X, Y)}
    (H : f.Homotopy g) (φ : singularCocyclesB R Y A n) :
    singularCochainMap R A n f (φ : singularCochain Y A n) -
        singularCochainMap R A n g (φ : singularCochain Y A n) ∈
      singularCoboundariesB R X A n := by
  have H' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let h := H'.singularChainComplexFunctorObjMap (ModuleCat.of R (ULift.{u} R))
      (C := ModuleCat.{max u w} R)
  have hφ : singularCoboundary R Y A n (φ : singularCochain Y A n) = 0 := φ.2
  cases n with
  | zero =>
    have hcomm := h.comm 0
    rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex] at hcomm
    have key : singularCochainMap R A 0 f (φ : singularCochain Y A 0) =
        singularCochainMap R A 0 g (φ : singularCochain Y A 0) := by
      apply (singularChainEval_bijective R 0).1
      refine LinearMap.ext fun c => ?_
      rw [singularChainEval_singularCochainMap, singularChainEval_singularCochainMap, hcomm]
      rw [ModuleCat.hom_add, LinearMap.add_apply, map_add, ModuleCat.hom_comp,
        LinearMap.comp_apply, singularChainEval_d, hφ, map_zero, LinearMap.zero_apply, zero_add]
    rw [key, sub_self]
    exact Submodule.zero_mem _
  | succ m =>
    have hcomm := h.comm (m + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
    refine ⟨(singularChainEvalEquiv R m).symm
      ((singularChainEval R (m + 1) (φ : singularCochain Y A (m + 1))).comp
        (h.hom m (m + 1)).hom), ?_⟩
    apply (singularChainEval_bijective R (m + 1)).1
    refine LinearMap.ext fun c => ?_
    rw [map_sub, LinearMap.sub_apply, singularChainEval_singularCochainMap,
      singularChainEval_singularCochainMap, hcomm, ← singularChainEval_d]
    have h1 : singularChainEval R m ((singularChainEvalEquiv R m).symm
        ((singularChainEval R (m + 1) (φ : singularCochain Y A (m + 1))).comp
          (h.hom m (m + 1)).hom)) =
        (singularChainEval R (m + 1) (φ : singularCochain Y A (m + 1))).comp
          (h.hom m (m + 1)).hom :=
      (singularChainEvalEquiv R m).apply_symm_apply _
    rw [h1, ModuleCat.hom_add, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, map_add, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, singularChainEval_d, hφ, map_zero,
      LinearMap.zero_apply, add_zero, add_sub_cancel_right]

/-- Homotopic maps induce the same map on singular cohomology: the map induced by a homotopy. -/
theorem singularCohomologyB.map_eq_of_homotopy (n : ℕ) {f g : C(X, Y)} (H : f.Homotopy g) :
    singularCohomologyB.map R A n f = singularCohomologyB.map R A n g := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff]
  exact singularCochainMap_sub_mem_singularCoboundaries R A n H φ

/-- Homotopic maps induce the same map on singular cohomology. -/
theorem singularCohomologyB.map_eq_of_homotopic (n : ℕ) {f g : C(X, Y)} (H : f.Homotopic g) :
    singularCohomologyB.map R A n f = singularCohomologyB.map R A n g :=
  H.elim (singularCohomologyB.map_eq_of_homotopy R A n)

variable (X) in
/-- The singular cohomology of a contractible space vanishes in positive degrees. -/
theorem subsingleton_singularCohomology_of_contractibleSpace [ContractibleSpace X] {n : ℕ}
    (hn : n ≠ 0) : Subsingleton (singularCohomologyB R X A n) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic X
  have hpt : Subsingleton (singularCohomologyB R PUnit.{u + 1} A n) :=
    subsingleton_singularCohomology_of_subsingleton R PUnit.{u + 1} A hn
  have hconst : ContinuousMap.const X y =
      (ContinuousMap.const PUnit.{u + 1} y).comp (ContinuousMap.const X PUnit.unit) := rfl
  have hid : (LinearMap.id : singularCohomologyB R X A n →ₗ[R] singularCohomologyB R X A n) =
      (singularCohomologyB.map R A n (ContinuousMap.const X PUnit.unit)).comp
        (singularCohomologyB.map R A n (ContinuousMap.const PUnit.{u + 1} y)) := by
    rw [← singularCohomologyB.map_comp, ← hconst, ← singularCohomologyB.map_id,
      singularCohomologyB.map_eq_of_homotopic R A n hy]
  refine ⟨fun a b => ?_⟩
  have ha := congrArg (fun k => k a) hid
  have hb := congrArg (fun k => k b) hid
  simp only [LinearMap.id_coe, id_eq, LinearMap.comp_apply] at ha hb
  rw [ha, hb, Subsingleton.elim (singularCohomologyB.map R A n (ContinuousMap.const PUnit y) a)
    (singularCohomologyB.map R A n (ContinuousMap.const PUnit y) b)]

end Homotopy

end AlgebraicTopology

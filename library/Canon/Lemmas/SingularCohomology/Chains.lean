import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Data.Finsupp.Encodable
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.RatLemmas

/-!
# Singular cohomology and the singular chain complex

Facts on singular cohomology obtained from Mathlib's singular chain complex and singular
homology, through the evaluation of cochains on chains.

## The dual of the chain complex

Evaluation identifies the singular cochains with the `R`-linear maps on the singular chain
complex `S_*(X; R)` and carries the coboundary to composition with the boundary.  Hence
`H^n(X; A)` is the kernel of `δ : Hom_R (S_n, A) → Hom_R (S_{n+1}, A)` modulo the image of
`δ : Hom_R (S_{n-1}, A) → Hom_R (S_n, A)`.

* `AlgebraicTopology.map_singularChainEvalEquiv_singularCocycles`,
  `AlgebraicTopology.map_singularChainEvalEquiv_singularCoboundaries`: cocycles and coboundaries
  under the identification.
* `AlgebraicTopology.singularCohomologyEquivDual`: the resulting description of `H^n(X; A)`.

## Homotopy invariance

Homotopic maps induce chain homotopic maps of singular chain complexes (Mathlib's
`TopCat.Homotopy.singularChainComplexFunctorObjMap`).  Dualising the chain homotopy, the
pull-backs of a cocycle along two homotopic maps differ by a coboundary.

* `AlgebraicTopology.singularCochainMap_sub_mem_singularCoboundaries`: the cochain-level
  statement.
* `AlgebraicTopology.singularCohomologyB.map_eq_of_homotopic`: homotopic maps induce the same
  map on cohomology.
* `AlgebraicTopology.singularCohomologyB.equivOfHomotopyEquiv`: a homotopy equivalence induces
  an isomorphism on cohomology.
* `AlgebraicTopology.subsingleton_singularCohomology_of_contractibleSpace`: the cohomology
  of a contractible space vanishes in positive degrees.
* `AlgebraicTopology.singularCohomologyB.map_const`: the pull-back along a constant map vanishes
  in positive degrees.

## The rationals in degree zero

The space `ℚ` is totally disconnected, so that `H_0(ℚ; ℤ)` is the free abelian group on the
points of `ℚ`, a countable group, while `H^0(ℚ; ℤ)` is the group of all functions `ℚ → ℤ`, which
is uncountable.  Hence the two are not isomorphic.

* `AlgebraicTopology.countable_singularHomology_zero_rat`: `H_0(ℚ; ℤ)` is countable.
* `AlgebraicTopology.uncountable_singularCohomology_zero_rat`: `H^0(ℚ; ℤ)` is uncountable.
* `AlgebraicTopology.isEmpty_singularHomology_zero_rat_equiv_singularCohomology`: there is no
  bijection between them.

## Coefficients in a field

Over a field every subspace has a complement, so that a linear map on the cycles extends to the
chains and a linear map that vanishes on the cycles factors through the boundary.

* `AlgebraicTopology.singularCohomologyB.kronecker_bijective_of_field`: over a field the Kronecker
  pairing `H^n(X; A) → Hom (H_n(X), A)` is bijective.

## The circle

* `AlgebraicTopology.singularCohomologyB.exists_kronecker_circle_loop`: the Kronecker pairing
  with the class of the loop once around the circle is the isomorphism `H^1(S¹; A) ≃ A`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section Dual

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X] (A : Type v)
  [AddCommGroup A] [Module R A]

variable {X A} in
/-- Composing the evaluation of a cochain with the boundary of chains is evaluating its
coboundary. -/
theorem lcomp_d_singularChainEval (n : ℕ) (φ : singularCochain X A n) :
    LinearMap.lcomp R A
        ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom
        (singularChainEval R n φ) =
      singularChainEval R (n + 1) (singularCoboundary R X A n φ) :=
  LinearMap.ext fun c => singularChainEval_d R φ c

/-- Under evaluation, the cocycles are the linear maps on chains killed by composition with the
boundary. -/
theorem map_singularChainEvalEquiv_singularCocycles (n : ℕ) :
    (singularCocyclesB R X A n).map (singularChainEvalEquiv R n).toLinearMap =
      LinearMap.ker (LinearMap.lcomp R A
        ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom) := by
  ext L
  obtain ⟨φ, rfl⟩ := (singularChainEvalEquiv R n).surjective L
  have h1 : (singularChainEvalEquiv R n) φ = singularChainEval R n φ := rfl
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker, h1,
    lcomp_d_singularChainEval, mem_singularCocycles_iff]
  exact ⟨fun h => by rw [h, map_zero], fun h =>
    (singularChainEval_bijective R (n + 1)).1 (by rw [h, map_zero])⟩

/-- Under evaluation, the coboundaries are the linear maps on chains obtained by composition
with the boundary; in degree `0` the boundary `S_0 → S_0` of the complex is zero. -/
theorem map_singularChainEvalEquiv_singularCoboundaries (n : ℕ) :
    (singularCoboundariesB R X A n).map (singularChainEvalEquiv R n).toLinearMap =
      LinearMap.range (LinearMap.lcomp R A
        ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d n (n - 1)).hom) := by
  cases n with
  | zero =>
    have hd : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d 0 (0 - 1) = 0 :=
      HomologicalComplex.shape _ _ _ (by simp)
    rw [hd]
    have h0 : LinearMap.lcomp R A
        (0 : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X 0 ⟶
          (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (0 - 1)).hom = 0 := by
      ext L c
      simp
    rw [h0, LinearMap.range_zero]
    simp [singularCoboundariesB]
  | succ m =>
    ext L
    constructor
    · rintro ⟨φ, ⟨ψ, rfl⟩, rfl⟩
      exact ⟨singularChainEval R m ψ, lcomp_d_singularChainEval R m ψ⟩
    · rintro ⟨L', rfl⟩
      obtain ⟨ψ, rfl⟩ := (singularChainEval_bijective R m).2 L'
      exact ⟨singularCoboundary R X A m ψ, ⟨ψ, rfl⟩, (lcomp_d_singularChainEval R m ψ).symm⟩

/-- Singular cohomology is the cohomology of the dual of the singular chain complex:
`H^n(X; A)` is the kernel of composition with the boundary `S_{n+1}(X; R) → S_n(X; R)` on
`Hom_R (S_n(X; R), A)`, modulo the image of composition with the boundary
`S_n(X; R) → S_{n-1}(X; R)`, which for `n = 0` is the zero map of the complex. -/
noncomputable def singularCohomologyEquivDual (n : ℕ) :
    singularCohomologyB R X A n ≃ₗ[R]
      (LinearMap.ker (LinearMap.lcomp R A
          ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom) ⧸
        (LinearMap.range (LinearMap.lcomp R A
          ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d n (n - 1)).hom)).submoduleOf
          (LinearMap.ker (LinearMap.lcomp R A
            ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom))) :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofSubmodules (singularChainEvalEquiv R n) _ _
      (map_singularChainEvalEquiv_singularCocycles R X A n))
    (by
      ext ⟨L, hL⟩
      simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply]
      rw [← map_singularChainEvalEquiv_singularCoboundaries]
      constructor
      · rintro ⟨⟨φ, hφ⟩, hb, h⟩
        exact ⟨φ, hb, congrArg Subtype.val h⟩
      · rintro ⟨φ, hb, rfl⟩
        exact ⟨⟨φ, mem_singularCocycles_of_mem_singularCoboundaries R X A n hb⟩, hb, rfl⟩)

variable {X A} in
/-- The class of a cocycle `φ` corresponds to the class of the evaluation of `φ` on chains. -/
theorem singularCohomologyEquivDual_mk (n : ℕ) (φ : singularCocyclesB R X A n)
    (L : LinearMap.ker (LinearMap.lcomp R A
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom))
    (hL : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
      (L : _ →ₗ[R] A) (singularSimplexChain R σ) = (φ : singularCochain X A n) σ) :
    singularCohomologyEquivDual R X A n (Submodule.Quotient.mk φ) = Submodule.Quotient.mk L := by
  have h : (L : _ →ₗ[R] A) = singularChainEval R n (φ : singularCochain X A n) :=
    singularChain_linearMap_ext R fun σ => by
      rw [hL, singularChainEval_singularSimplexChain]
  have h' : L = LinearEquiv.ofSubmodules (singularChainEvalEquiv R n) _ _
      (map_singularChainEvalEquiv_singularCocycles R X A n) φ := Subtype.ext h
  rw [h']
  rfl

end Dual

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

/-- A homotopy equivalence between `X` and `Y` induces an isomorphism `H^n(Y; A) ≃ H^n(X; A)`, the
pull-back along the equivalence. -/
noncomputable def singularCohomologyB.equivOfHomotopyEquiv (n : ℕ)
    (e : ContinuousMap.HomotopyEquiv X Y) :
    singularCohomologyB R Y A n ≃ₗ[R] singularCohomologyB R X A n :=
  LinearEquiv.ofLinearMap (singularCohomologyB.map R A n e.toFun)
    (singularCohomologyB.map R A n e.invFun)
    (by rw [← singularCohomologyB.map_comp,
      singularCohomologyB.map_eq_of_homotopic R A n e.left_inv, singularCohomologyB.map_id])
    (by rw [← singularCohomologyB.map_comp,
      singularCohomologyB.map_eq_of_homotopic R A n e.right_inv, singularCohomologyB.map_id])

/-- The isomorphism induced by a homotopy equivalence is the pull-back along it. -/
theorem singularCohomologyB.equivOfHomotopyEquiv_apply (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y)
    (a : singularCohomologyB R Y A n) :
    singularCohomologyB.equivOfHomotopyEquiv R A n e a = singularCohomologyB.map R A n e.toFun a :=
  rfl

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

/-- The pull-back along a constant map vanishes in positive degrees: it factors through the
cohomology of a point. -/
theorem singularCohomologyB.map_const {n : ℕ} (hn : n ≠ 0) (y : Y) :
    singularCohomologyB.map R A n (ContinuousMap.const X y) = 0 := by
  have hpt : Subsingleton (singularCohomologyB R PUnit.{u + 1} A n) :=
    subsingleton_singularCohomology_of_subsingleton R PUnit.{u + 1} A hn
  have hconst : ContinuousMap.const X y =
      (ContinuousMap.const PUnit.{u + 1} y).comp (ContinuousMap.const X PUnit.unit) := rfl
  refine LinearMap.ext fun a => ?_
  rw [hconst, singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map R A n (ContinuousMap.const PUnit y) a) 0, map_zero,
    LinearMap.zero_apply]

end Homotopy

section Rat

/-- The zeroth integral singular homology of `ℚ` is countable. -/
theorem countable_singularHomology_zero_rat :
    Countable (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ℚ)) :=
  (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ ℤ)
    ℚ).toEquiv.countable_iff.2 (inferInstanceAs (Countable (ℚ →₀ ℤ)))

/-- The zeroth integral singular cohomology of `ℚ` is uncountable. -/
theorem uncountable_singularCohomology_zero_rat : Uncountable (singularCohomologyB ℤ ℚ ℤ 0) := by
  have h : Uncountable (ℚ → ℤ) := by
    rw [← Cardinal.aleph0_lt_mk_iff, ← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℚ,
      Cardinal.mk_eq_aleph0 ℤ, Cardinal.aleph0_power_aleph0]
    exact Cardinal.aleph0_lt_continuum
  exact (singularCohomologyZeroEquivFun ℤ ℚ ℤ
    eq_of_joined_of_totallyDisconnectedSpace).toEquiv.symm.uncountable_iff.1 h

/-- There is no bijection between the zeroth integral singular homology and the zeroth integral
singular cohomology of `ℚ`. -/
theorem isEmpty_singularHomology_zero_rat_equiv_singularCohomology :
    IsEmpty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ℚ)) ≃ singularCohomologyB ℤ ℚ ℤ 0) :=
  ⟨fun e =>
    have := countable_singularHomology_zero_rat
    have := uncountable_singularCohomology_zero_rat
    not_countable (α := singularCohomologyB ℤ ℚ ℤ 0) (e.countable_iff.1 inferInstance)⟩

end Rat

section Field

variable (k : Type w) [Field k] (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A]
  [Module k A]

/-- Over a field the Kronecker pairing is surjective: every linear map on homology is the
evaluation of a cocycle. -/
theorem singularCohomologyB.kronecker_surjective_of_field (n : ℕ) :
    Function.Surjective (singularCohomologyB.kronecker k X A n) := by
  intro f
  have hinj : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
      (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).iCycles n).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hinj)
  have hr' : ∀ z, r (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
      (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).iCycles n).hom z) = z :=
    fun z => congrArg (fun g => g z) hr
  obtain ⟨φ, hφL⟩ := (singularChainEval_bijective (X := X) (A := A) k n).2
    ((f.comp ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
      (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).homologyπ n).hom).comp r)
  have hφ : φ ∈ singularCocyclesB k X A n := by
    rw [mem_singularCocycles_iff]
    apply (singularChainEval_bijective k (n + 1)).1
    rw [map_zero]
    refine LinearMap.ext fun c => ?_
    have h1 : ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).d (n + 1) n).hom c =
        ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).iCycles n).hom
        (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).toCycles (n + 1) n).hom c) := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
    have h3 : ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).homologyπ n).hom
        (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).toCycles (n + 1) n).hom c) = 0 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.toCycles_comp_homologyπ]
      rfl
    rw [← singularChainEval_d, hφL, LinearMap.zero_apply, h1]
    change f (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
      (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).homologyπ n).hom (r _)) = 0
    rw [hr', h3]
    exact map_zero f
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, LinearMap.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
      (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)) n h
  rw [singularCohomologyB.kronecker_mk_homologyπ]
  change singularChainEval k n φ _ = _
  rw [hφL]
  change f (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
    (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).homologyπ n).hom (r _)) = _
  rw [hr']

/-- Over a field the Kronecker pairing is injective: a cocycle that vanishes on all cycles is a
coboundary. -/
theorem singularCohomologyB.kronecker_injective_of_field (n : ℕ) :
    Function.Injective (singularCohomologyB.kronecker k X A n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.mk_eq_zero_iff]
  have hval : ∀ z : (((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
      (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).cycles n,
      singularChainEval k n (φ : singularCochain X A n)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).iCycles n).hom z) = 0 := fun z => by
    rw [← singularCohomologyB.kronecker_mk_homologyπ]
    exact congrArg (fun g => g (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
      (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).homologyπ n).hom z)) ha
  cases n with
  | zero =>
    rw [mem_singularCoboundaries_zero_iff]
    apply (singularChainEval_bijective k 0).1
    rw [map_zero]
    refine LinearMap.ext fun c => ?_
    obtain ⟨z, rfl⟩ := exists_iCycles_zero_eq k c
    exact hval z
  | succ m =>
    rw [mem_singularCoboundaries_succ_iff]
    have hker : LinearMap.ker ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).d (m + 1) m).hom ≤
        LinearMap.ker (singularChainEval k (m + 1) (φ : singularCochain X A (m + 1))) := by
      intro c hc
      obtain ⟨z, rfl⟩ := exists_iCycles_eq_of_d_eq_zero k c hc
      exact hval z
    obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend
      (((LinearMap.ker ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).d (m + 1) m).hom).liftQ _ hker).comp
        (((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).d (m + 1)
            m).hom.quotKerEquivRange.symm : _ ≃ₗ[k] _).toLinearMap)
    obtain ⟨ψ, hψ⟩ := (singularChainEval_bijective (X := X) (A := A) k m).2 ψ'
    refine ⟨ψ, ?_⟩
    apply (singularChainEval_bijective k (m + 1)).1
    refine LinearMap.ext fun c => ?_
    have h := congrArg (fun g => g ⟨_, LinearMap.mem_range_self
      ((((singularChainComplexFunctor (ModuleCat.{max u w} k)).obj
        (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)).d (m + 1) m).hom c⟩) hψ'
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
      Submodule.liftQ_apply] at h
    rw [← singularChainEval_d, hψ, h]

/-- Over a field the Kronecker pairing identifies cohomology with the dual of homology:
`H^n(X; A) → Hom_k (H_n(X; k), A)` is bijective. -/
theorem singularCohomologyB.kronecker_bijective_of_field (n : ℕ) :
    Function.Bijective (singularCohomologyB.kronecker k X A n) :=
  ⟨singularCohomologyB.kronecker_injective_of_field k X A n,
    singularCohomologyB.kronecker_surjective_of_field k X A n⟩

end Field

section Circle

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- On the circle, the Kronecker pairing with the homology class of the loop that runs once
counterclockwise around the circle is the isomorphism of `H^1(S¹; A)` with `A` given by
evaluation on this loop. -/
theorem singularCohomologyB.exists_kronecker_circle_loop :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj
        (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
        (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).iCycles 1).hom z =
          singularSimplexChain R (SingularSimplex.ofPath (Circle.loop 0 1)) ∧
      ∀ a : singularCohomologyB R Circle A 1,
        singularCohomologyB.kronecker R Circle A 1 a
            (((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
              (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).homologyπ 1).hom z) =
          singularCohomologyOneCircle R A a := by
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero R
    (singularSimplexChain R (SingularSimplex.ofPath (Circle.loop 0 1)))
    (d_singularSimplexChain_ofPath R (Circle.loop 0 1))
  refine ⟨z, hz, fun a => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_singularSimplexChain,
    singularCohomologyOneCircle_mk]

end Circle

end AlgebraicTopology

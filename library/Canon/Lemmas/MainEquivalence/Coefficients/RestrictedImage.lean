import Canon.Lemmas.Algebra.Homology.SemifreeResolutionFunctor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.KProjective
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul
import Canon.Lemmas.MainEquivalence.Koszul.OperatorFunctor
import Canon.Lemmas.MainEquivalence.ProjectiveLine.InverseImageSections

/-!
# Restrictions of flat modules along regular sequences

A closed subscheme of a smooth affine scheme is cut out by a regular sequence of functions. The
sequence is regular on all flat modules over the operators, and their quotients are the restrictions
to the subscheme.

## Main results

* `CochainComplex.isRegularFamily_of_flat`: regular sequences on flat modules.
* `SatakeTheory.CoarseFunctor.Joint.flat_semifreeResolution`: semifree resolutions are flat.
* `SatakeTheory.CoarseFunctor.Joint.isRegularFamily_toImageOverConstants`: modules over the operators.
-/

noncomputable section

universe v u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer

namespace CochainComplex

variable {k R : Type*} {M : Type v} [CommRing k] [CommRing R] [AddCommGroup M] [Module k M]
  [Module R M]

/-- The multiples of elements of a ring in a module. -/
theorem mem_iSup_range_iff {ι : Type*} {f : ι → (M →ₗ[k] M)} {x : ι → R}
    (hf : ∀ i m, f i m = x i • m) {m : M} :
    m ∈ ⨆ i, LinearMap.range (f i) ↔ m ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M) := by
  constructor
  · intro h
    induction h using Submodule.iSup_induction' with
    | mem i m hm =>
      obtain ⟨y, rfl⟩ := hm
      rw [hf]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
  · intro h
    induction h using Submodule.smul_induction_on' with
    | smul r hr y hy =>
      clear hy
      induction hr using Submodule.span_induction generalizing y with
      | mem r hr =>
        obtain ⟨i, rfl⟩ := hr
        exact Submodule.mem_iSup_of_mem i ⟨y, hf i y⟩
      | zero =>
        rw [zero_smul]
        exact zero_mem _
      | add r s _ _ hr hs =>
        rw [add_smul]
        exact add_mem (hr y) (hs y)
      | smul a r _ hr =>
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact hr (a • y)
    | add y _ z _ hy hz => exact add_mem hy hz

/-- **Regular sequences are regular families on flat modules.** -/
theorem isRegularFamily_of_flat {n : ℕ} [Module.Flat R M] {N : Type v} [AddCommGroup N]
    [Module k N] {f : Fin n → (M →ₗ[k] M)} {x : Fin n → R} (hf : ∀ i m, f i m = x i • m)
    (hx : ∀ j, IsSMulRegular (R ⧸ Ideal.span (x '' Set.Iio j)) (x j)) {a : M →ₗ[k] N}
    (ha : Function.Surjective a)
    (hker : ∀ m, a m = 0 ↔ m ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M)) :
    IsRegularFamily f a := by
  refine ⟨ha, ?_, fun j m hm => ?_⟩
  · ext m
    rw [LinearMap.mem_ker, hker, mem_iSup_range_iff hf]
  · have hj : Set.range (fun i : {i // i < j} => x i.1) = x '' Set.Iio j := by
      rw [Set.image_eq_range]
      rfl
    rw [mem_iSup_range_iff (x := fun i : {i // i < j} => x i.1) fun i m => hf i.1 m, hj] at hm ⊢
    have h := ((tensorQuotEquivQuotSMul M
      (Ideal.span (x '' Set.Iio j))).isSMulRegular_congr (x j)).1 ((hx j).lTensor M)
    rw [← Submodule.Quotient.mk_eq_zero] at hm ⊢
    rw [hf] at hm
    exact h.right_eq_zero_of_smul hm

end CochainComplex

/-- The kernel of the map from a module to its restriction. -/
theorem one_tmul_eq_zero_iff {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (hs : Function.Surjective (algebraMap R A)) {m : M} :
    (1 : A) ⊗ₜ[R] m = 0 ↔ m ∈ RingHom.ker (algebraMap R A) • (⊤ : Submodule R M) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R A) hs
  have h := SetLike.ext_iff.1
    (LinearMap.ker_tensorProductMk (Q := M) (I := RingHom.ker (algebraMap R A))) m
  rw [← h, LinearMap.mem_ker, TensorProduct.mk_apply]
  refine Iff.trans (Iff.of_eq (congrArg (· = 0) ?_))
    (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M)).map_eq_zero_iff
  exact (congrArg (· ⊗ₜ[R] m) (map_one e).symm)

/-- The terms of semifree resolutions over a flat ring are flat. -/
theorem ModuleCat.flat_semifreeResolution {R D : Type u} [CommRing R] [Ring D] (f : R →+* D)
    [Module.Flat R ((restrictScalars f).obj (of D D))] (K : CochainComplex (ModuleCat.{u} D) ℤ)
    (q : ℤ) : Module.Flat R
      ((restrictScalars f).obj (((CochainComplex.SemifreeResolution.functor D).obj K).X q)) := by
  classical
  let ι := CochainComplex.SemifreeResolution.Gen K q
  have : Module.Flat R (ι →₀ (restrictScalars f).obj (of D D)) :=
    Module.Flat.of_linearEquiv (finsuppLequivDFinsupp R)
  exact Module.Flat.of_linearEquiv (N := (restrictScalars f).obj (of D (ι →₀ D)))
    (M := ι →₀ (restrictScalars f).obj (of D D))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => x }

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k R A : Type u} [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]
  [Algebra R A] [IsScalarTower k R A] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The terms of semifree resolutions are flat over the functions. -/
theorem flat_semifreeResolution (K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
    (q : ℤ) : Module.Flat R
      (((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj K).X q) := by
  have h := @ModuleCat.flat_semifreeResolution R (differentialOperators k R) _ _ (functionsHom k R)
    (by exact Module.Flat.of_linearEquiv (operatorsEquiv k R).symm)
  exact h K q

variable (k R A) in
/-- The inverse image, over the constants. -/
abbrev imageOverConstants : ModuleCat.{u} (differentialOperators k R) ⥤ ModuleCat.{u} k :=
  inverseImage k R A ⋙ ModuleCat.overConstants k (differentialOperators k A)

variable (k R A) in
/-- A module over the operators maps to its inverse image, linearly over the constants. -/
def toImageOverConstants :
    ModuleCat.overConstants k (differentialOperators k R) ⟶ imageOverConstants k R A where
  app M := ModuleCat.ofHom (X := (ModuleCat.overConstants k (differentialOperators k R)).obj M)
    (Y := (imageOverConstants k R A).obj M)
    { toFun := fun m => toInverseImage A M m
      map_add' := fun x y => (toInverseImage A M).map_add x y
      map_smul' := fun a (m : M) => (smul_toInverseImage M (P := algebraMap k _ a)
        (Q := algebraMap k _ a)
        (fun r => ((IsScalarTower.toAlgHom k R A).toLinearMap.map_smul a r).symm) m).symm }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable (hs : Function.Surjective (algebraMap R A)) {p : ℕ} {x : Fin p → R}
  (hker : RingHom.ker (algebraMap R A) = Ideal.span (Set.range x))
  (hx : ∀ j, IsSMulRegular (R ⧸ Ideal.span (x '' Set.Iio j)) (x j))

include hs hker hx in
/-- A regular sequence is regular on flat modules over the operators. -/
theorem isRegularFamily_toImageOverConstants (M : ModuleCat.{u} (differentialOperators k R))
    [Module.Flat R M] : CochainComplex.IsRegularFamily
      (fun i => ((ModuleCat.operatorHom k (mulOperator (k := k) (x i))).app M).hom)
      ((toImageOverConstants k R A).app M).hom := by
  let _ : Module R ((ModuleCat.overConstants k (differentialOperators k R)).obj M) :=
    functionsModule M
  have : Module.Flat R ((ModuleCat.overConstants k (differentialOperators k R)).obj M) :=
    ‹Module.Flat R M›
  refine CochainComplex.isRegularFamily_of_flat (R := R) (x := x) (fun i m => rfl) hx
    (TensorProduct.mk_surjective R M A hs) fun m => ?_
  rw [← hker]
  exact one_tmul_eq_zero_iff hs

end SatakeTheory.CoarseFunctor.Joint

end

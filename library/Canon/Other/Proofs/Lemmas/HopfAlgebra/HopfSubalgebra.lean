import Canon.Other.Proofs.HopfAlgebra.HopfSubalgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integral forms of Hopf algebras

Let `B` be a Dedekind domain with fraction field `K` and `H` a Hopf algebra over `K`. A
`B`-subalgebra `A` of `H` that the counit maps to `B`, the antipode to itself and the
comultiplication to the image of `A ⊗ A` is a Hopf algebra over `B`. The point is that `A` is
torsion free, hence flat, so that `A ⊗ A` and `A ⊗ (A ⊗ A)` embed into the tensor powers of `H`.
-/

noncomputable section

open TensorProduct

namespace Canon.HopfSubalgebra

variable {B K H : Type*} [CommRing B] [IsDedekindDomain B] [Field K] [Algebra B K]
  [IsFractionRing B K] [Ring H] [HopfAlgebra K H] [Algebra B H] [IsScalarTower B K H]
  (A : Subalgebra B H)

variable (K) in
lemma isTorsionFree_of_module (M : Type*) [AddCommGroup M] [Module K M] [Module B M]
    [IsScalarTower B K M] : Module.IsTorsionFree B M where
  isSMulRegular r hr := fun x y h => by
    have hr0 : algebraMap B K r ≠ 0 := by
      simpa using (IsFractionRing.injective B K).ne hr.ne_zero
    exact smul_right_injective M hr0 (by simpa [algebraMap_smul] using h)

variable (K) in
lemma flat_of_module (M : Type*) [AddCommGroup M] [Module K M] [Module B M]
    [IsScalarTower B K M] : Module.Flat B M :=
  have := isTorsionFree_of_module (B := B) K M
  inferInstance

variable (K) in
include K in
lemma flat_subalgebra : Module.Flat B A :=
  have := isTorsionFree_of_module (B := B) K H
  inferInstance

variable (K) in
include K in
lemma map_val_injective :
    Function.Injective (TensorProduct.map A.val.toLinearMap A.val.toLinearMap) := by
  have := flat_subalgebra K A
  have := flat_of_module (B := B) K H
  have hv : Function.Injective A.val.toLinearMap := Subtype.val_injective
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.coe_comp]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ hv).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ hv)

lemma includeTensor_injective : Function.Injective (includeTensor K A) :=
  ((IsLocalization.algebraTensorEquiv (nonZeroDivisors B) K H H).symm.restrictScalars B
    ).injective.comp (map_val_injective K A)

variable (K) in
/-- The map `A ⊗[B] (A ⊗[B] A) → H ⊗[K] (H ⊗[K] H)`. -/
def includeTensor₃ : A ⊗[B] (A ⊗[B] A) →ₗ[B] H ⊗[K] (H ⊗[K] H) :=
  ((IsLocalization.moduleTensorEquiv (nonZeroDivisors B) K H (H ⊗[K] H)).symm.restrictScalars B
    ).toLinearMap ∘ₗ TensorProduct.map A.val.toLinearMap (includeTensor K A).toLinearMap

omit [IsDedekindDomain B] in
lemma includeTensor₃_tmul (a : A) (z : A ⊗[B] A) :
    includeTensor₃ K A (a ⊗ₜ z) = (a : H) ⊗ₜ[K] includeTensor K A z :=
  rfl

lemma includeTensor₃_injective : Function.Injective (includeTensor₃ K A) := by
  have := flat_subalgebra K A
  have := flat_of_module (B := B) K (H ⊗[K] H)
  refine ((IsLocalization.moduleTensorEquiv (nonZeroDivisors B) K H (H ⊗[K] H)).symm.restrictScalars
    B).injective.comp ?_
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.coe_comp]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ (includeTensor_injective (K := K) A))

/-- It suffices to check closure on generators. -/
lemma isHopfSubalgebra_adjoin (s : Set H)
    (hΔ : ∀ a ∈ s, Coalgebra.comul (R := K) a ∈ (includeTensor K (Algebra.adjoin B s)).range)
    (hε : ∀ a ∈ s, Coalgebra.counit (R := K) a ∈ (algebraMap B K).range)
    (hS : ∀ a ∈ s, HopfAlgebra.antipode K a ∈ Algebra.adjoin B s) :
    IsHopfSubalgebra K (Algebra.adjoin B s) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · refine (Algebra.adjoin_le (S := (includeTensor K (Algebra.adjoin B s)).range.comap
      ((Bialgebra.comulAlgHom K H).restrictScalars B)) hΔ) ha
  · refine (Algebra.adjoin_le (S := (Algebra.ofId B K).range.comap
      ((Bialgebra.counitAlgHom K H).restrictScalars B)) hε) ha
  · induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply B K H, Algebra.algebraMap_eq_smul_one, map_smul,
        HopfAlgebra.antipode_one, ← Algebra.algebraMap_eq_smul_one,
        ← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [HopfAlgebra.antipode_mul_antidistrib]; exact mul_mem hy hx

variable {A} (h : IsHopfSubalgebra K A)

/-- The comultiplication of a Hopf subalgebra. -/
def comul : A →ₐ[B] A ⊗[B] A :=
  (AlgEquiv.ofInjective (includeTensor K A) (includeTensor_injective A)).symm.toAlgHom.comp
    ((((Bialgebra.comulAlgHom K H).restrictScalars B).comp A.val).codRestrict _
      fun a => h.comul_mem a a.2)

lemma includeTensor_comul (a : A) :
    includeTensor K A (comul h a) = Coalgebra.comul (R := K) (a : H) :=
  congrArg Subtype.val
    ((AlgEquiv.ofInjective (includeTensor K A) (includeTensor_injective A)).apply_symm_apply _)

/-- The counit of a Hopf subalgebra. -/
def counit : A →ₐ[B] B :=
  (AlgEquiv.ofInjective (Algebra.ofId B K) (IsFractionRing.injective B K)).symm.toAlgHom.comp
    ((((Bialgebra.counitAlgHom K H).restrictScalars B).comp A.val).codRestrict _
      fun a => h.counit_mem a a.2)

lemma algebraMap_counit (a : A) :
    algebraMap B K (counit h a) = Coalgebra.counit (R := K) (a : H) :=
  congrArg Subtype.val ((AlgEquiv.ofInjective (Algebra.ofId B K)
    (IsFractionRing.injective B K)).apply_symm_apply _)

/-- The antipode of a Hopf subalgebra. -/
def antipode : A →ₗ[B] A :=
  (((HopfAlgebra.antipode K (A := H)).restrictScalars B).comp A.val.toLinearMap).codRestrict
    (Subalgebra.toSubmodule A) fun a => h.antipode_mem a a.2

lemma coe_antipode (a : A) : (antipode h a : H) = HopfAlgebra.antipode K (a : H) := rfl

/-- The bialgebra structure of a Hopf subalgebra. -/
@[instance_reducible]
def bialgebra : Bialgebra B A :=
  Bialgebra.ofAlgHom (comul h) (counit h)
    (by
      refine AlgHom.ext fun a => includeTensor₃_injective (K := K) A ?_
      have hl : ∀ z : A ⊗[B] A, includeTensor₃ K A
          (Algebra.TensorProduct.assoc B B B A A A
            (Algebra.TensorProduct.map (comul h) (AlgHom.id B A) z)) =
          TensorProduct.assoc K H H H
            ((Coalgebra.comul (R := K)).rTensor H (includeTensor K A z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [Algebra.TensorProduct.map_tmul, includeTensor_tmul, LinearMap.rTensor_tmul,
            ← includeTensor_comul h]
          induction comul h x using TensorProduct.induction_on with
          | zero => simp
          | tmul u v => simp [includeTensor₃_tmul, includeTensor_tmul]
          | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
        | add u v hu hv => simp [hu, hv]
      have hr : ∀ z : A ⊗[B] A, includeTensor₃ K A
          (Algebra.TensorProduct.map (AlgHom.id B A) (comul h) z) =
          (Coalgebra.comul (R := K)).lTensor H (includeTensor K A z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [includeTensor₃_tmul, includeTensor_tmul, includeTensor_comul]
        | add u v hu hv => simp [hu, hv]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [hl, hr, includeTensor_comul, Coalgebra.coassoc_apply])
    (by
      refine AlgHom.ext fun a => (Algebra.TensorProduct.lid B A).injective (Subtype.ext ?_)
      have hl : ∀ z : A ⊗[B] A, ((Algebra.TensorProduct.lid B A
          (Algebra.TensorProduct.map (counit h) (AlgHom.id B A) z) : A) : H) =
          TensorProduct.lid K H
            ((Coalgebra.counit (R := K)).rTensor H (includeTensor K A z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [includeTensor_tmul, ← algebraMap_counit h, algebraMap_smul]
        | add u v hu hv => simp [hu, hv]
      simp only [AlgHom.comp_apply]
      rw [hl, includeTensor_comul, Coalgebra.rTensor_counit_comul]
      simp)
    (by
      refine AlgHom.ext fun a => (Algebra.TensorProduct.rid B B A).injective (Subtype.ext ?_)
      have hr : ∀ z : A ⊗[B] A, ((Algebra.TensorProduct.rid B B A
          (Algebra.TensorProduct.map (AlgHom.id B A) (counit h) z) : A) : H) =
          TensorProduct.rid K H
            ((Coalgebra.counit (R := K)).lTensor H (includeTensor K A z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [includeTensor_tmul, ← algebraMap_counit h, algebraMap_smul]
        | add u v hu hv => simp [hu, hv]
      simp only [AlgHom.comp_apply]
      rw [hr, includeTensor_comul, Coalgebra.lTensor_counit_comul]
      simp)

/-- The Hopf algebra structure of a Hopf subalgebra. -/
@[instance_reducible]
def hopfAlgebra : HopfAlgebra B A :=
  letI := bialgebra h
  { antipode := antipode h
    mul_antipode_rTensor_comul := by
      refine LinearMap.ext fun a => Subtype.ext ?_
      have e : ∀ z : A ⊗[B] A, ((LinearMap.mul' B A ((antipode h).rTensor A z) : A) : H) =
          LinearMap.mul' K H ((HopfAlgebra.antipode K).rTensor H (includeTensor K A z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [includeTensor_tmul, coe_antipode]
        | add u v hu hv => simp [hu, hv]
      change ((LinearMap.mul' B A ((antipode h).rTensor A (comul h a)) : A) : H) =
        algebraMap B H (counit h a)
      rw [e, includeTensor_comul, HopfAlgebra.mul_antipode_rTensor_comul_apply,
        IsScalarTower.algebraMap_apply B K H, algebraMap_counit]
    mul_antipode_lTensor_comul := by
      refine LinearMap.ext fun a => Subtype.ext ?_
      have e : ∀ z : A ⊗[B] A, ((LinearMap.mul' B A ((antipode h).lTensor A z) : A) : H) =
          LinearMap.mul' K H ((HopfAlgebra.antipode K).lTensor H (includeTensor K A z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [includeTensor_tmul, coe_antipode]
        | add u v hu hv => simp [hu, hv]
      change ((LinearMap.mul' B A ((antipode h).lTensor A (comul h a)) : A) : H) =
        algebraMap B H (counit h a)
      rw [e, includeTensor_comul, HopfAlgebra.mul_antipode_lTensor_comul_apply,
        IsScalarTower.algebraMap_apply B K H, algebraMap_counit] }

end Canon.HopfSubalgebra

/-
Two closed subschemes in one divisor of the base.
-/
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Two closed subschemes in one divisor of the base

Over a ring `P` let `I` and `K` be ideals of algebras `A` and `C` containing an element `e` of
`P`, regular on `A`, with `C` flat over `P` and `C ⧸ K` flat over `P ⧸ (e)`.  In `C ⊗ A` the two
ideals meet in `e` and their product, and `e` times a function is in the product only if the
function is in their sum.  So the intersection modulo the product, which is the first Tor of the
two quotients, is free of rank one over the functions on the intersection.

## Main results

* `TensorProduct.exact_lTensor_of_exact_mod`
* `Algebra.TensorProduct.inf_le_span_sup_mul`
* `Algebra.TensorProduct.mem_sup_of_mul_mem_mul`
-/

open TensorProduct

namespace TensorProduct

variable {P : Type*} [CommRing P] {e : P} {L : Type*} [AddCommGroup L] [Module P L]
  [Module (P ⧸ Ideal.span {e}) L] [IsScalarTower P (P ⧸ Ideal.span {e}) L]
  [Module.Flat (P ⧸ Ideal.span {e}) L]

omit [AddCommGroup L] [Module P L] [Module (P ⧸ Ideal.span {e}) L]
  [IsScalarTower P (P ⧸ Ideal.span {e}) L] [Module.Flat (P ⧸ Ideal.span {e}) L] in
/-- A multiple of `e` becomes zero over `P ⧸ (e)`. -/
theorem one_tmul_smul_eq_zero {X : Type*} [AddCommGroup X] [Module P X] (x : X) :
    (1 : P ⧸ Ideal.span {e}) ⊗ₜ[P] (e • x) = 0 := by
  have h : e • (1 : P ⧸ Ideal.span {e}) = 0 := by
    rw [_root_.Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self e
  rw [← TensorProduct.smul_tmul, h, TensorProduct.zero_tmul]

omit [AddCommGroup L] [Module P L] [Module (P ⧸ Ideal.span {e}) L]
  [IsScalarTower P (P ⧸ Ideal.span {e}) L] [Module.Flat (P ⧸ Ideal.span {e}) L] in
/-- Exactness modulo `e` is exactness over `P ⧸ (e)`. -/
theorem exact_baseChange_of_exact_mod {M N N' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup N'] [Module P M] [Module P N] [Module P N'] {f : M →ₗ[P] N} {g : N →ₗ[P] N'}
    (hgf : ∀ m, ∃ x, g (f m) = e • x)
    (hex : ∀ n, (∃ x, g n = e • x) → ∃ m y, n = f m + e • y) :
    Function.Exact (f.baseChange (P ⧸ Ideal.span {e})) (g.baseChange (P ⧸ Ideal.span {e})) := by
  intro z
  obtain ⟨n, rfl⟩ :=
    TensorProduct.mk_surjective P N (P ⧸ Ideal.span {e}) Ideal.Quotient.mk_surjective z
  refine ⟨fun hz => ?_, ?_⟩
  · rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul] at hz
    have h := congrArg (quotTensorEquivQuotSMul N' (Ideal.span {e})) hz
    rw [map_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {e})),
      quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨x, -, hx⟩ := h
    obtain ⟨m, y, rfl⟩ := hex n ⟨x, hx.symm⟩
    exact ⟨1 ⊗ₜ m, by
      rw [LinearMap.baseChange_tmul, TensorProduct.mk_apply, TensorProduct.tmul_add,
        one_tmul_smul_eq_zero, add_zero]⟩
  · rintro ⟨w, hw⟩
    rw [← hw]
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul q m =>
      obtain ⟨x, hx⟩ := hgf m
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hx, ← mul_one q, ← smul_eq_mul,
        ← TensorProduct.smul_tmul', one_tmul_smul_eq_zero, smul_zero]

omit [Module.Flat (P ⧸ Ideal.span {e}) L] in
/-- The base change to `P ⧸ (e)` cancels naturally. -/
theorem cancelBaseChange_lTensor_baseChange {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module P X] [Module P Y] (h : X →ₗ[P] Y)
    (z : L ⊗[P ⧸ Ideal.span {e}] ((P ⧸ Ideal.span {e}) ⊗[P] X)) :
    AlgebraTensorModule.cancelBaseChange P (P ⧸ Ideal.span {e}) (P ⧸ Ideal.span {e}) L Y
        ((h.baseChange (P ⧸ Ideal.span {e})).lTensor L z) =
      h.lTensor L
        (AlgebraTensorModule.cancelBaseChange P (P ⧸ Ideal.span {e}) (P ⧸ Ideal.span {e}) L X
          z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul l w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul q x =>
      rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
        AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.lTensor_tmul]

/-- Tensoring with a flat module over `P ⧸ (e)` keeps exactness modulo `e`. -/
theorem exact_lTensor_of_exact_mod {M N N' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup N'] [Module P M] [Module P N] [Module P N'] {f : M →ₗ[P] N} {g : N →ₗ[P] N'}
    (hgf : ∀ m, ∃ x, g (f m) = e • x)
    (hex : ∀ n, (∃ x, g n = e • x) → ∃ m y, n = f m + e • y) :
    Function.Exact (f.lTensor L) (g.lTensor L) := by
  have hL := Module.Flat.lTensor_exact L (exact_baseChange_of_exact_mod hgf hex)
  let c (X : Type _) [AddCommGroup X] [Module P X] :=
    AlgebraTensorModule.cancelBaseChange P (P ⧸ Ideal.span {e}) (P ⧸ Ideal.span {e}) L X
  intro z
  obtain ⟨z, rfl⟩ := (c N).surjective z
  rw [← cancelBaseChange_lTensor_baseChange g, LinearEquiv.map_eq_zero_iff, hL z]
  refine ⟨fun ⟨w, hw⟩ =>
    ⟨_, (cancelBaseChange_lTensor_baseChange f w).symm.trans (congrArg _ hw)⟩, fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨w, rfl⟩ := (AlgebraTensorModule.cancelBaseChange P (P ⧸ Ideal.span {e})
    (P ⧸ Ideal.span {e}) L M).surjective w
  exact ⟨w, (c N).injective ((cancelBaseChange_lTensor_baseChange f w).trans hw)⟩

end TensorProduct

namespace Algebra.TensorProduct

variable {P A C : Type*} [CommRing P] [CommRing A] [CommRing C] [Algebra P A] [Algebra P C]
  [Module.Flat P C] {e : P} (I : Ideal A) (K : Ideal C)

omit [Module.Flat P C] in
/-- The image of `K ⊗ I` is in the product of the extended ideals, and conversely. -/
theorem exists_rTensor_eq_of_mem_mul {x : C ⊗[P] A}
    (hx : x ∈ I.map (includeRight : A →ₐ[P] C ⊗[P] A) *
      K.map (includeLeft : C →ₐ[P] C ⊗[P] A)) :
    ∃ w, (I.restrictScalars P).subtype.lTensor C
      ((K.restrictScalars P).subtype.rTensor (I.restrictScalars P) w) = x := by
  induction hx using Submodule.mul_induction_on' with
  | add x _ y _ hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨v', rfl⟩ := hy
    exact ⟨v + v', by simp only [map_add]⟩
  | mem_mul_mem x hx y hy =>
    obtain ⟨u, rfl⟩ := (Ideal.map_includeRight_eq (A := C) I).le hx
    obtain ⟨v, rfl⟩ := (Ideal.map_includeLeft_eq (B := A) K).le hy
    clear hx hy
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add u u' hu hu' =>
      obtain ⟨w, hw⟩ := hu
      obtain ⟨w', hw'⟩ := hu'
      exact ⟨w + w', by simp only [map_add, hw, hw', add_mul]⟩
    | tmul c i =>
      induction v using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add v v' hv hv' =>
        obtain ⟨w, hw⟩ := hv
        obtain ⟨w', hw'⟩ := hv'
        exact ⟨w + w', by simp only [map_add, hw, hw', mul_add]⟩
      | tmul k a =>
        exact ⟨(⟨c * k.1, K.mul_mem_left c k.2⟩ : K.restrictScalars P) ⊗ₜ
          (⟨i.1 * a, I.mul_mem_right a i.2⟩ : I.restrictScalars P), by simp⟩

omit [Module.Flat P C] in
/-- The image of `K ⊗ I` is in the product. -/
theorem rTensor_lTensor_mem_mul (w : (K.restrictScalars P) ⊗[P] (I.restrictScalars P)) :
    (I.restrictScalars P).subtype.lTensor C
      ((K.restrictScalars P).subtype.rTensor (I.restrictScalars P) w) ∈
        I.map (includeRight : A →ₐ[P] C ⊗[P] A) * K.map (includeLeft : C →ₐ[P] C ⊗[P] A) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' hw hw' => simp only [map_add]; exact add_mem hw hw'
  | tmul k i =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Submodule.coe_subtype,
      Submodule.coe_subtype,
      show (k : C) ⊗ₜ[P] (i : A) = (1 ⊗ₜ[P] (i : A)) * ((k : C) ⊗ₜ[P] 1) by simp]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem includeRight i.2)
      (Ideal.mem_map_of_mem includeLeft k.2)

variable [Module (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]
  [IsScalarTower P (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]
  [Module.Flat (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]
  (hI : algebraMap P A e ∈ I)
include hI

/-- The multiples of `e`, as a map to the ideal. -/
private def mulElt : A →ₗ[P] I.restrictScalars P :=
  (e • LinearMap.id).codRestrict _ fun a => by
    show e • a ∈ I
    rw [Algebra.smul_def]
    exact I.mul_mem_right a hI

omit [Module.Flat P C] [Module (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]
  [IsScalarTower P (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]
  [Module.Flat (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)] in
private theorem lTensor_subtype_mulElt (x : C ⊗[P] A) :
    (I.restrictScalars P).subtype.lTensor C ((mulElt I hI).lTensor C x) = e • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul c a => simp [mulElt, TensorProduct.tmul_smul]

omit [Module.Flat P C] in
/-- **The two ideals meet in `e` and their product.** -/
theorem inf_le_span_sup_mul :
    I.map (includeRight : A →ₐ[P] C ⊗[P] A) ⊓ K.map (includeLeft : C →ₐ[P] C ⊗[P] A) ≤
      Ideal.span {algebraMap P (C ⊗[P] A) e} ⊔
        I.map (includeRight : A →ₐ[P] C ⊗[P] A) * K.map (includeLeft : C →ₐ[P] C ⊗[P] A) := by
  intro x hx
  obtain ⟨z, rfl⟩ := (Ideal.map_includeRight_eq (A := C) I).le hx.1
  let π := (K.restrictScalars P).mkQ
  have hK := rTensor_exact (A) (LinearMap.exact_subtype_mkQ (K.restrictScalars P))
    (Submodule.mkQ_surjective _)
  have h0 : (I.restrictScalars P).subtype.lTensor _ (π.rTensor _ z) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply]
    exact (hK _).2 ((Ideal.map_includeLeft_eq (B := A) K).le hx.2)
  obtain ⟨v, hv⟩ := (TensorProduct.exact_lTensor_of_exact_mod (e := e) (f := mulElt I hI)
    (g := (I.restrictScalars P).subtype) (L := C ⧸ K.restrictScalars P) (fun a => ⟨a, rfl⟩)
    (fun n ⟨a, ha⟩ => ⟨a, 0, by
      rw [smul_zero, add_zero]
      exact Subtype.ext ha⟩) _).1 h0
  obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective A (Submodule.mkQ_surjective _) v
  have h1 : π.rTensor _ (z - (mulElt I hI).lTensor C w) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply (π.rTensor _), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hv, sub_self]
  obtain ⟨u, hu⟩ := (rTensor_exact _ (LinearMap.exact_subtype_mkQ (K.restrictScalars P))
    (Submodule.mkQ_surjective _) _).1 h1
  rw [← sub_add_cancel z ((mulElt I hI).lTensor C w), ← hu, map_add, lTensor_subtype_mulElt,
    Algebra.smul_def, add_comm]
  exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    (rTensor_lTensor_mem_mul I K u)

/-- **`e` times a function is in the product only if it is in the sum.** -/
theorem mem_sup_of_mul_mem_mul (hA : IsSMulRegular A e) {a : C ⊗[P] A}
    (ha : algebraMap P (C ⊗[P] A) e * a ∈
      I.map (includeRight : A →ₐ[P] C ⊗[P] A) * K.map (includeLeft : C →ₐ[P] C ⊗[P] A)) :
    a ∈ I.map (includeRight : A →ₐ[P] C ⊗[P] A) ⊔ K.map (includeLeft : C →ₐ[P] C ⊗[P] A) := by
  obtain ⟨u, hu⟩ := exists_rTensor_eq_of_mem_mul I K ha
  let π := (K.restrictScalars P).mkQ
  have h0 : (mulElt I hI).lTensor C a = (K.restrictScalars P).subtype.rTensor _ u :=
    Module.Flat.lTensor_preserves_injective_linearMap (I.restrictScalars P).subtype
      (Submodule.injective_subtype _) (by rw [lTensor_subtype_mulElt, hu, Algebra.smul_def])
  have h1 : (mulElt I hI).lTensor _ (π.rTensor A a) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, h0]
    exact (rTensor_exact _ (LinearMap.exact_subtype_mkQ (K.restrictScalars P))
      (Submodule.mkQ_surjective _) _).2 ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := (TensorProduct.exact_lTensor_of_exact_mod (e := e)
    (f := (I.restrictScalars P).subtype) (g := mulElt I hI) (L := C ⧸ K.restrictScalars P)
    (fun i => ⟨i, rfl⟩) (fun b ⟨i, hi⟩ => ⟨i, 0, by
      rw [smul_zero, add_zero]
      exact hA (congrArg Subtype.val hi)⟩) _).1 h1
  obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective _ (Submodule.mkQ_surjective _) v
  obtain ⟨y, hy⟩ := (rTensor_exact A (LinearMap.exact_subtype_mkQ (K.restrictScalars P))
    (Submodule.mkQ_surjective _) (a - (I.restrictScalars P).subtype.lTensor C z)).1 (by
      rw [map_sub, ← hv, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor, sub_self])
  rw [← add_sub_cancel ((I.restrictScalars P).subtype.lTensor C z) a, ← hy]
  exact Submodule.add_mem_sup ((Ideal.map_includeRight_eq (A := C) I).ge ⟨z, rfl⟩)
    ((Ideal.map_includeLeft_eq (B := A) K).ge ⟨y, rfl⟩)

end Algebra.TensorProduct

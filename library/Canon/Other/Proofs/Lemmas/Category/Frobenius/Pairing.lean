/-
The pairing of a Frobenius algebra.
-/
import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The pairing of a Frobenius algebra

The form `(a, b) ↦ ε (a b)` of a Frobenius algebra is perfect, the underlying module is finite,
the copairing is unique, and a commutative Frobenius algebra is cocommutative.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct
open scoped MonObj ComonObj

namespace Canon.FrobeniusAlgebra

variable {k : Type u} [CommRing k] (A : FrobeniusAlgebra k)

/-- Multiplication of a Frobenius algebra as a bilinear map. -/
def mulMap : A.X →ₗ[k] A.X →ₗ[k] A.X := TensorProduct.curry μ[A.X].hom

/-- The pairing `(a, b) ↦ ε (a b)`. -/
def pairing : A.X →ₗ[k] Module.Dual k A.X := (mulMap A).compr₂ ε[A.X].hom

/-- The comultiplication of the unit. -/
def copairing : A.X ⊗[k] A.X := Δ[A.X].hom (η[A.X].hom (1 : k))

lemma comul_eq_rTensor_mulMap (a : A.X) :
    Δ[A.X].hom a = ((mulMap A) a).rTensor A.X (copairing A) := by
  have h := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (IsFrobeniusObj.comul_right_mul A.X)) (a ⊗ₜ[k] η[A.X].hom (1 : k))
  have h₁ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (MonObj.mul_one A.X)) (a ⊗ₜ[k] (1 : k))
  have h₂ : ∀ t : A.X ⊗[k] A.X,
      μ[A.X].hom.rTensor A.X ((TensorProduct.assoc k A.X A.X A.X).symm (a ⊗ₜ[k] t)) =
        ((mulMap A) a).rTensor A.X t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rfl
    | add s t hs ht => simp [tmul_add, map_add, hs, ht]
  rw [← h₂]
  refine ((congrArg Δ[A.X].hom ?_).symm.trans h.symm)
  exact h₁.trans (one_smul k a)

lemma comul_eq_lTensor_mulMap (a : A.X) :
    Δ[A.X].hom a = ((mulMap A).flip a).lTensor A.X (copairing A) := by
  have h := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (IsFrobeniusObj.comul_left_mul A.X)) (η[A.X].hom (1 : k) ⊗ₜ[k] a)
  have h₁ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (MonObj.one_mul A.X)) ((1 : k) ⊗ₜ[k] a)
  have h₂ : ∀ t : A.X ⊗[k] A.X,
      μ[A.X].hom.lTensor A.X (TensorProduct.assoc k A.X A.X A.X (t ⊗ₜ[k] a)) =
        ((mulMap A).flip a).lTensor A.X t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rfl
    | add s t hs ht => simp [add_tmul, map_add, hs, ht]
  rw [← h₂]
  refine ((congrArg Δ[A.X].hom ?_).symm.trans h.symm)
  exact h₁.trans (one_smul k a)

theorem isInverseCopairing_copairing : IsInverseCopairing (pairing A) (copairing A) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (ComonObj.counit_comul A.X)) x
    replace h : ε[A.X].hom.rTensor A.X (Δ[A.X].hom x) = (1 : k) ⊗ₜ[k] x := h
    rw [comul_eq_rTensor_mulMap, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp] at h
    refine (congrArg (TensorProduct.lid k A.X) h).trans ?_
    simp
  · have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (ComonObj.comul_counit A.X)) x
    replace h : ε[A.X].hom.lTensor A.X (Δ[A.X].hom x) = x ⊗ₜ[k] (1 : k) := h
    rw [comul_eq_lTensor_mulMap, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp] at h
    refine (congrArg (TensorProduct.rid k A.X) h).trans ?_
    simp

/-- A module with a bilinear form that has a copairing is finite and the form is perfect. -/
theorem _root_.Canon.IsInverseCopairing.finite {M : Type u} [AddCommGroup M] [Module k M]
    {B : M →ₗ[k] Module.Dual k M} {t : M ⊗[k] M} (h : IsInverseCopairing B t) : Module.Finite k M :=
        by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  classical
  refine ⟨⟨S.image Prod.snd, Submodule.eq_top_iff'.mpr fun x => ?_⟩⟩
  rw [← h.1 x]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))

theorem _root_.Canon.IsInverseCopairing.bijective {M : Type u} [AddCommGroup M] [Module k M]
    {B : M →ₗ[k] Module.Dual k M} {t : M ⊗[k] M} (h : IsInverseCopairing B t) :
    Function.Bijective B := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨fun x y hxy => ?_, fun f => ⟨∑ i ∈ S, f i.1 • i.2, LinearMap.ext fun x => ?_⟩⟩
  · rw [← h.1 x, ← h.1 y, hxy]
  · conv_rhs => rw [← h.2 x]
    simp [map_sum, mul_comm]

/-- A bilinear form has at most one copairing. -/
theorem _root_.Canon.IsInverseCopairing.unique {M : Type u} [AddCommGroup M] [Module k M]
    {B : M →ₗ[k] Module.Dual k M} {s t : M ⊗[k] M} (hs : IsInverseCopairing B s)
    (ht : IsInverseCopairing B t) : s = t := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset s
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset t
  have key : ∀ j : M × M, j.1 ⊗ₜ[k] j.2 = ∑ i ∈ S, i.1 ⊗ₜ[k] (B i.2 j.1 • j.2) := fun j => by
    conv_lhs => rw [← hs.2 j.1]
    simp [map_sum, sum_tmul, smul_tmul]
  conv_rhs => rw [Finset.sum_congr (s₁ := T) rfl fun j _ => key j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← ht.1 i.2]
  simp [map_sum, tmul_sum]

/-- A functional of a Frobenius algebra which kills all multiples of an element forces it to be
zero. -/
theorem eq_zero_of_counit_mul_eq_zero {a : A.X} (h : ∀ x, pairing A x a = 0) : a = 0 := by
  have : (pairing A).flip a = 0 := LinearMap.ext h
  rw [← (isInverseCopairing_copairing A).2 a, this]
  simp

/-- A commutative Frobenius algebra is cocommutative. -/
theorem comm_copairing (h : ∀ a b, mulMap A a b = mulMap A b a) :
    TensorProduct.comm k A.X A.X (copairing A) = copairing A := by
  refine IsInverseCopairing.unique ?_ (isInverseCopairing_copairing A)
  have hflip : (pairing A).flip = pairing A :=
    LinearMap.ext₂ fun x y => congrArg ε[A.X].hom (h y x)
  have hl : ∀ (f : Module.Dual k A.X) (t : A.X ⊗[k] A.X),
      TensorProduct.lid k A.X (f.rTensor A.X (TensorProduct.comm k A.X A.X t)) =
        TensorProduct.rid k A.X (f.lTensor A.X t) := by
    intro f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add s t hs ht => simp [map_add, hs, ht]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hl]
    conv_lhs => rw [← hflip]
    exact (isInverseCopairing_copairing A).2 x
  · have hr : ∀ (f : Module.Dual k A.X) (t : A.X ⊗[k] A.X),
        TensorProduct.rid k A.X (f.lTensor A.X (TensorProduct.comm k A.X A.X t)) =
          TensorProduct.lid k A.X (f.rTensor A.X t) := by
      intro f t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp
      | add s t hs ht => simp [map_add, hs, ht]
    rw [hr, hflip]
    exact (isInverseCopairing_copairing A).1 x

/-- A commutative Frobenius object in modules is a cocommutative comonoid. -/
theorem isCommComonObj [IsCommMonObj A.X] : IsCommComonObj A.X := by
  have h : ∀ a b, mulMap A a b = mulMap A b a := fun a b =>
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (IsCommMonObj.mul_comm A.X)) (a ⊗ₜ[k] b)).symm
  refine ⟨?_⟩
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun a => ?_
  change TensorProduct.comm k A.X A.X (Δ[A.X].hom a) = Δ[A.X].hom a
  have key : ∀ t : A.X ⊗[k] A.X,
      TensorProduct.comm k A.X A.X ((mulMap A a).rTensor A.X t) =
        ((mulMap A).flip a).lTensor A.X (TensorProduct.comm k A.X A.X t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [h a u]
    | add s t hs ht => simp [map_add, hs, ht]
  conv_lhs => rw [comul_eq_rTensor_mulMap]
  rw [key, comm_copairing A h, comul_eq_lTensor_mulMap]

/-- A linear isomorphism which respects the products and the counits is a morphism of Frobenius
algebras: the comultiplication is determined by the product and the counit. -/
theorem exists_hom_of_linearEquiv {A B : FrobeniusAlgebra k} (f : A.X ≃ₗ[k] B.X)
    (hmul : ∀ a b, f (mulMap A a b) = mulMap B (f a) (f b))
    (hcounit : ∀ a, ε[B.X].hom (f a) = ε[A.X].hom a) :
    ∃ g : A ⟶ B, ∀ a, g.hom.hom a = f a := by
  have hone : f (η[A.X].hom (1 : k)) = η[B.X].hom (1 : k) := by
    have hA := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (MonObj.mul_one A.X))
      (f.symm (η[B.X].hom (1 : k)) ⊗ₜ[k] (1 : k))
    have hB := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (MonObj.one_mul B.X))
      ((1 : k) ⊗ₜ[k] f (η[A.X].hom (1 : k)))
    replace hA : mulMap A (f.symm (η[B.X].hom (1 : k))) (η[A.X].hom (1 : k)) =
      (1 : k) • f.symm (η[B.X].hom (1 : k)) := hA
    replace hB : mulMap B (η[B.X].hom (1 : k)) (f (η[A.X].hom (1 : k))) =
      (1 : k) • f (η[A.X].hom (1 : k)) := hB
    have h := congrArg f hA
    rw [hmul, LinearEquiv.apply_symm_apply, hB, one_smul, one_smul,
      LinearEquiv.apply_symm_apply] at h
    exact h
  have hpair : ∀ a b, pairing B (f a) (f b) = pairing A a b := fun a b =>
    (congrArg ε[B.X].hom (hmul a b)).symm.trans (hcounit _)
  have hco : TensorProduct.map f.toLinearMap f.toLinearMap (copairing A) = copairing B := by
    refine IsInverseCopairing.unique (B := pairing B) ⟨fun x => ?_, fun x => ?_⟩
      (isInverseCopairing_copairing B)
    · obtain ⟨a, rfl⟩ := f.surjective x
      have key : ∀ t : A.X ⊗[k] A.X, TensorProduct.lid k B.X ((pairing B (f a)).rTensor B.X
          (TensorProduct.map f.toLinearMap f.toLinearMap t)) =
            f (TensorProduct.lid k A.X ((pairing A a).rTensor A.X t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => simp [hpair]
        | add s t hs ht => simp only [map_add, hs, ht]
      rw [key, (isInverseCopairing_copairing A).1]
    · obtain ⟨a, rfl⟩ := f.surjective x
      have key : ∀ t : A.X ⊗[k] A.X,
          TensorProduct.rid k B.X (((pairing B).flip (f a)).lTensor B.X
            (TensorProduct.map f.toLinearMap f.toLinearMap t)) =
              f (TensorProduct.rid k A.X (((pairing A).flip a).lTensor A.X t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => simp [hpair]
        | add s t hs ht => simp only [map_add, hs, ht]
      rw [key, (isInverseCopairing_copairing A).2]
  have hcomul : ∀ a, Δ[B.X].hom (f a) =
      TensorProduct.map f.toLinearMap f.toLinearMap (Δ[A.X].hom a) := by
    intro a
    rw [comul_eq_rTensor_mulMap, comul_eq_rTensor_mulMap, ← hco]
    generalize copairing A = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [hmul]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine ⟨@FrobeniusAlgebra.Hom.mk _ _ A B (ModuleCat.ofHom f.toLinearMap)
    { toIsMonHom := ⟨?_, ?_⟩, toIsComonHom := ⟨?_, ?_⟩ }, fun a => rfl⟩
  · exact ModuleCat.hom_ext (LinearMap.ext_ring hone)
  · exact ModuleCat.hom_ext (TensorProduct.ext' hmul)
  · exact ModuleCat.hom_ext (LinearMap.ext hcounit)
  · exact ModuleCat.hom_ext (LinearMap.ext hcomul)

end Canon.FrobeniusAlgebra

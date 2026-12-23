import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Invariants commute with flat base change

Let `A → B` be injective with image the elements fixed by finitely many endomorphisms of `B`. For a
flat `A`-algebra `C` with pushout `D`, the map `C → D` is injective and its image is the set of
elements fixed by the induced endomorphisms of `D`.

## Main results

* `Algebra.IsPushout.injective_algebraMap_of_flat`.
* `Algebra.IsPushout.exists_algebraMap_eq_of_forall_apply_eq`.
-/

open TensorProduct

namespace Algebra.IsPushout

variable (A B C : Type*) {D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] [Algebra C D] [Algebra B D] [IsScalarTower A C D]
  [IsScalarTower A B D] [Algebra.IsPushout A C B D] [Module.Flat A C]

/-- A flat base change of an injective algebra map is injective. -/
theorem injective_algebraMap_of_flat [FaithfulSMul A B] :
    Function.Injective (algebraMap C D) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := C) (Algebra.linearMap A B)
    (FaithfulSMul.algebraMap_injective A B)
  have e : ∀ c : C, algebraMap C D c =
      Algebra.IsPushout.equiv A C B D ((Algebra.linearMap A B).lTensor C (c ⊗ₜ 1)) := fun c => by
    simp [Algebra.IsPushout.equiv_tmul]
  intro c c' hc
  rw [e, e] at hc
  exact (_root_.TensorProduct.rid A C).symm.injective (h ((Algebra.IsPushout.equiv A C B D).injective hc))

variable {A B C}

/-- After a flat base change the elements fixed by finitely many endomorphisms still come from the
base. -/
theorem exists_algebraMap_eq_of_forall_apply_eq {ι : Type*} [Finite ι] (φ : ι → B →ₐ[A] B)
    (hφ : ∀ b : B, (∀ i, φ i b = b) → ∃ a, algebraMap A B a = b) (ψ : ι → D →ₐ[C] D)
    (hψ : ∀ i b, ψ i (algebraMap B D b) = algebraMap B D (φ i b)) {d : D} (hd : ∀ i, ψ i d = d) :
    ∃ c : C, algebraMap C D c = d := by
  classical
  cases nonempty_fintype ι
  let e := Algebra.IsPushout.equiv A C B D
  let δ : B →ₗ[A] (ι → B) := LinearMap.pi fun i => (φ i).toLinearMap - LinearMap.id
  have hex : Function.Exact (Algebra.linearMap A B) δ := fun b => by
    refine ⟨fun hb => hφ b fun i => sub_eq_zero.1 (congrFun hb i), ?_⟩
    rintro ⟨a, rfl⟩
    funext i
    simp [δ]
  have hnat (i : ι) (z : C ⊗[A] B) : e ((φ i).toLinearMap.lTensor C z) = ψ i (e z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c b => simp [e, Algebra.IsPushout.equiv_tmul, hψ]
    | add x y hx hy => simp [hx, hy]
  have hker : δ.lTensor C (e.symm d) = 0 := by
    refine (_root_.TensorProduct.piRight A A C fun _ : ι => B).injective ?_
    rw [map_zero]
    funext i
    have hpi : ∀ z : C ⊗[A] B, (_root_.TensorProduct.piRight A A C fun _ : ι => B) (δ.lTensor C z) i =
        (φ i).toLinearMap.lTensor C z - z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c b => simp [δ, TensorProduct.tmul_sub]
      | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]; abel
    rw [hpi, Pi.zero_apply, sub_eq_zero]
    exact e.injective (by rw [hnat, e.apply_symm_apply, hd])
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact C hex (e.symm d)).1 hker
  refine ⟨_root_.TensorProduct.rid A C z, ?_⟩
  rw [← e.apply_symm_apply d, ← hz]
  have key : ∀ z : C ⊗[A] A,
      algebraMap C D (_root_.TensorProduct.rid A C z) = e ((Algebra.linearMap A B).lTensor C z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      simp [e, Algebra.IsPushout.equiv_tmul, Algebra.smul_def, mul_comm,
        ← IsScalarTower.algebraMap_apply]
    | add x y hx hy => simp [hx, hy]
  exact key z

end Algebra.IsPushout

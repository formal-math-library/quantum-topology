import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Elements and linear maps descend along faithfully flat algebras

Let `B` be a faithfully flat algebra over `A`.  The elements of an `A`-module are the elements of
its base change to `B` that do not depend on the order of the two copies of `B`.  So linear maps
between `A`-modules are the linear maps between their base changes with this property.

## Main results

* `TensorProduct.mem_range_mk_one_iff_of_faithfullyFlat`: elements.
* `LinearMap.existsUnique_baseChange_eq`: linear maps.
-/

open TensorProduct Algebra.TensorProduct

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Module.FaithfullyFlat A B]

/-- **The elements of a module** are the elements of its base change that do not depend on the
order of the two copies. -/
theorem TensorProduct.mem_range_mk_one_iff_of_faithfullyFlat {x : B ⊗[A] N} :
    x ∈ LinearMap.range (TensorProduct.mk A B N 1) ↔
      LinearMap.rTensor N (includeLeftSubRight A B) x = 0 := by
  let s : B ⊗[A] (B ⊗[A] N) →ₗ[A] B ⊗[A] N :=
    (LinearMap.mul' A B).rTensor N ∘ₗ (TensorProduct.assoc A B B N).symm.toLinearMap
  let t : B ⊗[A] ((B ⊗[A] B) ⊗[A] N) →ₗ[A] B ⊗[A] (B ⊗[A] N) :=
    (TensorProduct.assoc A B B N).toLinearMap ∘ₗ ((LinearMap.mul' A B).rTensor B ∘ₗ
      (TensorProduct.assoc A B B B).symm.toLinearMap).rTensor N ∘ₗ
        (TensorProduct.assoc A B (B ⊗[A] B) N).symm.toLinearMap
  have key : (TensorProduct.mk A B N 1).lTensor B ∘ₗ s -
      t ∘ₗ ((includeLeftSubRight A B).rTensor N).lTensor B = LinearMap.id := by
    ext b c n
    simp [s, t, sub_tmul, tmul_sub]
  refine (Module.FaithfullyFlat.lTensor_reflects_exact A B (TensorProduct.mk A B N 1)
    ((includeLeftSubRight A B).rTensor N) (fun y => ⟨fun h => ⟨s y, ?_⟩, ?_⟩) x).symm
  · have := LinearMap.congr_fun key y
    simpa [h] using this
  · rintro ⟨y, rfl⟩
    induction y with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul b n => simp

/-- **Maps between modules** are maps between their base changes that do not depend on the order of
the two copies. -/
theorem LinearMap.existsUnique_baseChange_eq (e : B ⊗[A] M →ₗ[B] B ⊗[A] N)
    (he : ∀ m, LinearMap.rTensor N (includeLeftSubRight A B) (e (1 ⊗ₜ m)) = 0) :
    ∃! f : M →ₗ[A] N, f.baseChange B = e := by
  have hi : Function.Injective (TensorProduct.mk A B N 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective N
  choose f hf using fun m => TensorProduct.mem_range_mk_one_iff_of_faithfullyFlat.2 (he m)
  refine ⟨⟨⟨f, fun m n => hi ?_⟩, fun a m => hi ?_⟩, ?_, fun g hg => ?_⟩
  · rw [map_add, hf, hf, hf, tmul_add, map_add]
  · rw [map_smul, hf, hf, tmul_smul, RingHom.id_apply]
    exact (e.restrictScalars A).map_smul a _
  · ext m
    exact hf m
  · ext m
    refine hi ((hf m).trans ?_).symm
    rw [← hg]
    rfl

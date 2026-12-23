import Canon.Lemmas.RingTheory.FixedTensorGraded
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The tensor square over the fixed subring and over a subalgebra of invariants

For an algebra `R` over `k` with a ring endomorphism `s`, the subring of the elements fixed by `s`
and a subalgebra `B` with the same elements give the same tensor square `R ⊗ R`. This file
compares the two, together with their parts of a given total degree.
-/

open TensorProduct

namespace FixedTensor

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (s : R →+* R)
  (B : Subalgebra k R) (hB : ∀ x, x ∈ B ↔ s x = x)

/-- The identification of `R ⊗ R` over the subring fixed by `s` with `R ⊗ R` over a subalgebra
with the same elements, `a ⊗ b ↦ a ⊗ b`. -/
noncomputable def subalgebraEquiv : R ⊗[RingHom.eqLocus s (RingHom.id R)] R ≃+ R ⊗[B] R where
  toFun := TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun b => a ⊗ₜ[B] b
          map_zero' := tmul_zero _ _
          map_add' := tmul_add _ }
      map_zero' := AddMonoidHom.ext fun b => zero_tmul _ _
      map_add' := fun a a' => AddMonoidHom.ext fun b => add_tmul _ _ _ }
    fun r m n => TensorProduct.smul_tmul (⟨r.1, (hB _).mpr r.2⟩ : B) m n
  invFun := TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun b => a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b
          map_zero' := tmul_zero _ _
          map_add' := tmul_add _ }
      map_zero' := AddMonoidHom.ext fun b => zero_tmul _ _
      map_add' := fun a a' => AddMonoidHom.ext fun b => add_tmul _ _ _ }
    fun r m n => TensorProduct.smul_tmul
      (⟨r.1, (hB _).mp r.2⟩ : RingHom.eqLocus s (RingHom.id R)) m n
  left_inv x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' := map_add _

/-- The identification `subalgebraEquiv s B hB` sends a pure tensor `a ⊗ₜ b` over the subring fixed
by `s` to the pure tensor `a ⊗ₜ b` over `B`. -/
@[simp]
theorem subalgebraEquiv_tmul (a b : R) :
    subalgebraEquiv s B hB (a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b) = a ⊗ₜ[B] b :=
  rfl

/-- The inverse of `subalgebraEquiv s B hB` sends a pure tensor `a ⊗ₜ b` over `B` to the pure tensor
`a ⊗ₜ b` over the subring fixed by `s`. -/
@[simp]
theorem subalgebraEquiv_symm_tmul (a b : R) :
    (subalgebraEquiv s B hB).symm (a ⊗ₜ[B] b) = a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b :=
  rfl

/-- The part of total degree `e` corresponds to the span of the pure tensors of homogeneous
elements whose degrees add up to `e`. -/
theorem mem_totalDegree_iff_subalgebraEquiv_mem (𝒜 : ℤ → Submodule k R) (e : ℤ)
    (x : R ⊗[RingHom.eqLocus s (RingHom.id R)] R) :
    x ∈ totalDegree s 𝒜 e ↔ subalgebraEquiv s B hB x ∈
      Submodule.span k {t | ∃ (p : ℤ) (f g : R), f ∈ 𝒜 p ∧ g ∈ 𝒜 (e - p) ∧ f ⊗ₜ[B] g = t} := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, j, a, b, ha, hb, rfl, rfl⟩ := hx
      rw [subalgebraEquiv_tmul]
      exact Submodule.subset_span ⟨i, a, b, ha, by rwa [add_sub_cancel_left], rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  · intro hx
    have key : ∀ y ∈ Submodule.span k
        {t | ∃ (p : ℤ) (f g : R), f ∈ 𝒜 p ∧ g ∈ 𝒜 (e - p) ∧ f ⊗ₜ[B] g = t},
        (subalgebraEquiv s B hB).symm y ∈ totalDegree s 𝒜 e := by
      intro y hy
      induction hy using Submodule.closure_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul_mem c y hy =>
        obtain ⟨p, f, g, hf, hg, rfl⟩ := hy
        rw [smul_tmul', subalgebraEquiv_symm_tmul]
        exact tmul_mem 𝒜 ((𝒜 p).smul_mem c hf) hg (by ring)
    have h := key _ hx
    rwa [AddEquiv.symm_apply_apply] at h

end FixedTensor

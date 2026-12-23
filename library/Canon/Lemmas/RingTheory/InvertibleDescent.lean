import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.PicardGroup

/-!
# Descent of invertible modules along faithfully flat algebras

A module whose base change along a faithfully flat algebra is invertible is finite projective, and
near each prime an element and a linear form exhibit it as free of rank one.

## Main results

* `Module.Invertible.projective_of_faithfullyFlat`.
* `Module.Invertible.span_dual_apply_eq_top_of_faithfullyFlat`.
* `Module.Invertible.apply_smul_comm_of_faithfullyFlat`.
-/

open TensorProduct

namespace Module.Invertible

variable (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B] [hB : Module.FaithfullyFlat A B]
  [AddCommGroup M] [Module A M] [hM : Module.Invertible B (B ⊗[A] M)]

include B hB hM

/-- A module with invertible faithfully flat base change is projective. -/
theorem projective_of_faithfullyFlat : Module.Projective A M := by
  have := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (R := A) (M := M) B
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  have hex : Function.Exact (π.ker.subtype.baseChange B) (π.baseChange B) :=
    lTensor_exact B (LinearMap.exact_subtype_ker_map π) hπ
  have hinj : Function.Injective (π.ker.subtype.baseChange B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ π.ker.subtype_injective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (π.baseChange B) LinearMap.id
    (LinearMap.lTensor_surjective B hπ)
  have : Module.Finite B (B ⊗[A] π.ker) := by
    let r := LinearMap.id - s ∘ₗ π.baseChange B
    have hr (v : B ⊗[A] (Fin n → A)) : r v ∈ LinearMap.range (π.ker.subtype.baseChange B) :=
      (hex _).1 (by simp [r, ← LinearMap.comp_apply (π.baseChange B) s, hs])
    refine .of_surjective ((LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ r.codRestrict _ hr)
      fun z => ⟨π.ker.subtype.baseChange B z, ?_⟩
    have h0 : π.baseChange B (π.ker.subtype.baseChange B z) = 0 := (hex _).2 ⟨z, rfl⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by simp [r, h0])
  have := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (R := A) (M := π.ker) B
  have : Module.FinitePresentation A M :=
    Module.finitePresentation_of_surjective π hπ (Module.Finite.iff_fg.1 this)
  have : Module.Flat A M := Module.Flat.of_flat_tensorProduct A M B
  exact Module.Flat.projective_of_finitePresentation

/-- The values of linear forms on a module with invertible faithfully flat base change generate
the unit ideal. -/
theorem span_dual_apply_eq_top_of_faithfullyFlat :
    Ideal.span (Set.range fun p : Dual A M × M => p.1 p.2) = ⊤ := by
  classical
  let I := Ideal.span (Set.range fun p : Dual A M × M => p.1 p.2)
  have := projective_of_faithfullyFlat A B M
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := A) (P := M)).1 inferInstance
  have hmem (m : M) : m ∈ I • (⊤ : Submodule A M) := by
    have h := LinearMap.congr_fun hs m
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply] at h
    rw [← h]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
    exact Ideal.subset_span ⟨⟨(Finsupp.lapply i).comp s, m⟩, rfl⟩
  have hB (z : B ⊗[A] M) : z ∈ I.map (algebraMap A B) • (⊤ : Submodule B (B ⊗[A] M)) := by
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul b m =>
      refine Submodule.smul_induction_on (hmem m) (fun a ha m' _ => ?_) fun x y hx hy => ?_
      · rw [TensorProduct.tmul_smul, ← algebraMap_smul B a (b ⊗ₜ[A] m')]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top
      · rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hx hy
  have htop : I.map (algebraMap A B) = ⊤ := by
    obtain ⟨w, hw⟩ := (linearEquiv B (B ⊗[A] M)).surjective 1
    refine (Ideal.eq_top_iff_one _).2 (hw ▸ ?_)
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul f z =>
      change f z ∈ I.map (algebraMap A B)
      refine Submodule.smul_induction_on (hB z) (fun a ha y _ => ?_) fun x y hx hy => ?_
      · rw [map_smul]
        exact Ideal.mul_mem_right _ _ ha
      · rw [map_add]
        exact add_mem hx hy
  change I = ⊤
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) I, htop, Ideal.comap_top]

/-- In a module with invertible faithfully flat base change, `f x • y = f y • x`. -/
theorem apply_smul_comm_of_faithfullyFlat (f : Dual A M) (x y : M) : f x • y = f y • x := by
  refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M ?_
  let g : Dual B (B ⊗[A] M) := (TensorProduct.AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ
    f.baseChange B
  have h := congrArg (TensorProduct.lift ((LinearMap.lsmul B (B ⊗[A] M)).comp g))
    (Module.Invertible.tmul_comm : (1 ⊗ₜ x : B ⊗[A] M) ⊗ₜ[B] (1 ⊗ₜ y : B ⊗[A] M) = _)
  simpa [g, ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul'] using h

end Module.Invertible

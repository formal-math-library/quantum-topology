import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.WordAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Projections that the read-off value does not see

An operator that the read-off value kills after every operator vanishes on the root vector, and
one that it kills before every operator maps into the kernel of the evaluation at the empty word.
So there is a projection that the read-off value does not see and that annihilates all operators
of the first kind from the right, and one that annihilates those of the second kind from the left.

## Main results

* `Canon.Kontsevich.BoundedWordMap.exists_rightProjection`
* `Canon.Kontsevich.BoundedWordMap.exists_leftProjection`
-/

noncomputable section

namespace Canon.Kontsevich.BoundedWordMap

variable {L V : Type*} [AddCommGroup V] [Module ℂ V] [Finite L] {m : ℕ}
  (σ : BoundedWordMap L V m)

/-- There is an operator that the read-off value does not see on the right and that all operators
killed by it after every operator annihilate. -/
theorem exists_rightProjection : ∃ E : σ.Operator, (∀ X, σ.readOff (X * E) = σ.readOff X) ∧
    ∀ R : σ.Operator, (∀ Y, σ.readOff (Y * R) = 0) → R * E = 0 := by
  obtain ⟨C, hC⟩ := (ℂ ∙ σ.root).exists_isCompl
  refine ⟨LinearMap.toContinuousLinearMap ((ℂ ∙ σ.root).projection C hC), fun X => ?_,
    fun R hR => ?_⟩
  · have h := Submodule.projection_apply_of_mem_left hC (Submodule.mem_span_singleton_self σ.root)
    simp [readOff, h]
  · have h0 : R σ.root = 0 := by
      refine σ.coord.symm.injective (Subtype.ext (funext fun v => ?_))
      have hv : (σ.coord.symm ((v.map σ.op).prod (R σ.root)) : List L → V) [] = 0 := hR _
      rw [← σ.coord.apply_symm_apply (R σ.root), σ.prod_op_apply, List.nil_append] at hv
      simpa using hv
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (Submodule.projection_apply_mem hC x)
    show R ((ℂ ∙ σ.root).projection C hC x) = 0
    rw [← hs, map_smul, h0, smul_zero]

/-- There is an operator that the read-off value does not see on the left and that annihilates all
operators killed by it before every operator. -/
theorem exists_leftProjection : ∃ E : σ.Operator, (∀ X, σ.readOff (E * X) = σ.readOff X) ∧
    ∀ R : σ.Operator, (∀ Y, σ.readOff (R * Y) = 0) → E * R = 0 := by
  by_cases hroot : σ.root = 0
  · exact ⟨0, fun X => by simp [readOff, hroot], fun R _ => zero_mul R⟩
  set ψ : (Fin (Module.finrank ℂ σ.Space) → ℂ) →ₗ[ℂ] V :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : List L => V) []).comp
      (σ.Space.subtype.comp σ.coord.symm.toLinearMap)
  obtain ⟨C, hC⟩ := (LinearMap.ker ψ).exists_isCompl
  refine ⟨LinearMap.toContinuousLinearMap (C.projection _ hC.symm), fun X => ?_, fun R hR => ?_⟩
  · show ψ (C.projection _ hC.symm (X σ.root)) = ψ (X σ.root)
    have h : ψ ((LinearMap.ker ψ).projection C hC (X σ.root)) = 0 :=
      LinearMap.mem_ker.1 (Submodule.projection_apply_mem hC _)
    conv_rhs =>
      rw [← Submodule.projection_add_projection_eq_self hC (X σ.root), map_add, h, zero_add]
  · refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hroot
    refine (Submodule.projection_apply_eq_zero_iff hC.symm).2 (LinearMap.mem_ker.2 ?_)
    have h : ψ (R ((LinearMap.toContinuousLinearMap (f.smulRight x)) σ.root)) = 0 := hR _
    simpa [hf] using h

end Canon.Kontsevich.BoundedWordMap

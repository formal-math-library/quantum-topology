import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Separable algebras stay semisimple under extension of the field

Averaging a linear projection onto a left ideal by a central tensor with product one makes it
linear over the algebra, also after any extension of the field.
-/

open scoped TensorProduct

namespace Canon

universe w v u

/-- A separable algebra over a field stays semisimple under any extension of the field. -/
theorem isSemisimpleRing_tensorProduct {k : Type w} [Field k] (K : Type v) [Field K] [Algebra k K]
    {D : Type u} [Ring D] [Algebra k D] (h : IsSeparableAlgebra k D) :
    IsSemisimpleRing (K ⊗[k] D) := by
  obtain ⟨e, hc, he⟩ := h
  let R := K ⊗[k] D
  refine (isSemisimpleModule_iff R R).mpr ⟨fun N => ?_⟩
  obtain ⟨π₀, hπ₀⟩ := (N.restrictScalars K).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let π : R →ₗ[K] R := (N.restrictScalars K).subtype ∘ₗ π₀
  have hπ : ∀ x ∈ N, π x = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hπ₀ ⟨x, hx⟩)
  let L : D →ₐ[k] R := Algebra.TensorProduct.includeRight
  let Φ : D →ₗ[k] D →ₗ[k] (R →ₗ[K] R) := LinearMap.mk₂ k
    (fun u v => LinearMap.mulLeft K (L u) ∘ₗ π ∘ₗ LinearMap.mulLeft K (L v))
    (fun u u' v => by ext; simp [add_mul])
    (fun c u v => by ext; simp)
    (fun u v v' => by ext; simp [add_mul, mul_add])
    (fun c u v => by ext; simp [π.map_smul_of_tower])
  let avg : D ⊗[k] D →ₗ[k] (R →ₗ[K] R) := TensorProduct.lift Φ
  have happly : ∀ (u v : D) (x : R), avg (u ⊗ₜ[k] v) x = L u * π (L v * x) := fun _ _ _ => rfl
  have hleft : ∀ (d : D) (s : D ⊗[k] D) (x : R),
      avg ((d ⊗ₜ[k] 1) * s) x = L d * avg s x := fun d s x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, happly, map_mul,
        mul_assoc]
    | add s s' hs hs' => simp only [mul_add, map_add, LinearMap.add_apply, hs, hs']
  have hright : ∀ (d : D) (s : D ⊗[k] D) (x : R),
      avg (s * (1 ⊗ₜ[k] d)) x = avg s (L d * x) := fun d s x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, happly, map_mul,
        mul_assoc]
    | add s s' hs hs' => simp only [add_mul, map_add, LinearMap.add_apply, hs, hs']
  have hmem : ∀ (s : D ⊗[k] D) (x : R), avg s x ∈ N := fun s x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rw [happly]; exact N.smul_mem (L u) (π₀ (L v * x)).2
    | add s s' hs hs' => rw [map_add, LinearMap.add_apply]; exact N.add_mem hs hs'
  have hid : ∀ (s : D ⊗[k] D), ∀ x ∈ N, avg s x = L (LinearMap.mul' k D s) * x := fun s x hx => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      have hv : L v * x ∈ N := N.smul_mem (L v) hx
      rw [happly, hπ _ hv, LinearMap.mul'_apply, map_mul, mul_assoc]
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, add_mul, hs, hs']
  have hlin : ∀ (r x : R), avg e (r * x) = r * avg e x := fun r x => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a d =>
      have ha : a ⊗ₜ[k] d = a • L d := by
        change a ⊗ₜ[k] d = a • (1 : K) ⊗ₜ[k] d
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, smul_mul_assoc, smul_mul_assoc, map_smul, ← hright, ← hc d, hleft]
    | add r r' hr hr' => simp only [add_mul, map_add, hr, hr']
  let p : R →ₗ[R] N :=
    { toFun := fun x => ⟨avg e x, hmem e x⟩
      map_add' := fun x y => Subtype.ext (map_add (avg e) x y)
      map_smul' := fun r x => Subtype.ext (hlin r x) }
  exact ⟨LinearMap.ker p, LinearMap.isCompl_of_proj (f := p) fun x => Subtype.ext (by
    change avg e (x : R) = (x : R)
    rw [hid e _ x.2, he, map_one, one_mul])⟩

end Canon

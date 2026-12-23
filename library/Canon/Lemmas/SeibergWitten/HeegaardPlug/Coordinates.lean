/-
Exact fields in the coordinates of their frame.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# Exact fields in coordinates

The frame of an exact field gives coordinates on the tangent spaces. We write the almost complex
structure in them, and show that the kernel of the two-form is spanned by the field.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.leftMul_eq`: the almost complex structure.
* `SeibergWitten.HeegaardPlug.ExactField.exists_eq_smul`: the kernel of the two-form.
-/

open Manifold Module Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

namespace ExactField

variable (F : ExactField o)

/-- The tangent space in the coordinates of the frame. -/
def coord (x : M) : TangentSpace (𝓡 3) x ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  (F.isFrame.toBasisAt (mem_univ x)).equivFun

/-- The coordinates are those of the frame. -/
theorem coord_symm_apply (x : M) (a : Fin 3 → ℝ) : (F.coord x).symm a = F.vector a x := by
  refine (Basis.equivFun_symm_apply _ a).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [F.isFrame.toBasisAt_coe (mem_univ x) k]

theorem coord_vector (x : M) (a : Fin 3 → ℝ) : F.coord x (F.vector a x) = a := by
  rw [← coord_symm_apply, LinearEquiv.apply_symm_apply]

theorem vector_coord (x : M) (u : TangentSpace (𝓡 3) x) : F.vector (F.coord x u) x = u := by
  rw [← coord_symm_apply, LinearEquiv.symm_apply_apply]

/-- The almost complex structure in the coordinates of the frame. -/
theorem leftMul_eq (x : M) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    leftMul F.isFrame F.field x w = (-(F.field x ⬝ᵥ F.coord x w.2),
      F.vector (w.1 • F.field x + F.field x ⨯₃ F.coord x w.2) x) :=
  leftMul_apply F.isFrame F.field x w

/-- The kernel of the two-form is spanned by the field. -/
theorem exists_eq_smul {x : M} (h0 : F.field x ≠ 0) {u : TangentSpace (𝓡 3) x}
    (hu : ∀ w, extDeriv (𝓡 3) F.form x ![u, w] = 0) : ∃ k : ℝ, u = k • F.vector (F.field x) x := by
  set v := F.field x
  set a := F.coord x u with ha
  have h1 (b : Fin 3 → ℝ) : v ⬝ᵥ (a ⨯₃ b) = 0 := by
    rw [← F.extDeriv_apply x a b]
    have h2 : ∑ k, a k • F.frame k x = u := F.vector_coord x u
    rw [h2]
    exact hu _
  have h2 : v ⨯₃ a = 0 := by
    have h3 := h1 (v ⨯₃ a)
    rw [triple_product_permutation, triple_product_permutation] at h3
    exact dotProduct_self_eq_zero.1 h3
  have h3 : v ⬝ᵥ v ≠ 0 := fun h => h0 (dotProduct_self_eq_zero.1 h)
  have h4 : a = ((v ⬝ᵥ a) / (v ⬝ᵥ v)) • v := by
    have h4 := cross_cross_eq_smul_sub_smul' v v a
    rw [h2, map_zero, eq_comm, sub_eq_zero] at h4
    rw [div_eq_inv_mul, mul_smul, h4, inv_smul_smul₀ h3]
  refine ⟨(v ⬝ᵥ a) / (v ⬝ᵥ v), ?_⟩
  rw [← F.vector_coord x u, ← ha, ← coord_symm_apply, ← coord_symm_apply, ← map_smul, ← h4]

/-- A flat zero is a zero. -/
theorem IsFlatZero.field_zero {F : ExactField o} {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (h : F.IsFlatZero σ ρ f) : F.field (f 0) = 0 := by
  rw [h.field_apply 0 (by rw [h.source_eq]; simp)]
  simp

end ExactField

end SeibergWitten.HeegaardPlug

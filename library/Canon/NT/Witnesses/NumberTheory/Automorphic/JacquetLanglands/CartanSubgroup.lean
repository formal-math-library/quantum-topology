import Canon.NumberTheory.Automorphic.JacquetLanglands.CartanSubgroup
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.CartanSubgroup

open AutomorphicForm
open scoped Quaternion

/-- The quaternion `i ∈ ℍ[ℝ]`, whose square is `-1`. -/
def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

theorem quaternionI_mul_self : quaternionI * quaternionI = -1 := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [quaternionI]

/-- `ℂ ↪ ℍ[ℝ]`, `a + bi ↦ a + b·i`. -/
def complexToQuaternion : ℂ →ₐ[ℝ] ℍ[ℝ] :=
  Complex.liftAux quaternionI quaternionI_mul_self

/-- The regular representation `ℂ →ₐ[ℝ] M₂(ℝ)` on the basis `1, i`. -/
def complexToMatrix : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Algebra.leftMulMatrix Complex.basisOneI

/-- Every quadratic extension of `ℝ` is `ℝ`-isomorphic to `ℂ`: it embeds in the algebraically
closed `ℂ`, and an injection between 2-dimensional `ℝ`-spaces is onto. -/
theorem nonempty_algEquiv_complex (E : Type) [Field E] [Algebra ℝ E]
    (h : Module.finrank ℝ E = 2) : Nonempty (E ≃ₐ[ℝ] ℂ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ h
  let φ : E →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hinj : Function.Injective φ.toLinearMap := (φ : E →+* ℂ).injective
  have hsurj : Function.Surjective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h, Complex.finrank_real_complex])).1 hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

/-- Instance: `S' = {ℂ^×}` for the Hamilton quaternions `M' = ℍ[ℝ]` over `F = ℝ`: one class of
separable quadratic extensions, `ℂ`, embedded in `ℍ[ℝ]` by `i ↦ i` and in `M₂(ℝ)` by the regular
representation.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §15, unnumbered, p.252-253, prose.
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
def hamiltonCartanReps : CartanRepresentatives ℝ ℍ[ℝ] where
  Q := Unit
  E _ := ℂ
  finrank_eq _ := Complex.finrank_real_complex
  prop _ := inferInstance
  embedding _ := complexToQuaternion
  pairwise_not_iso i j hij := (hij (Subsingleton.elim i j)).elim
  exists_iso E' _ _ h _ := ⟨(), nonempty_algEquiv_complex E' h⟩
  embeddingMatrix _ := complexToMatrix

/-- The inner-form representative `ℂ^× ⊆ ℍ[ℝ]^×` is not the trivial group: it contains `i`. -/
theorem quaternionI_mem_innerForm :
    ∃ B ∈ hamiltonCartanReps.innerForm,
      ∃ u : ℍ[ℝ]ˣ, u ∈ B ∧ (u : ℍ[ℝ]) = quaternionI := by
  refine ⟨_, ⟨(), rfl⟩, Units.map complexToQuaternion.toMonoidHom
    ⟨Complex.I, -Complex.I, by simp, by simp⟩, ⟨_, rfl⟩, ?_⟩
  simp [complexToQuaternion]

end NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.CartanSubgroup

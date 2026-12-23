/-
Nondegenerate holomorphic two-forms in a finite basis.
-/
import Canon.Manifold.HolomorphicSymplecticForm
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Nondegeneracy in a basis

* `Manifold.forall_twoForm_eq_zero_iff_det_ne_zero`: a two-form on a finite-dimensional space
  pairs only zero to zero with all vectors exactly when its matrix in a basis is invertible.
* `Manifold.isNondegenerateHolomorphicTwoForm_iff_det`: the criterion for the notion.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Only zero pairs to zero with all vectors exactly when the matrix in a basis is invertible. -/
theorem forall_twoForm_eq_zero_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ E) (s : E [⋀^Fin 2]→L[ℂ] ℂ) :
    (∀ v, (∀ w, s ![v, w] = 0) → v = 0) ↔
      (Matrix.of fun i j => s ![b i, b j]).det ≠ 0 := by
  have hadd : ∀ x y w : E, s ![x + y, w] = s ![x, w] + s ![y, w] := fun x y w => by
    simpa using s.toAlternatingMap.map_vecCons_add ![w] x y
  have hsmul : ∀ (c : ℂ) (x w : E), s ![c • x, w] = c * s ![x, w] := fun c x w => by
    simpa using s.toAlternatingMap.map_vecCons_smul ![w] c x
  have hswap : ∀ x w : E, s ![w, x] = -s ![x, w] := fun x w => by
    have e : (![w, x] : Fin 2 → E) = ![x, w] ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> simp
    rw [e]
    exact s.toAlternatingMap.map_swap _ (by decide)
  let B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun x w => s ![x, w])
    hadd hsmul
    (fun x y z => by rw [hswap _ x, hadd, hswap x, hswap x]; ring)
    (fun c x y => by rw [hswap _ x, hsmul, hswap x]; simp)
  have hB : ∀ i j, B (b i) (b j) = s ![b i, b j] := fun i j => rfl
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨c, hc0, hc⟩
    refine hc0 ?_
    have hv : ∑ j, c j • b j = 0 := by
      refine h _ fun w => ?_
      rw [hswap]
      have : ∀ i, B (b i) (∑ j, c j • b j) = 0 := fun i => by
        have := congrFun hc i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        simp only [map_sum, map_smul, hB, smul_eq_mul]
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hw : B.flip (∑ j, c j • b j) = 0 := b.ext this
      exact neg_eq_zero.2 (LinearMap.congr_fun hw w)
    exact funext fun j => (Fintype.linearIndependent_iff.1 b.linearIndependent c hv j)
  · intro h v hv
    by_contra hv0
    refine h ⟨fun j => b.repr v j, fun e => hv0 (b.repr.injective ?_), funext fun i => ?_⟩
    · ext j; simpa using congrFun e j
    · have hi : B (b i) v = 0 := neg_eq_zero.1 ((hswap (b i) v).symm.trans (hv (b i)))
      rw [← b.sum_repr v] at hi
      simp only [map_sum, map_smul, hB, smul_eq_mul] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- On a manifold of finite dimension the nondegenerate holomorphic two-forms are the holomorphic
ones with invertible matrices at every point. -/
theorem isNondegenerateHolomorphicTwoForm_iff_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ E) (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ) :
    IsNondegenerateHolomorphicTwoForm σ ↔
      (∀ x₀ : X, ContDiffOn ℂ ω (twoFormInChart x₀ σ) (extChartAt 𝓘(ℂ, E) x₀).target) ∧
        ∀ x : X, (Matrix.of fun i j =>
          (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x) ![b i, b j]).det ≠ 0 :=
  and_congr_right fun _ => forall_congr' fun _ => forall_twoForm_eq_zero_iff_det_ne_zero b _

end Manifold

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discs across a curve of zeros

A map of space that puts the vertical axis on the zeros of a submersion to the plane sends small
horizontal discs injectively by it.

## Main results

* `Canon.Manifold.exists_injOn_horizontal`.
-/

noncomputable section

open Set Metric Module Function
open scoped ContDiff Topology

namespace Canon.Manifold

/-- The horizontal plane in space. -/
def horizontal : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 0, x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

theorem horizontal_apply (x : EuclideanSpace ℝ (Fin 2)) : horizontal x = !₂[x 0, x 1, 0] := rfl

/-- A map of space that puts the vertical axis on the zeros of a submersion sends small
horizontal discs injectively by it. -/
theorem exists_injOn_horizontal {F : EuclideanSpace ℝ (Fin 3) → ℂ}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hψ : ContDiff ℝ ∞ ψ)
    (hA : Surjective (fderiv ℝ ψ 0)) (hF : ContDiffAt ℝ ∞ F (ψ 0))
    (hG : Surjective (fderiv ℝ F (ψ 0)))
    (haxis : ∀ z : ℝ, F (ψ (z • EuclideanSpace.single 2 1)) = 0) :
    ∃ ε, 0 < ε ∧ InjOn (fun x ↦ F (ψ (horizontal x))) (closedBall 0 ε) := by
  set A := fderiv ℝ ψ 0
  set G := fderiv ℝ F (ψ 0)
  have hfg : HasFDerivAt (F ∘ ψ) (G.comp A) 0 :=
    (hF.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hψ.differentiable (by simp) 0).hasFDerivAt
  have hker : G (A (EuclideanSpace.single 2 1)) = 0 :=
    (hfg.hasLineDerivAt (EuclideanSpace.single 2 1)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (.of_forall fun z ↦ by simp [haxis]))
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (G.comp A).comp horizontal
  have hsurj : Surjective L := fun w ↦ by
    obtain ⟨a, rfl⟩ := hG w
    obtain ⟨u, rfl⟩ := hA a
    refine ⟨!₂[u 0, u 1], ?_⟩
    have e : u = horizontal !₂[u 0, u 1] + u 2 • EuclideanSpace.single 2 1 := by
      ext i; fin_cases i <;> simp [horizontal_apply]
    conv_rhs => rw [e, map_add, map_smul, map_add, map_smul, hker, smul_zero, add_zero]
    rfl
  have hinj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp [Complex.finrank_real_complex])).2 hsurj
  set e := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt ((F ∘ ψ) ∘ horizontal) L 0 := by
    refine HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) ?_ horizontal.hasFDerivAt
    rw [map_zero]
    exact hfg
  have hsm : ContDiffAt ℝ ∞ (fun x ↦ F (ψ (horizontal x))) 0 := by
    have h := hψ.comp horizontal.contDiff
    refine ContDiffAt.comp (g := F) 0 ?_ h.contDiffAt
    simpa using hF
  have hstrict : HasStrictFDerivAt (fun x ↦ F (ψ (horizontal x)))
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) 0 :=
    (hsm.hasStrictFDerivAt (by simp)).congr_fderiv
      (hd.fderiv.trans (ContinuousLinearMap.ext fun _ ↦ rfl))
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source)
  exact ⟨ε, hε, (hstrict.toOpenPartialHomeomorph _).injOn.mono hball⟩

end Canon.Manifold

end

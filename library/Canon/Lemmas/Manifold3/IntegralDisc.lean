/-
Discs tangent to a field of planes everywhere.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic

/-!
# Integral discs of a one-form

If an immersion of the plane pulls a smooth one-form `α` on a three-manifold back to zero near a
point, then `α ∧ dα` vanishes at the image of that point: the half of the theorem of Frobenius
that keeps contact structures from having integral surfaces.
-/

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace Manifold3.IntegralDisc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- An immersed disc on which `α` restricts to zero passes only through points with
`α ∧ dα = 0`. -/
theorem wedge_eq_zero_of_tangent {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 3) α) {F : ℂ → M} (hF : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ F)
    {z₀ : ℂ} (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z₀))
    (hker : ∀ᶠ z in 𝓝 z₀, ∀ a : ℂ,
      α (F z) (fun _ => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z a) = 0) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α)
      (F z₀) = 0 := by
  let β : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℂ) (𝓡 3) F α
  have hβ : β =ᶠ[𝓝 z₀] fun _ => 0 := hker.mono fun z hz => by
    ext v
    rw [show v = fun _ => v 0 by funext i; rw [Subsingleton.elim i 0]]
    exact hz (v 0)
  have hd : ∀ a b : ℂ, Manifold.extDeriv (𝓡 3) α (F z₀)
      ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z₀ a, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z₀ b] = 0 := fun a b => by
    have h1 := congrFun (Manifold.extDeriv_pullback (I := 𝓘(ℝ, ℂ)) hα hF) z₀
    have h2 : Manifold.extDeriv 𝓘(ℝ, ℂ) (M := ℂ) β z₀ = 0 := by
      refine (congrFun (Manifold.extDeriv_self β) z₀).trans ?_
      refine (Filter.EventuallyEq.extDeriv_eq hβ).trans ?_
      simp [_root_.extDeriv]
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      rfl
    have h3 := congrArg (fun η => η ![a, b]) (h1.symm.trans h2)
    refine Eq.trans ?_ h3
    show _ = Manifold.extDeriv (𝓡 3) α (F z₀) _
    congr 1
    funext i
    fin_cases i <;> rfl
  let W : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) (F z₀)
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z₀
  have hW : ∀ w, W ![D 1, D Complex.I, w] = 0 := fun w => by
    refine (Manifold.wedgeOne_apply_two _ α (Manifold.extDeriv (𝓡 3) α) (F z₀) (D 1)
      (D Complex.I) w).trans ?_
    have h0 : ∀ a : ℂ, α (F z₀) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) F z₀ a] = 0 := fun a =>
      (congrArg (α (F z₀)) (funext fun i => by fin_cases i; rfl)).trans (hker.self_of_nhds a)
    simp only [ContinuousLinearMap.mul_apply']
    erw [h0 1, h0 Complex.I, hd 1 Complex.I]
    simp
  have hli : LinearIndependent ℝ ![D 1, D Complex.I] := by
    have h := Complex.basisOneI.linearIndependent.map' D.toLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    rwa [Complex.coe_basisOneI, show D.toLinearMap ∘ ![1, Complex.I] = ![D 1, D Complex.I] by
      funext i; fin_cases i <;> rfl] at h
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank hli (by simp)
  have h3 : LinearIndependent ℝ ![D 1, D Complex.I, w] := by
    rwa [show Fin.snoc ![D 1, D Complex.I] w = ![D 1, D Complex.I, w] by
      funext i; fin_cases i <;> rfl] at hw
  let e := basisOfLinearIndependentOfCardEqFinrank h3 (by simp)
  have h := W.toAlternatingMap.eq_smul_basis_det e
  show W = 0
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [h, coe_basisOfLinearIndependentOfCardEqFinrank]
  simp [hW]

end Manifold3.IntegralDisc

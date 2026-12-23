import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ConstantFamilyIntegral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.Relation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Deformations with constant critical parameters and values

After rotating the circles and stopping outside the unit interval by a smooth step, a deformation
that keeps the critical parameters and the values there is a family with one critical mesh and
constant values, so it keeps the integral.

## Main results

* `Canon.Kontsevich.hasIntegral_of_criticalPoints_const`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ}

/-- A deformation through Morse curves that keeps the critical parameters and the critical values
keeps the integral. -/
theorem hasIntegral_of_criticalPoints_const
    (H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (hs : ∀ i, ContDiff ℝ ∞ (uncurry (H i)))
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => H i u)
    (hq : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      deriv (height ∘ H i u) s = 0 ↔ deriv (height ∘ H i 0) s = 0)
    (hv : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      deriv (height ∘ H i 0) s = 0 → height (H i u s) = height (H i 0 s))
    (Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) (hZ : HasIntegral (fun i => H i 0) Z) :
    HasIntegral (fun i => H i 1) Z := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨ψ, M, hM₀⟩ := exists_isCriticalMesh_reparam (hM 0 h0)
  set G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u => reparamCurves ψ fun i => H i (Real.smoothTransition u)
  have hsm : ∀ (u : ℝ) i, ContDiff ℝ ∞ (H i u) := fun u i =>
    (hs i).comp (contDiff_const.prodMk contDiff_id)
  have hpd : ∀ (u : ℝ) i s, deriv (height ∘ reparamCurves ψ (fun i => H i u) i) s =
      deriv (height ∘ H i u) ((ψ i).toFun s) * deriv (ψ i).toFun s := fun u i s =>
    deriv_comp s (show DifferentiableAt ℝ (height ∘ H i u) _ from
      (contDiff_euclidean.1 (hsm u i) 2).differentiable (by simp) _) ((ψ i).differentiable s)
  have hcrit : ∀ q : M.Arc, deriv (height ∘ H q.1 0) ((ψ q.1).toFun (M.start q)) = 0 := fun q => by
    have h := (hM₀.critical q.1 (M.start q)
      ⟨M.zero_le_start q, (M.start_lt_stop q).le.trans (M.stop_le_one q)⟩).2 ⟨_, rfl⟩
    rw [hpd, mul_eq_zero] at h
    exact h.resolve_right ((ψ q.1).deriv_pos _).ne'
  have hG : IsConstantFamily M G := by
    refine ⟨fun i => ?_, fun u => ⟨(deformation_reparam (hM _ (hI u)) ψ).right, fun i s hs' => ?_⟩,
      fun u q => ?_⟩
    · exact (hs i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((ψ i).smooth.comp contDiff_snd))
    · rw [← hM₀.critical i s hs', hpd, hpd, mul_eq_zero, mul_eq_zero, hq i _ (hI u)]
    · exact (hv q.1 _ (hI u) _ (hcrit q)).trans
        (hv q.1 _ (hI 0) _ (hcrit q)).symm
  have hZ₀ : HasIntegral (G 0) Z := by
    simpa [G, Real.smoothTransition.zero] using
      hZ.reparamCurves (φ := ψ) (hsm 0) (hM 0 h0).periodic
  obtain ⟨Z', hZ'⟩ := (hM 1 h1).exists_hasIntegral
  have hZ₁ : HasIntegral (G 1) Z' := by
    simpa [G, Real.smoothTransition.one] using
      hZ'.reparamCurves (φ := ψ) (hsm 1) (hM 1 h1).periodic
  rwa [(hG.hasIntegral hZ₀).unique hZ₁]

end Canon.Kontsevich

/-
The number of a shape along two solid tori.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedForm
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ShapeTransfer
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.CoreForm

/-!
# The number of a shape along two solid tori

An antisymmetric form shaped along each of two solid tori over the other is shaped along the two.
The number of such a shape is the period of the form along the first core on the second core.

## Main results

* `Knot.Tube.deriv_eq_tubeDeriv`, `Knot.Tube.mfderiv_core`.
* `Knot.Tube.exists_isPairShaped`: from two shapes along single solid tori.
* `Manifold.SplitPropagator.loopIntegral_coreForm_of_isPairShaped`: the number is the period.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Tube L} {i j : Fin n} {ρ k k' : ℝ}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The differential of a solid torus, with the vector space as model. -/
theorem deriv_eq_tubeDeriv (T : Tube L) (i : Fin n) (q : ℝ × ℂ) :
    T.deriv i q = tubeDeriv (T i) q := by
  rw [deriv, tubeDeriv, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- The velocity of a component is that of the core of its solid torus. -/
theorem mfderiv_core (T : Tube L) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 3) (L i) t (1 : ℝ) = T.deriv i (t, 0) (1, 0) := by
  have hg : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun s : ℝ => (s, (0 : ℂ))) t _ :=
    (hasMFDerivAt_id (I := 𝓘(ℝ)) t).prodMk (hasMFDerivAt_const (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) t)
  have h := (((T.contMDiff i).mdifferentiableAt (x := (t, 0)) (by simp)).hasMFDerivAt.comp t
    hg).mfderiv
  rw [show (T i ∘ fun s : ℝ => (s, (0 : ℂ))) = (L i : ℝ → M) from funext fun s => T.core i s] at h
  rw [h]
  rfl

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Shaped along each over the other, shaped along the two.** -/
theorem exists_isPairShaped {Y Y' : Set M}
    {ψ ψ' : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hs : pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap η = -η) (hρ : 0 < ρ)
    (hi : T.IsTubeShaped i ρ Y η ψ) (hj : T.IsTubeShaped j ρ Y' η ψ')
    (hjY : T j '' (univ ×ˢ ball 0 ρ) ⊆ Y) (hiY : T i '' (univ ×ˢ ball 0 ρ) ⊆ Y') :
    ∃ k, T.IsPairShaped i j ρ η k := by
  set c := 2 * Real.pi * ψ' (T i (0, 0)) ![T.deriv i (0, 0) (1, 0)]
  refine ⟨c, IsPairShaped.of_isTubeShaped hs hi hj hjY hiY fun q hq u => ?_⟩
  have hy : T j q ∈ Y := hjY ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩, rfl⟩
  have hx : T i (0, 0) ∈ Y' := hiY ⟨(0, 0), ⟨mem_univ _, mem_ball_self hρ⟩, rfl⟩
  have e1 := hi 0 0 (by simpa using hρ) (T j q) hy ((1, 0), 0) (0, T.deriv j q u)
  have e2 := hj q.1 q.2 hq (T i (0, 0)) hx (0, T.deriv i (0, 0) (1, 0)) (u, 0)
  have e3 := congrArg (fun Z => Z (T j q, T i (0, 0))
    ![((0 : EuclideanSpace ℝ (Fin 3)), T.deriv i (0, 0) (1, 0)), (T.deriv j q u, 0)]) hs
  simp only [map_zero, Prod.fst_zero] at e1 e2
  rw [show η (T i (0, 0), T j q) ![((0 : EuclideanSpace ℝ (Fin 3)),
      (0 : EuclideanSpace ℝ (Fin 3))), (0, T.deriv j q u)] = 0 from
    ContinuousMultilinearMap.map_coord_zero _ 0 rfl] at e1
  rw [show η (T j (0, 0), T i (0, 0)) ![((0 : EuclideanSpace ℝ (Fin 3)),
      T.deriv i (0, 0) (1, 0)), (0, (0 : EuclideanSpace ℝ (Fin 3)))] = 0 from
    ContinuousMultilinearMap.map_coord_zero _ 1 rfl] at e2
  have e4 := ((congrArg (η (T i (0, 0), T j q)) (show
      ![(T.deriv i (0, 0) (1, 0), (0 : EuclideanSpace ℝ (Fin 3))), (0, T.deriv j q u)] = _ from
      funext fun l => ?_)).trans
    ((pullback_swap_apply η _ _).symm.trans e3)).trans (congrArg (fun r : ℝ => -r) e2)
  swap
  · fin_cases l <;> rfl
  have e5 := e1.symm.trans e4
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  simp only [zero_div, zero_mul, one_div, zero_sub, sub_zero, add_zero, neg_neg] at e5
  show ψ (T j q) ![T.deriv j q u] = c / (2 * Real.pi) * u.1
  rw [show c / (2 * Real.pi) * u.1 = 2 * Real.pi *
    (u.1 / (2 * Real.pi) * ψ' (T i (0, 0)) ![T.deriv i (0, 0) (1, 0)]) by
      simp only [c]; field_simp, ← e5, mul_inv_cancel_left₀ hπ]

end Knot.Tube

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {i j : Fin n}
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃}
  {N : Set (M × M)} {ρ k : ℝ}

/-- **The number is the period along the second core** of the integral along the first. -/
theorem loopIntegral_coreForm_of_isPairShaped (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ l (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T l (θ, w) ∉ e '' closedBall 0 (r / 2))
    (hij : i ≠ j) (hρ : 0 < ρ) (hs : T.IsPairShaped i j ρ (S + β) k) :
    loopIntegral (L j) (coreForm (S + β) (L i)) = k := by
  have he : ∀ t, L j t ≠ e 0 := fun t ht => hfar j t 0 (by simp)
    ⟨0, mem_closedBall_self (by linarith [h.standard.2.1]), ((T.core j t).trans ht).symm⟩
  have hval : ∀ t : ℝ, coreForm (S + β) (L i) (L j t) ![mfderiv 𝓘(ℝ) (𝓡 3) (L j) t (1 : ℝ)] =
      k / (2 * Real.pi) := fun t => by
    rw [← coreIntegral_eq_coreForm (T := T) (he t), T.mfderiv_core j t, ← T.core j t]
    refine (coreIntegral_apply_of_isPairShaped h (hfar i) hs hρ (q := (t, 0)) (by simpa using hρ)
      (fun ⟨s, hs'⟩ => hij (T.injective ((T.core i s).trans hs')).1) ?_ (1, 0)).trans (mul_one _)
    exact fun hc => he t ((T.core j t).symm.trans hc)
  refine (intervalIntegral.integral_congr fun t _ => hval t).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

end Manifold.SplitPropagator

end

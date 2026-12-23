/-
The linearised Seiberg-Witten equations on pairs of variations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules

/-!
# Complex structures on pairs of variations

On pairs of variations of connections and spinors there is a complex structure that exchanges the
two variations in one part of the three-manifold. In the other part it multiplies them from the
right by unit fields. If the linearised Seiberg-Witten equations for the two variations agree in the
first part, then the equations on pairs are complex linear there. In general they are complex linear
up to terms of order zero.

## Main definition

* `SeibergWitten.VortexSurface.exchangeDefect`: these terms.

## Main result

* `SeibergWitten.VortexSurface.pathHessian_add_turn`: **the equations on pairs.**
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

private theorem turnPair_add (v n : Fin 3 → ℝ) (V W : SpinorPair) :
    turnPair v n (V + W) = turnPair v n V + turnPair v n W :=
  pair_ext (add_mul _ _ _) (add_mul _ _ _)

private theorem turnPair_smul (v n : Fin 3 → ℝ) (c : ℝ) (V : SpinorPair) :
    turnPair v n (c • V) = c • turnPair v n V :=
  pair_ext (smul_mul_assoc _ _ _) (smul_mul_assoc _ _ _)

/-- Multiplication from the right by unit vectors is a complex structure. -/
theorem turnPair_turnPair {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (V : SpinorPair) : turnPair v n (turnPair v n V) = -V := by
  refine pair_ext ?_ ?_
  · change V.fst * imQ v * imQ v = -V.fst
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hv, mul_neg_one]
  · change V.snd * imQ n * imQ n = -V.snd
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]

private theorem pathSymbol_turnPair (s : ℝ) (q : ℍ[ℝ]) (v n : Fin 3 → ℝ) (V : SpinorPair) :
    pathSymbol s q (turnPair v n V) = turnPair v n (pathSymbol s q V) :=
  pair_ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The terms of order zero by which the equations on the pair of the variations `V` and `W` are not
complex linear. The complex structure exchanges these variations where `c` is one, and it multiplies
them by unit fields where `d` is one. -/
def exchangeDefect (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (c d : Y → ℝ) (s : ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) (V W : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  let J := turnPair (v t y) (direction he u y)
  (2 * d y ^ 2) • antilinearTerm he u v s A φ V t y -
    (2 * c y * d y) • J (antilinearTerm he u v s A φ W t y) +
      pathSymbol s (c y • pathGradient e (fun _ => d) t y - d y • pathGradient e (fun _ => c) t y)
        (J (W t y))

/-- The complex structure on variations is differentiable. -/
theorem mdifferentiableAt_turnPair
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    {V : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y =>
        turnPair (v p.1 p.2) (direction he u p.2) (V p.1 p.2)) (t, y) := by
  have hv2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => imQ (v p.1 p.2))
      (t, y) := (imQCLM.contMDiff.comp hv).mdifferentiable (by simp) _
  have hn2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (direction he u p.2)) (t, y) :=
    ((imQCLM.contMDiff.comp (contMDiff_direction he u hu hu0)).comp
      contMDiff_snd).mdifferentiable (by simp) _
  have h1 := ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV).mul hv2
  have h2 := ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV).mul hn2
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
    ℍ[ℝ]).symm.differentiableAt.comp_mdifferentiableAt (h1.prodMk_space h2)

/-- **The equations on pairs** are complex linear up to terms of order zero. -/
theorem pathHessian_add_turn
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    {c d : Y → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) (hd : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ d)
    (hcd : ∀ y, c y ^ 2 + d y ^ 2 = 1) (A φ : ℝ → Y → ℍ[ℝ]) {V W : ℝ → Y → SpinorPair} (s : ℝ)
    {t : ℝ} {y : Y} (hv1 : d y ≠ 0 → v t y ⬝ᵥ v t y = 1)
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => W p.1 p.2)
      (t, y)) :
    let J (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) := turnPair (v t y) (direction he u y) (V t y)
    pathHessian he u s A φ V t y +
        (d y • J (pathHessian he u s A φ fun t y => d y • J V t y - c y • W t y) t y -
          c y • pathHessian he u s A φ (fun t y => c y • V t y - d y • J W t y) t y) =
      exchangeDefect he u v c d s A φ V W t y := by
  intro J
  have hJ {V : ℝ → Y → SpinorPair} (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => V p.1 p.2) (t, y)) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
        𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => J V p.1 p.2) (t, y) :=
    mdifferentiableAt_turnPair hu hu0 hv hV
  have hf {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.2) (t, y) :=
    (hf.comp contMDiff_snd).mdifferentiable (by simp) _
  have hS (q q' : ℍ[ℝ]) (a b : ℝ) (V : SpinorPair) : pathSymbol s (a • q - b • q') V =
      a • pathSymbol s q V - b • pathSymbol s q' V := by
    simp only [← symbolBilin_apply, map_sub, map_smul, sub_apply, smul_apply]
  -- the gradients
  have h1 : c y • pathGradient e (fun _ => c) t y + d y • pathGradient e (fun _ => d) t y = 0 := by
    have h2 {f : Y → ℝ} (h : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
        pathGradient e (fun _ y => f y ^ 2) t y = (2 * f y) • pathGradient e (fun _ => f) t y :=
      pathGradient_eq_smul fun w => by
        refine (pathDeriv_comp (e := e) (f := fun _ => f) (g := fun x : ℝ => x ^ 2) (hf h)
          (differentiableAt_pow 2) w).trans ?_
        rw [fderiv_eq_smul_deriv]
        simp [mul_comm]
    have h3 := pathGradient_add (e := e) (f := fun _ y => c y ^ 2) (g := fun _ y => d y ^ 2)
      ((hf hc).pow 2) ((hf hd).pow 2)
    have h4 : pathGradient e (fun _ _ => (1 : ℝ)) t y = 0 := by
      simp [pathGradient, pathDeriv_const]
    simp only [hcd] at h3
    rw [h2 hc, h2 hd, h4, mul_smul, mul_smul, ← smul_add] at h3
    exact (smul_eq_zero_iff_right two_ne_zero).1 h3.symm
  have h2 (V : SpinorPair) : c y • pathSymbol s (pathGradient e (fun _ => c) t y) V +
      d y • pathSymbol s (pathGradient e (fun _ => d) t y) V = 0 := by
    have h3 := congrArg (symbolBilin s · V) h1
    simpa only [map_add, map_smul, add_apply, smul_apply, symbolBilin_apply, map_zero,
      zero_apply] using h3
  have hσ (q : ℍ[ℝ]) (V : SpinorPair) : pathSymbol s q (turnPair (v t y) (direction he u y) V) =
    turnPair (v t y) (direction he u y) (pathSymbol s q V) := pathSymbol_turnPair _ _ _ _ _
  have hJ2 (h0 : d y ≠ 0) (V : SpinorPair) :
      turnPair (v t y) (direction he u y) (turnPair (v t y) (direction he u y) V) = -V :=
    turnPair_turnPair (hv1 h0) (dotProduct_direction_self he u (hu0 y)) V
  have hJ3 (V : SpinorPair) : turnPair (v t y) (direction he u y) (-V) =
      -turnPair (v t y) (direction he u y) V := by
    simpa only [neg_one_smul] using turnPair_smul (v t y) (direction he u y) (-1) V
  have e1 : pathHessian he u s A φ (fun t y => d y • J V t y - c y • W t y) t y =
      (d y • pathHessian he u s A φ (J V) t y +
        pathSymbol s (pathGradient e (fun _ => d) t y) (J V t y)) -
      (c y • pathHessian he u s A φ W t y +
        pathSymbol s (pathGradient e (fun _ => c) t y) (W t y)) := by
    rw [← pathHessian_smul (f := fun _ => d) (hf hd) (hJ hV),
      ← pathHessian_smul (f := fun _ => c) (hf hc) hW]
    exact pathHessian_sub ((hf hd).smul (hJ hV)) ((hf hc).smul hW)
  have e2 : pathHessian he u s A φ (fun t y => c y • V t y - d y • J W t y) t y =
      (c y • pathHessian he u s A φ V t y +
        pathSymbol s (pathGradient e (fun _ => c) t y) (V t y)) -
      (d y • pathHessian he u s A φ (J W) t y +
        pathSymbol s (pathGradient e (fun _ => d) t y) (J W t y)) := by
    rw [← pathHessian_smul (f := fun _ => c) (hf hc) hV,
      ← pathHessian_smul (f := fun _ => d) (hf hd) (hJ hW)]
    exact pathHessian_sub ((hf hc).smul hV) ((hf hd).smul (hJ hW))
  rw [e2, exchangeDefect, hS]
  simp only [J] at e1 ⊢
  rw [e1]
  simp only [sub_eq_add_neg, ← neg_smul, neg_add, turnPair_add, turnPair_smul, hσ, hJ3,
    antilinearTerm]
  have h3 := hcd y
  by_cases h0 : d y = 0
  · have h4 := h2 (V t y)
    simp only [h0] at h3 h4 ⊢
    linear_combination (norm := module) -(h3 • pathHessian he u s A φ V t y) - h4
  · simp only [hJ2 h0]
    linear_combination (norm := module) -(h3 • pathHessian he u s A φ V t y) - h2 (V t y)

end SeibergWitten.VortexSurface

/-
The linearised Seiberg-Witten equations of two lines and the complex structure on pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients

/-!
# Two lines of monopoles and the complex structure on pairs

Two lines of connections and spinors have linearised equations on pairs of variations. The complex
structure on pairs exchanges the two variations where its angle is zero. Where the angle is right,
it multiplies them by unit fields from the right, one for each line. The equations commute with it
up to terms of order zero. Their size depends on the antilinear parts of the equations, on the
derivative of the angle, and on the distance of the two lines where the variations are exchanged.

## Main definition

* `SeibergWitten.VortexSurface.fieldTurn`: the complex structure on pairs of variations.

## Main result

* `SeibergWitten.VortexSurface.norm_pathHessian_fieldTurn_sub_le`: the terms of order zero.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The complex structure on pairs of variations with the angle `ψ`, for the unit fields `v` and
`v₀`. Its square is `-1` only where the two fields agree or the sine or cosine of the angle is zero:
elsewhere `sin ψ * cos ψ` times their difference comes in. -/
def fieldTurn (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v v₀ : ℝ → Y → Fin 3 → ℝ) (ψ : ℝ → Y → ℝ)
    (V : (ℝ → Y → SpinorPair) × (ℝ → Y → SpinorPair)) :
    (ℝ → Y → SpinorPair) × (ℝ → Y → SpinorPair) :=
  (fun t y => Real.sin (ψ t y) • turnPair (v t y) (direction he u y) (V.1 t y) -
      Real.cos (ψ t y) • V.2 t y,
    fun t y => Real.cos (ψ t y) • V.1 t y -
      Real.sin (ψ t y) • turnPair (v₀ t y) (direction he u y) (V.2 t y))

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v v₀ : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v₀ p.1 p.2)
  {A φ A₀ φ₀ : ℝ → Y → ℍ[ℝ]} {ψ : ℝ → Y → ℝ} {s t G b δ : ℝ} {y : Y} (hv1 : v t y ⬝ᵥ v t y = 1)
  (hv₀1 : v₀ t y ⬝ᵥ v₀ t y = 1) (hs : s = 1 ∨ s = -1)
  (hψ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => ψ p.1 p.2) (t, y))
  (hG : ‖pathGradient e ψ t y‖ ≤ G) (hb : 0 ≤ b) (hδ : 0 ≤ δ)

include hu hu0 hv hψ

omit hψ in
private theorem mdifferentiableAt_turnPair {V : ℝ → Y → SpinorPair}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
        (fun p : ℝ × Y => turnPair (v p.1 p.2) (direction he u p.2) (V p.1 p.2)) (t, y) := by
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

include hv1 hs hG hb hδ

/-- The first equation. -/
private theorem norm_pathHessian_sub_le {V V' : ℝ → Y → SpinorPair}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hV' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V' p.1 p.2)
      (t, y))
    (hVb : ‖antilinearTerm he u v s A φ V t y‖ ≤ b * ‖V t y‖)
    (h : Real.cos (ψ t y) ≠ 0 → ‖φ₀ t y - φ t y‖ + ‖A₀ t y - A t y‖ ≤ δ) :
    ‖pathHessian he u s A φ (fun t y => Real.sin (ψ t y) • turnPair (v t y) (direction he u y)
        (V t y)) t y - pathHessian he u s A φ (fun t y => Real.cos (ψ t y) • V' t y) t y -
      (Real.sin (ψ t y) • turnPair (v t y) (direction he u y) (pathHessian he u s A φ V t y) -
        Real.cos (ψ t y) • pathHessian he u s A₀ φ₀ V' t y)‖ ≤
      (2 * b + G + δ) * (‖V t y‖ + ‖V' t y‖) := by
  have hn1 := dotProduct_direction_self he u (hu0 y)
  obtain ⟨J, hJ⟩ : ∃ J : (ℝ → Y → SpinorPair) → ℝ → Y → SpinorPair,
      J = fun V t y => turnPair (v t y) (direction he u y) (V t y) := ⟨_, rfl⟩
  have hJV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => J V p.1 p.2) (t, y) := hJ ▸ mdifferentiableAt_turnPair hu hu0 hv hV
  have hc {f : ℝ → ℝ} (hf : Differentiable ℝ f) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => f (ψ p.1 p.2)) (t, y) ∧
        pathGradient e (fun t y => f (ψ t y)) t y = deriv f (ψ t y) • pathGradient e ψ t y := by
    refine ⟨(hf _).comp_mdifferentiableAt hψ, pathGradient_eq_smul fun k => ?_⟩
    rw [pathDeriv_comp hψ (hf _), fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  have hS (c : ℝ) (q : ℍ[ℝ]) (V : SpinorPair) :
      pathSymbol s (c • q) V = c • pathSymbol s q V := by
    rw [← symbolBilin_apply, ← symbolBilin_apply, map_smul, smul_apply]
  obtain ⟨s1, s2⟩ := hc Real.differentiable_sin
  obtain ⟨c1, c2⟩ := hc Real.differentiable_cos
  rw [Real.deriv_sin] at s2
  rw [Real.deriv_cos] at c2
  -- the antilinear part
  have e1 : ‖pathHessian he u s A φ (J V) t y - J (pathHessian he u s A φ V) t y‖ ≤
      2 * (b * ‖V t y‖) := by
    have h1 (x y' : SpinorPair) : turnPair (v t y) (direction he u y)
        (x - turnPair (v t y) (direction he u y) y') =
          turnPair (v t y) (direction he u y) x + y' := by
      refine pair_ext ?_ ?_
      · change (x.fst - y'.fst * imQ _) * imQ _ = x.fst * imQ _ + y'.fst
        rw [sub_mul, mul_assoc, imQ_mul_self_of_dotProduct_self hv1, mul_neg_one, sub_neg_eq_add]
      · change (x.snd - y'.snd * imQ _) * imQ _ = x.snd * imQ _ + y'.snd
        rw [sub_mul, mul_assoc, imQ_mul_self_of_dotProduct_self hn1, mul_neg_one, sub_neg_eq_add]
    rw [← norm_turnPair hv1 hn1, hJ, h1]
    rw [antilinearTerm, norm_smul, Real.norm_of_nonneg one_half_pos.le] at hVb
    rw [add_comm]
    linarith
  -- the other terms
  have e2 : ‖Real.cos (ψ t y) • fieldTerm s (direction he u y) (A₀ t y - A t y) (φ₀ t y - φ t y)
      (V' t y)‖ ≤ δ * ‖V' t y‖ := by
    by_cases h0 : Real.cos (ψ t y) = 0
    · rw [h0, zero_smul, norm_zero]
      positivity
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
        ((norm_fieldTerm_le hs hn1 _ _ _).trans
          (mul_le_mul_of_nonneg_right (h h0) (norm_nonneg _)))
  have hσ (W : SpinorPair) : ‖pathSymbol s (pathGradient e ψ t y) W‖ ≤ G * ‖W‖ := by
    rw [norm_pathSymbol hs]
    exact mul_le_mul_of_nonneg_right hG (norm_nonneg _)
  have e3 : pathHessian he u s A φ (fun t y => Real.sin (ψ t y) • J V t y) t y -
      pathHessian he u s A φ (fun t y => Real.cos (ψ t y) • V' t y) t y -
        (Real.sin (ψ t y) • J (pathHessian he u s A φ V) t y -
          Real.cos (ψ t y) • pathHessian he u s A₀ φ₀ V' t y) =
      Real.sin (ψ t y) • (pathHessian he u s A φ (J V) t y - J (pathHessian he u s A φ V) t y) +
        Real.cos (ψ t y) • pathSymbol s (pathGradient e ψ t y) (J V t y) +
        (Real.sin (ψ t y) • pathSymbol s (pathGradient e ψ t y) (V' t y) +
          Real.cos (ψ t y) • fieldTerm s (direction he u y) (A₀ t y - A t y) (φ₀ t y - φ t y)
            (V' t y)) := by
    rw [pathHessian_smul s1 hJV, pathHessian_smul c1 hV', s2, c2, hS, hS,
      pathHessian_eq_add A φ A₀ φ₀]
    module
  have hle {c : ℝ} {W : SpinorPair} {x : ℝ} (hc : |c| ≤ 1) (hW : ‖W‖ ≤ x) : ‖c • W‖ ≤ x := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hW
  have hJn : ‖J V t y‖ = ‖V t y‖ := by
    rw [hJ]
    exact norm_turnPair hv1 hn1 _
  rw [hJ] at e3 e1 hJn
  rw [e3]
  refine (norm_add_le_of_le (norm_add_le_of_le (hle (Real.abs_sin_le_one _) e1)
    (hle (Real.abs_cos_le_one _) (hσ _))) (norm_add_le_of_le (hle (Real.abs_sin_le_one _) (hσ _))
      e2)).trans ?_
  rw [hJn]
  nlinarith [mul_nonneg hb (norm_nonneg (V' t y)), mul_nonneg hδ (norm_nonneg (V t y))]

include hv₀ hv₀1

/-- **The linearised equations of two lines and the complex structure on pairs**: they commute up to
terms of order zero. -/
theorem norm_pathHessian_fieldTurn_sub_le {V : (ℝ → Y → SpinorPair) × (ℝ → Y → SpinorPair)}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V.1 p.1 p.2)
      (t, y))
    (hV₀ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V.2 p.1 p.2)
      (t, y))
    (hVb : ‖antilinearTerm he u v s A φ V.1 t y‖ ≤ b * ‖V.1 t y‖)
    (hVb₀ : ‖antilinearTerm he u v₀ s A₀ φ₀ V.2 t y‖ ≤ b * ‖V.2 t y‖)
    (h : Real.cos (ψ t y) ≠ 0 → ‖φ₀ t y - φ t y‖ + ‖A₀ t y - A t y‖ ≤ δ) :
    let W := fieldTurn he u v v₀ ψ V
    let X := fieldTurn he u v v₀ ψ (pathHessian he u s A φ V.1, pathHessian he u s A₀ φ₀ V.2)
    ‖pathHessian he u s A φ W.1 t y - X.1 t y‖ ≤ (2 * b + G + δ) * (‖V.1 t y‖ + ‖V.2 t y‖) ∧
      ‖pathHessian he u s A₀ φ₀ W.2 t y - X.2 t y‖ ≤
        (2 * b + G + δ) * (‖V.1 t y‖ + ‖V.2 t y‖) := by
  intro W X
  have s1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => Real.sin (ψ p.1 p.2)) (t, y) :=
    Real.differentiable_sin.differentiableAt.comp_mdifferentiableAt hψ
  have c1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => Real.cos (ψ p.1 p.2)) (t, y) :=
    Real.differentiable_cos.differentiableAt.comp_mdifferentiableAt hψ
  have k1 := norm_pathHessian_sub_le hu hu0 hv hv1 hs hψ hG hb hδ hV hV₀ hVb h
  have k2 := norm_pathHessian_sub_le hu hu0 hv₀ hv₀1 hs hψ hG hb hδ hV₀ hV hVb₀
    fun h0 => by rw [norm_sub_rev, norm_sub_rev (A t y)]; exact h h0
  rw [← pathHessian_sub (s1.smul (mdifferentiableAt_turnPair hu hu0 hv hV)) (c1.smul hV₀)] at k1
  refine ⟨k1, ?_⟩
  change ‖pathHessian he u s A₀ φ₀ (fun t y => Real.cos (ψ t y) • V.1 t y - Real.sin (ψ t y) •
    turnPair (v₀ t y) (direction he u y) (V.2 t y)) t y - (_ - _)‖ ≤ _
  rw [pathHessian_sub (c1.smul hV) (s1.smul (mdifferentiableAt_turnPair hu hu0 hv₀ hV₀)),
    ← norm_neg, neg_sub, sub_sub_sub_comm, norm_sub_rev, ← norm_neg, add_comm ‖V.1 t y‖]
  refine (congrArg norm ?_).trans_le k2
  abel

end SeibergWitten.VortexSurface

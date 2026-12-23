/-
The linearised Seiberg-Witten equations, coupled to an operator on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Linearised equations and functions on a strip

The formal adjoint of the linearised Seiberg-Witten equations at a pair is coupled to an operator on
a wide strip. We deduce bounds for all paths from bounds for test fields and for smooth functions on
the strip.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.norm_le_coupledOperator`: **coupled operators are
  bounded below.**
-/

open ContinuousLinearMap FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ}

/-- A map with the products of test fields is linear. -/
private theorem map_add_sum (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → H}
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) {G : Fin n → ℝ → Y → SpinorPair}
    (hG : ∀ i, IsTestField univ (G i)) (v : Fin n → ℝ) :
    ι (fun t y => V t y + ∑ i, v i • G i t y) = ι V + ∑ i, v i • ι (G i) := by
  have := isFiniteMeasure_frameVolume he
  have hW : IsTestField univ fun t y => V t y + ∑ i, v i • G i t y := by
    simpa using hV.sub ((IsTestField.sum fun i => (hG i).smul (v i)).smul (-1))
  have hi {T T' : ℝ → Y → SpinorPair} (hT : IsTestField univ T) (hT' : IsTestField univ T') :
      Integrable (fun p : ℝ × Y => ⟪T p.1 p.2, T' p.1 p.2⟫) (volume.prod (frameVolume e)) :=
    (hT.bilin (innerSL ℝ) hT'.1).integrable he
  have h1 {T : ℝ → Y → SpinorPair} (hT : IsTestField univ T) :
      ⟪ι T, ι (fun t y => V t y + ∑ i, v i • G i t y) - (ι V + ∑ i, v i • ι (G i))⟫ = 0 := by
    rw [inner_sub_right, inner_add_right, inner_sum, hι _ _ hT hW, hι _ _ hT hV, sub_eq_zero]
    simp only [real_inner_smul_right, hι _ _ hT (hG _), inner_add_right, inner_sum]
    rw [integral_add (hi hT hV) (integrable_finsetSum _ fun i _ => (hi hT (hG i)).const_mul _),
      integral_finsetSum _ fun i _ => (hi hT (hG i)).const_mul _]
    simp only [integral_const_mul]
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  rw [inner_sub_left, inner_add_left, sum_inner, h1 hW, h1 hV]
  simp [real_inner_smul_left, h1 (hG _)]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
  {b₂ : ℝ →ᵇ H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]} {g : ℕ} {α β c k ε ε' C C' : ℝ}
  {b₁ : ℝ →ᵇ IntervalFunctions g α β →L[ℝ] IntervalFunctions g α β}
  {N N' N₀ N₀' : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths H}
  {G : Fin n → ℝ → Y → SpinorPair} {a : Fin n → SquarePaths H}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  {w w' : Fin g → ℝ × ℝ →ᵇ ℝ}

/-- **The linearised equations are coupled to an operator on a wide strip.** They are bounded below
if this is so for test fields and smooth functions on the strip. -/
theorem IsPairOperator.norm_le_coupledOperator (hR : IsPairOperator he u ι R b₂ A φ)
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hG : ∀ i, IsTestField univ (G i)) (hα : α ≤ 0) (hβ : 1 ≤ β)
    (h : HasCoupledBound {x | ∃ V v, IsTestField univ V ∧
      x = (ι V, v, ι (borderedHessian he u A φ G V v))} (wideGraph α β S w w') N₀ N₀' k ε C)
    (hC' : ‖N₀'‖ ≤ C') (hk : 0 ≤ k) (hc : 0 < c)
    (hb₁ : ∀ t, b₁ t = (sliceTerm α β (wallField w w') + pageStripTerm α β S) (t / c))
    (hε' : 0 ≤ ε') (hε : ε' * (n + 1 + ∑ i, pathMean e (G i)) ≤ ε)
    (ha : ∀ i, ‖a i - ι (G i)‖ ≤ ε') (hN : ∀ x x', (x, x') ∈ wideGraph α β S w w' →
      ‖N (dilatedPath hc x) - N₀ x‖ ≤ ε' * (‖x‖ + ‖x'‖) ∧ ∀ V, IsTestField univ V →
        |⟪ι V, N' (dilatedPath hc x)⟫ - ⟪ι V, N₀' x⟫| ≤
          ε' * ‖x‖ * (‖ι V‖ + ‖ι (pathHessian he u (-1) A φ V)‖))
    (f : SquarePaths (IntervalFunctions g α β)) (x : SquarePaths H) (v : Fin n → ℝ) :
    let R₁ := dilatedOperator hc (timeGreen (intervalInverse α β))
    ‖adjoint R x‖ + ‖adjoint N' (adjoint R x)‖ + ‖v‖ + k * ‖R₁ f‖ ≤ (1 + C' + ε) * C *
      (‖greenOperator R₁ b₁ f - k • adjoint N' (adjoint R x)‖ +
        ‖greenOperator (adjoint R) (adjointTerm b₂) x + k • N (R₁ f) + ∑ i, v i • a i‖) := by
  have hαβ : α < β := by linarith
  have hG0 : 0 ≤ ∑ i, pathMean e (G i) := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hε1 : ε' * n ≤ ε := by nlinarith
  have hε2 : ε' * (1 + ∑ i, pathMean e (G i)) ≤ ε := by nlinarith
  have hε3 : ε' ≤ ε := by nlinarith
  have hlin {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (v : Fin n → ℝ) :
      ι (borderedHessian he u A φ G V v) = ι (pathHessian he u (-1) A φ V) + ∑ i, v i • ι (G i) :=
    map_add_sum he hι (hV.pathHessian hu hu0 hA hφ (-1)) hG v
  have hsum {b : Fin n → SquarePaths H} {d : Fin n → ℝ} (hb : ∀ i, ‖b i‖ ≤ d i) (v : Fin n → ℝ) :
      ‖∑ i, v i • b i‖ ≤ (∑ i, d i) * ‖v‖ := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul (hb i) (norm_le_pi_norm v i) (norm_nonneg _) ((norm_nonneg _).trans (hb i))
  refine h.norm_le_coupledOperator hC' hk (hε'.trans hε3) hc hb₁
    (denseRange_timeGreen (isSymmetric_intervalInverse hαβ subset_rfl)
      (injective_intervalInverse hαβ)) (dense_wideGraph hα hβ S w w') (hR.dense_adjoint.mono ?_)
    (fun x x' hx => (hN x x' hx).1.trans (by gcongr)) ?_ f x v
  · rintro x ⟨V, hV, hx⟩ v
    refine ⟨_, ⟨V, v, hV, by rw [hx]⟩, ?_⟩
    rw [hR.adjoint_apply_eq hV hx, hlin hV, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    refine (hsum ha v).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ)]
    refine mul_le_mul hε1 ?_ (norm_nonneg v) (hε'.trans hε3)
    linarith [norm_nonneg (adjoint R x),
      norm_nonneg (ι (pathHessian he u (-1) A φ V) + ∑ i, v i • ι (G i))]
  · rintro _ v _ x x' ⟨V, _, hV, ⟨⟩⟩ hx
    refine ((hN x x' hx).2 V hV).trans ?_
    have h1 : ‖ι (pathHessian he u (-1) A φ V)‖ ≤ ‖ι (borderedHessian he u A φ G V v)‖ +
        (∑ i, pathMean e (G i)) * ‖v‖ := by
      have h2 := hsum (b := fun i => ι (G i)) (fun i => (norm_eq_pathMean_of_inner hι (hG i)).le) v
      rw [hlin hV]
      linarith [norm_le_add_norm_add (ι (pathHessian he u (-1) A φ V)) (∑ i, v i • ι (G i))]
    have h2 : ‖ι V‖ + ‖ι (pathHessian he u (-1) A φ V)‖ ≤ (1 + ∑ i, pathMean e (G i)) *
        (‖ι V‖ + ‖v‖ + ‖ι (borderedHessian he u A φ G V v)‖) := by
      have : 0 ≤ (∑ i, pathMean e (G i)) * (‖ι V‖ + ‖ι (borderedHessian he u A φ G V v)‖) := by
        positivity
      linarith [norm_nonneg v]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε' (norm_nonneg x))
    have h4 := mul_le_mul_of_nonneg_right hε2 (mul_nonneg (by positivity :
      0 ≤ ‖ι V‖ + ‖v‖ + ‖ι (borderedHessian he u A φ G V v)‖) (norm_nonneg x))
    linarith

end SeibergWitten.VortexSurface

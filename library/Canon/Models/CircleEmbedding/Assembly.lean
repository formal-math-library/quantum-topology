import Canon.Models.CircleEmbedding.Target
import Canon.Models.CircleEmbedding.Straighten
import Canon.Models.CircleEmbedding.StepFour

namespace KnotEmbedding

open Function Set Real Topology Manifold
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Step 4 at a point: a smooth map of `S¹` with injective manifold derivative at `z` is a smooth
immersion at `z`, with complement `ℝ²`. -/
theorem injectiveImmersionAt : InjectiveImmersionAt :=
  injectiveImmersionAt_of straightenCurve

/-- Step 4: a smooth map of `S¹` with injective manifold derivative everywhere is a smooth
immersion. -/
theorem injectiveImmersion : InjectiveImmersion :=
  injectiveImmersion_of injectiveImmersionAt

/-- The embedding lemma for knots: the fields of a knot are exactly Mathlib's smooth embedding
`S¹ → ℝ³`. -/
theorem knotIffSmoothEmbedding : KnotIffSmoothEmbedding :=
  knotIffSmoothEmbedding_of_injectiveImmersionAt injectiveImmersionAt

/-- The embedding lemma for links of `n` components, for every `n`. -/
theorem linkIffSmoothEmbedding (n : ℕ) : LinkIffSmoothEmbedding n :=
  linkIffSmoothEmbedding_of_injectiveImmersionAt injectiveImmersionAt n

/-- A map of `S¹` whose lift `t ↦ f (e^{it})` is smooth with nowhere-zero derivative is a smooth
immersion; it need not be injective. -/
theorem isImmersion_of_lift {f : Circle → ℝ³} (hc : ContDiff ℝ ∞ fun t => f (Circle.exp t))
    (hd : ∀ t, deriv (fun t => f (Circle.exp t)) t ≠ 0) : IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f := by
  have hs := contMDiffOfLift f hc
  refine injectiveImmersion f hs fun z => ?_
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have key : ∀ c : ℝ, mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f (Circle.exp t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t c) = c • deriv (fun t => f (Circle.exp t)) t := by
    intro c
    let one : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
    have hc : (c : TangentSpace 𝓘(ℝ, ℝ) t) = c • one := (mul_one c).symm
    have := congrArg (fun v => mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f (Circle.exp t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t v)) hc
    simp only [map_smul] at this
    rw [← mfderivExpEq f hs t]
    exact this
  intro v w hvw
  obtain ⟨a, rfl⟩ := (mfderivExpBijective t).2 v
  obtain ⟨b, rfl⟩ := (mfderivExpBijective t).2 w
  have hab := (key a).symm.trans (hvw.trans (key b))
  exact congrArg _ (smul_left_injective ℝ (hd t) hab)

end KnotEmbedding

import Canon.Models.CircleEmbedding.Reduction
import Canon.Models.CircleEmbedding.PlaneCircle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace KnotEmbedding

open Function Set Real Topology Manifold
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The plane circle is a smooth immersion at `1`, unconditionally. -/
theorem isImmersionAt_planeCircle_one : IsImmersionAt (𝓡 1) 𝓘(ℝ, ℝ³) ∞ planeCircle 1 :=
  (isImmersionAt_planeCircle' 1).isImmersionAt

/-- Step 3 at the plane circle: its manifold derivative at `1` is injective. -/
theorem injective_mfderiv_planeCircle_one :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) planeCircle 1) :=
  immersionAtInjective _ _ isImmersionAt_planeCircle_one

/-- The proved converse half at the plane circle: a smooth embedding, it carries the fields of a
knot; in particular its tangent vector `deriv (t ↦ planeCircle (e^{it}))` never vanishes. -/
theorem isKnotMap_planeCircle_of_embedding : IsKnotMap planeCircle :=
  isKnotMap_of_isSmoothEmbedding isSmoothEmbedding_planeCircle

/-- The plane circle as a one-component link is a smooth link embedding. -/
theorem isSmoothLinkEmbedding_planeCircle_one :
    IsSmoothLinkEmbedding (fun p : Fin 1 × Circle => planeCircle p.2) :=
  (isSmoothLinkEmbedding_one_iff planeCircle).2 isSmoothEmbedding_planeCircle

/-- The cusp is a topological embedding: it is continuous and injective. -/
theorem isEmbedding_cusp : IsEmbedding cusp := by
  refine (Continuous.isClosedEmbedding ?_ fun z w h => ?_).isEmbedding
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  · have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [cusp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Circle.ext (Complex.ext h0 (Odd.pow_injective (by decide) h1))

/-- The cusp is not a knot: its velocity vanishes at `t = 0`. -/
theorem not_isKnotMap_cusp : ¬ IsKnotMap cusp := by
  rintro ⟨-, -, hd0⟩
  apply hd0 0
  have e : (fun t => cusp (Circle.exp t)) = fun t => !₂[cos t, sin t ^ 3, 0] := funext fun t => by
    simp only [cusp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hd : HasDerivAt (fun t => ![cos t, sin t ^ 3, 0])
      ![-sin 0, ((3 : ℕ) : ℝ) * sin 0 ^ (3 - 1) * cos 0, 0] 0 := hasDerivAt_pi.2 fun i => by
    fin_cases i
    exacts [hasDerivAt_cos 0, (hasDerivAt_sin 0).pow 3, hasDerivAt_const _ _]
  have hd' : HasDerivAt (fun t => !₂[cos t, sin t ^ 3, 0])
      !₂[-sin 0, ((3 : ℕ) : ℝ) * sin 0 ^ (3 - 1) * cos 0, 0] 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [e, hd'.deriv]
  ext i; fin_cases i <;> simp

/-- The cusp, a topological embedding, is not a smooth embedding: unconditionally, by the
proved converse half. -/
theorem not_isSmoothEmbedding_cusp : ¬ IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ cusp :=
  fun he => not_isKnotMap_cusp (isKnotMap_of_isSmoothEmbedding he)

/-- The cusp is not a smooth immersion: it is a topological embedding, so an immersion would be
a smooth embedding. -/
theorem not_isImmersion_cusp : ¬ IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ cusp :=
  fun hi => not_isSmoothEmbedding_cusp ⟨hi, isEmbedding_cusp⟩

/-- The cusp as a one-component link is not a smooth link embedding: the link side rejects it. -/
theorem not_isSmoothLinkEmbedding_cusp :
    ¬ IsSmoothLinkEmbedding (fun p : Fin 1 × Circle => cusp p.2) :=
  fun h => not_isSmoothEmbedding_cusp ((isSmoothLinkEmbedding_one_iff cusp).1 h)

/-- The figure eight meets itself: `eight 1 = eight (-1)`. -/
theorem eight_one_eq : eight 1 = eight (-1) := by
  simp [eight]

/-- The figure eight is not a knot. -/
theorem not_isKnotMap_eight : ¬ IsKnotMap eight := fun h =>
  Circle.neg_ne_self 1 (h.1 eight_one_eq).symm

/-- The figure eight is not a smooth embedding (it is not injective); both sides of the target
reject it, unconditionally. -/
theorem not_isSmoothEmbedding_eight : ¬ IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ eight := fun h =>
  Circle.neg_ne_self 1 (h.isEmbedding.injective eight_one_eq).symm

/-- Two components running through the same points are rejected by the link side: the doubled
plane circle is not a smooth link embedding (not injective). -/
theorem not_isSmoothLinkEmbedding_doubled :
    ¬ IsSmoothLinkEmbedding (fun p : Fin 2 × Circle => planeCircle p.2) := fun h =>
  absurd (congrArg Prod.fst (h.1.injective (show planeCircle (((0 : Fin 2), (1 : Circle))).2 =
    planeCircle (((1 : Fin 2), (1 : Circle))).2 from rfl))) (by decide)

end KnotEmbedding

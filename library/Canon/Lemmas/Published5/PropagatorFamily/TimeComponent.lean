/-
Forms on pairs of points with a component along the time.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Published5.PropagatorFamily.ConstantFamily

/-!
# Components along the time

A one-form `μ` on pairs of points gives the two-form `dt ∧ μ` on the product with the line.  Added
to the constant family of a form it changes none of the forms at fixed times, and the sum is closed
only if `μ` is.

## Main definitions

* `Published5.timeWedge μ`: the form `dt ∧ μ`.

## Main results

* `Published5.interpolation_self`: the sum with a constant family.
* `Published5.extDeriv_timeWedge_apply`: its exterior derivative.
-/

open Set Manifold Manifold3.KKT
open scoped ContDiff

noncomputable section

namespace Published5

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  {μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The form `dt ∧ μ`. -/
def timeWedge (μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ) :
    (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeOne familyModel (ContinuousLinearMap.mul ℝ ℝ) (differential familyModel Prod.fst)
    (pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd μ)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The time is a smooth function. -/
theorem contMDiff_time : ContMDiff familyModel 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M × M → ℝ) :=
  contMDiff_fst

/-- The differential of the time. -/
theorem differential_time_apply (q : ℝ × M × M) (v : ℝ × E × E) :
    differential familyModel (Prod.fst : ℝ × M × M → ℝ) q ![v] = v.1 := by
  refine (differential_apply mdifferentiableAt_fst v).trans ?_
  rw [mfderiv_fst]
  rfl

/-- The values of `dt ∧ μ`. -/
theorem timeWedge_apply (q : ℝ × M × M) (v w : ℝ × E × E) :
    timeWedge μ q ![v, w] = v.1 * μ q.2 ![w.2] - w.1 * μ q.2 ![v.2] := by
  have h : ∀ v : ℝ × E × E,
      pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd μ q ![v] = μ q.2 ![v.2] := fun v => by
    refine (pullback_apply Prod.snd μ q ![v]).trans (congrArg (μ q.2) (funext fun i => ?_))
    rw [mfderiv_snd]
    fin_cases i
    rfl
  refine (wedgeOne_apply_one _ _ _ q v w).trans ?_
  rw [differential_time_apply, differential_time_apply, h, h]
  rfl

/-- The form `dt ∧ μ` is smooth. -/
theorem isSmoothForm_timeWedge (hμ : IsSmoothForm ((𝓡 3).prod (𝓡 3)) μ) :
    IsSmoothForm familyModel (timeWedge μ) :=
  (hμ.pullback contMDiff_snd).differential_wedge contMDiff_time

/-- The exterior derivative of `dt ∧ μ` is `-dt ∧ dμ`. -/
theorem extDeriv_timeWedge_apply (hμ : IsSmoothForm ((𝓡 3).prod (𝓡 3)) μ) (q : ℝ × M × M)
    (u v w : ℝ × E × E) : Manifold.extDeriv familyModel (timeWedge μ) q ![u, v, w] =
      -(u.1 * Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ q.2 ![v.2, w.2] -
        v.1 * Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ q.2 ![u.2, w.2] +
          w.1 * Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ q.2 ![u.2, v.2]) := by
  have h : ∀ v w : ℝ × E × E, pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd
      (Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ) q ![v, w] =
        Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ q.2 ![v.2, w.2] := fun v w => by
    refine (pullback_apply Prod.snd _ q ![v, w]).trans
      (congrArg (Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ q.2) (funext fun i => ?_))
    rw [mfderiv_snd]
    fin_cases i <;> rfl
  rw [timeWedge, extDeriv_differential_wedge contMDiff_time (hμ.pullback contMDiff_snd),
    extDeriv_pullback hμ contMDiff_snd]
  refine congrArg Neg.neg ((wedgeOne_apply_two _ _ _ q _ _ _).trans ?_)
  rw [differential_time_apply, differential_time_apply, differential_time_apply, h, h, h]
  rfl

/-- The constant family of a form, with a component along the time. -/
theorem interpolation_self : interpolation η η μ = constantFamily η + timeWedge μ := by
  funext q
  refine ContinuousAlternatingMap.ext_fin_two (E := ℝ × E × E) fun v w => ?_
  refine (interpolation_apply q.1 q.2 v w).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (constantFamily_apply q v w) (timeWedge_apply q v w)).symm
  simp

/-- The constant family of a smooth form, with a smooth component along the time, is smooth. -/
theorem isSmoothFormOn_interpolation_self {U : Set (M × M)} (hU : IsOpen U)
    (hη : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U η) (hμ : IsSmoothForm ((𝓡 3).prod (𝓡 3)) μ) :
    IsSmoothFormOn familyModel (Prod.snd ⁻¹' U) (interpolation η η μ) := by
  rw [interpolation_self]
  exact (hη.pullback (hU.preimage continuous_snd) (fun x _ => contMDiff_snd x)
    (mapsTo_preimage _ _)).add ((isSmoothForm_timeWedge hμ).isSmoothFormOn _)

/-- The exterior derivative of the constant family of a closed form, with a component `dt ∧ μ`. -/
theorem extDeriv_interpolation_self {U : Set (M × M)} (hU : IsOpen U)
    (hη : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U η)
    (hc : ∀ p ∈ U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) η p = 0)
    (hμ : IsSmoothForm ((𝓡 3).prod (𝓡 3)) μ) {q : ℝ × M × M} (hq : q.2 ∈ U) :
    Manifold.extDeriv familyModel (interpolation η η μ) q =
      Manifold.extDeriv familyModel (timeWedge μ) q := by
  have hV := hU.preimage (continuous_snd (X := ℝ))
  have hs : ∀ x ∈ Prod.snd ⁻¹' U,
      ContMDiffAt familyModel ((𝓡 3).prod (𝓡 3)) ∞ (Prod.snd : ℝ × M × M → M × M) x :=
    fun x _ => contMDiff_snd x
  rw [interpolation_self, constantFamily, (hη.pullback hV hs (mapsTo_preimage _ _)).extDeriv_add
    ((isSmoothForm_timeWedge hμ).isSmoothFormOn _) (show q ∈ Prod.snd ⁻¹' U from hq),
    hη.extDeriv_pullback hV hs (mapsTo_preimage _ _) (show q ∈ Prod.snd ⁻¹' U from hq)]
  refine (congrArg (· + _) (ContinuousAlternatingMap.ext fun v => ?_)).trans (zero_add _)
  rw [pullback_apply, hc _ hq]
  rfl

end Published5

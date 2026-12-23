/-
The wedge of the normalised angle with a form pulled back from the base of a cylinder.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.Periodic

/-!
# The wedge with the angle

On `M × ℝ`, with `θ` the last coordinate, `angleWedge ψ` is `(dθ / 2π) ∧ ψ` for a form `ψ` pulled
back from `M`.  For closed `ψ` it is the exterior derivative of `(θ / 2π) ψ`; it has every period
and its integral over one turn is `ψ`.

## Main definitions and results

* `Manifold.angleWedge ψ`, `Manifold.angleWedge_apply`.
* `Manifold.IsSmoothFormOn.angleWedge`.
* `Manifold.isTimePeriodic_angleWedge`, `Manifold.timeIntegral_angleWedge`.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The form `(dθ / 2π) ∧ ψ` on the cylinder, `θ` being the last coordinate. -/
def angleWedge {k : ℕ} (ψ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  wedgeOne (I.prod 𝓘(ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
    (differential (I.prod 𝓘(ℝ)) fun p : M × ℝ => p.2 / (2 * Real.pi))
    (pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) ψ)

variable {k : ℕ} {U : Set M} {ψ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

omit [IsManifold I ∞ M] in
/-- The normalised angle is smooth. -/
theorem contMDiff_angle :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : M × ℝ => p.2 / (2 * Real.pi) :=
  (contDiff_id.div_const (2 * Real.pi)).contMDiff.comp contMDiff_snd

/-- The differential of the normalised angle. -/
theorem differential_angle_apply (p : M × ℝ) (v : E × ℝ) :
    differential (I.prod 𝓘(ℝ)) (fun p : M × ℝ => p.2 / (2 * Real.pi)) p ![v] =
      v.2 / (2 * Real.pi) := by
  refine (differential_apply (contMDiff_angle.mdifferentiableAt (by simp)) v).trans ?_
  have h := (((hasDerivAt_id p.2).div_const (2 * Real.pi)).hasFDerivAt.hasMFDerivAt
    (f := fun t : ℝ => t / (2 * Real.pi))).comp p (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ)) p)
  refine (congrArg (fun A : E × ℝ →L[ℝ] ℝ => A v) h.mfderiv).trans ?_
  show v.2 • (1 / (2 * Real.pi)) = _
  rw [smul_eq_mul, mul_one_div]

/-- The values of the wedge with the angle. -/
theorem angleWedge_apply (ψ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (p : M × ℝ)
    (v : Fin (k + 1) → E × ℝ) :
    angleWedge ψ p v = ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
      ((v i).2 / (2 * Real.pi) * (show E [⋀^Fin k]→L[ℝ] ℝ from ψ p.1)
        fun j => (Fin.removeNth i v j).1) := by
  refine (wedgeOne_apply _ _ _ p v).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (fun r : ℝ => (-1 : ℤ) ^ (i : ℕ) • r) ?_
  refine congrArg₂ (fun a b : ℝ => a * b) (differential_angle_apply p (v i)) ?_
  rw [pullback_apply, mfderiv_fst (I := I) (I' := 𝓘(ℝ))]
  rfl

/-- The wedge with the angle has every period. -/
theorem isTimePeriodic_angleWedge (ψ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (U : Set M)
    (L : ℝ) : IsTimePeriodic U L (angleWedge ψ) := fun x _ t => by
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (angleWedge_apply ψ (x, t + L) v).trans (angleWedge_apply ψ (x, t) v).symm

variable [I.Boundaryless] [FiniteDimensional ℝ E]

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The wedge with the angle is a derivative less the multiple of the derivative by the angle. -/
theorem angleWedge_eq_sub (hU : IsOpen U) (h : IsSmoothFormOn I U ψ) {p : M × ℝ} (hp : p.1 ∈ U) :
    angleWedge ψ p = extDeriv (I.prod 𝓘(ℝ)) (fun q : M × ℝ =>
        (q.2 / (2 * Real.pi)) • Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) ψ q) p -
      (p.2 / (2 * Real.pi)) •
        Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) (extDeriv I ψ) p := by
  have hV : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hη : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ))
      (Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) ψ) :=
    h.pullback hV (fun _ _ => contMDiffAt_fst) fun _ hq => hq.1
  have hpV : p ∈ U ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
  rw [hη.extDeriv_smul_fun_apply hpV (contMDiff_angle.mdifferentiableAt (by simp)),
    h.extDeriv_pullback hV (fun _ _ => contMDiffAt_fst) (fun _ hq => hq.1) hpV, add_sub_cancel_right]
  rfl

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- For a closed form the wedge with the angle is a derivative. -/
theorem angleWedge_eq_extDeriv (hU : IsOpen U) (h : IsSmoothFormOn I U ψ)
    (hd : ∀ x ∈ U, extDeriv I ψ x = 0) {p : M × ℝ} (hp : p.1 ∈ U) :
    angleWedge ψ p = extDeriv (I.prod 𝓘(ℝ)) (fun q : M × ℝ =>
      (q.2 / (2 * Real.pi)) • Manifold.pullback (I.prod 𝓘(ℝ)) I (Prod.fst : M × ℝ → M) ψ q) p := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [angleWedge_eq_sub hU h hp, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, pullback_apply, hd p.1 hp]
  simp

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The wedge with the angle is smooth. -/
theorem IsSmoothFormOn.angleWedge (hU : IsOpen U) (h : IsSmoothFormOn I U ψ) :
    IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) (Manifold.angleWedge ψ) :=
  have hV := hU.prod (isOpen_univ (X := ℝ))
  ((((h.pullback hV (fun _ _ => contMDiffAt_fst) fun _ hq => hq.1).smul_fun
    contMDiff_angle).extDeriv hV).sub (((h.extDeriv hU).pullback hV (fun _ _ => contMDiffAt_fst)
      fun _ hq => hq.1).smul_fun contMDiff_angle)).congr hV
        fun _ hq => angleWedge_eq_sub hU h hq.1

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The derivative of the wedge with the angle is minus the wedge of the angle with the
derivative. -/
theorem extDeriv_angleWedge_eq_neg (hU : IsOpen U) (h : IsSmoothFormOn I U ψ) {p : M × ℝ}
    (hp : p.1 ∈ U) :
    extDeriv (I.prod 𝓘(ℝ)) (Manifold.angleWedge ψ) p =
      -Manifold.angleWedge (Manifold.extDeriv I ψ) p := by
  have hV : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hpV : p ∈ U ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
  have h1 := (h.pullback hV (fun _ _ => contMDiffAt_fst) fun _ hq => hq.1).smul_fun
    (contMDiff_angle (I := I) (M := M))
  have h2 := ((h.extDeriv hU).pullback hV (fun _ _ => contMDiffAt_fst) fun _ hq => hq.1).smul_fun
    (contMDiff_angle (I := I) (M := M))
  rw [angleWedge_eq_extDeriv hU (h.extDeriv hU) (fun x hx => extDeriv_extDeriv_apply hU h hx) hp,
    extDeriv_congr_of_eqOn (η' := _ - _) hV (fun q hq => angleWedge_eq_sub hU h hq.1) hpV,
    (h1.extDeriv hV).extDeriv_sub h2 hpV, extDeriv_extDeriv_apply hV h1 hpV, zero_sub]

omit [FiniteDimensional ℝ E] in
/-- The integral of the wedge with the angle over one turn is the form. -/
theorem timeIntegral_angleWedge (hU : IsOpen U) (h : IsSmoothFormOn I U ψ) {x : M} (hx : x ∈ U) :
    timeIntegral (Manifold.angleWedge ψ) 0 (2 * Real.pi) x = ψ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (timeIntegral_apply (h.angleWedge hU) hx v).trans ?_
  have hc : ∀ t : ℝ, Manifold.angleWedge ψ (x, t)
      (Fin.cons (0, 1) (fun i => ((v i, 0) : E × ℝ)) : Fin (k + 1) → E × ℝ) =
        1 / (2 * Real.pi) * ψ x v := fun t => by
    rw [angleWedge_apply, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ => by simp [Fin.cons_succ]]
    simp [Fin.removeNth_zero, Fin.tail_cons]
    rfl
  refine (intervalIntegral.integral_congr fun t _ => hc t).trans ?_
  rw [intervalIntegral.integral_const]
  have : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [smul_eq_mul, sub_zero]
  field_simp

end Manifold

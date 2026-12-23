/-
Nondegeneracy of the events of moving plane curves, in elementary terms.
-/
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Nondegenerate triple points and tangencies

A triple point of three moving plane curves is nondegenerate if two of the branches rest at that
time and are transversal and the third one moves across itself.  A tangency of two branches is
nondegenerate if one of them is straight, the other one curves away from it and they pass through
each other with nonzero speed.

## Main results

* `LowDimensionalTopology.Moves.injective_fderiv_triple`.
* `LowDimensionalTopology.Moves.injective_fderiv_tangency`.
-/

open Diagram Reidemeister.Smooth
open scoped ContDiff

noncomputable section

namespace LowDimensionalTopology.Moves

variable {a b c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- If two vectors span an area, no other combination of them vanishes. -/
theorem eq_zero_and_eq_zero_of_planeDet_ne_zero {u w : EuclideanSpace ℝ (Fin 2)}
    {p q : ℝ} (h : planeDet u w ≠ 0)
    (hpq : p • u + q • w = 0) : p = 0 ∧ q = 0 := by
  have h₀ : p * u 0 + q * w 0 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hpq
  have h₁ : p * u 1 + q * w 1 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hpq
  have hp : p * planeDet u w = 0 := by
    simp only [planeDet]; linear_combination w 1 * h₀ - w 0 * h₁
  have hq : q * planeDet u w = 0 := by
    simp only [planeDet]; linear_combination u 0 * h₁ - u 1 * h₀
  exact ⟨(mul_eq_zero.1 hp).resolve_right h, (mul_eq_zero.1 hq).resolve_right h⟩

/-- The velocity along a line of parameters changes at the rate of the acceleration. -/
theorem hasDerivAt_deriv_line (ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2) (e s ds : ℝ) :
    HasDerivAt (fun h : ℝ => deriv (a e) (s + h * ds)) (ds • deriv (deriv (a e)) s) 0 := by
  have hsm : ContDiff ℝ ∞ fun σ : ℝ => deriv (a e) σ :=
    (contDiff_deriv_moving ha).comp (contDiff_const.prodMk contDiff_id)
  have h₁ : HasDerivAt (deriv (a e)) (deriv (deriv (a e)) s) (s + 0 * ds) := by
    simpa using (hsm.differentiable (by simp) s).hasDerivAt
  have h₂ : HasDerivAt (fun h : ℝ => s + h * ds) ds 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s
  exact h₁.scomp (0 : ℝ) h₂

/-- **A moving branch across two resting ones.**  If the second and the third branch rest at the
time `e` and are transversal and the velocity of the first one in time is independent of its
velocity along itself, the triple point is nondegenerate. -/
theorem injective_fderiv_triple
    (ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2) (hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) {e s t r : ℝ}
    (hb0 : deriv (fun u => b u t) e = 0) (hc0 : deriv (fun u => c u r) e = 0)
    (hbc : planeDet (deriv (b e) t) (deriv (c e) r) ≠ 0)
    (hat : planeDet (deriv (fun u => a u s) e) (deriv (a e) s) ≠ 0) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (a x.1 x.2.1 - b x.1 x.2.2.1, b x.1 x.2.2.1 - c x.1 x.2.2.2)) (e, s, t, r)) := by
  let p₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let q := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let p₂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp q
  let p₃ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp q)
  let p₄ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp q)
  let Q₁ := p₁.prod (p₂.prod p₃)
  let Q₂ := p₁.prod (p₃.prod p₄)
  have h₁ := ((contDiff_diffMap ha hb).differentiable (by simp) (Q₁ (e, s, t, r))).hasFDerivAt.comp
    (e, s, t, r) Q₁.hasFDerivAt
  have h₂ := ((contDiff_diffMap hb hc).differentiable (by simp) (Q₂ (e, s, t, r))).hasFDerivAt.comp
    (e, s, t, r) Q₂.hasFDerivAt
  have h : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ =>
      (a x.1 x.2.1 - b x.1 x.2.2.1, b x.1 x.2.2.1 - c x.1 x.2.2.2)) _ (e, s, t, r) := h₁.prodMk h₂
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨du, ds, dt, dr⟩ := v
  have e₁ : du • (timeDeriv a e s - timeDeriv b e t) + ds • deriv (a e) s -
      dt • deriv (b e) t = 0 := by
    rw [← fderiv_diffMap_apply ha hb]; exact congrArg Prod.fst hv
  have e₂ : du • (timeDeriv b e t - timeDeriv c e r) + dt • deriv (b e) t -
      dr • deriv (c e) r = 0 := by
    rw [← fderiv_diffMap_apply hb hc]; exact congrArg Prod.snd hv
  simp only [timeDeriv, hb0, hc0, sub_zero, smul_zero, zero_add] at e₁ e₂
  obtain ⟨rfl, h4⟩ := eq_zero_and_eq_zero_of_planeDet_ne_zero hbc
    (p := dt) (q := -dr) (by rw [neg_smul, ← sub_eq_add_neg]; exact e₂)
  obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_planeDet_ne_zero hat
    (p := du) (q := ds) (by simpa using e₁)
  simp [neg_eq_zero.1 h4]

/-- **A curved branch against a straight one.**  If the two branches are tangent at the time `e`,
the second one is straight there, the first one curves away from it and their relative speed
across the common tangent is not zero, the tangency is nondegenerate. -/
theorem injective_fderiv_tangency
    (ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2) (hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2)
    {e s t : ℝ} (h0 : planeDet (deriv (a e) s) (deriv (b e) t) = 0) (hb1 : deriv (b e) t ≠ 0)
    (hb2 : deriv (deriv (b e)) t = 0)
    (ha2 : planeDet (deriv (deriv (a e)) s) (deriv (b e) t) ≠ 0)
    (hspeed : planeDet (deriv (b e) t) (deriv (fun u => a u s) e - deriv (fun u => b u t) e) ≠ 0) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (a x.1 x.2.1 - b x.1 x.2.2, planeDet (deriv (a x.1) x.2.1) (deriv (b x.1) x.2.2)))
      (e, s, t)) := by
  let Q₁ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let Q₂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  set g : ℝ × ℝ × ℝ → ℝ := fun x => planeDet (deriv (a x.1) x.2.1) (deriv (b x.1) x.2.2) with hg
  have hgd : ContDiff ℝ ∞ g := by
    have := ((contDiff_const (c := planeDetL)).clm_apply
      ((contDiff_deriv_moving ha).comp Q₁.contDiff)).clm_apply
      ((contDiff_deriv_moving hb).comp Q₂.contDiff)
    simpa [Q₁, Q₂, g, Function.comp_def] using this
  have hdiff := ((contDiff_diffMap ha hb).differentiable (by simp) (e, s, t)).hasFDerivAt
  have hgF := (hgd.differentiable (by simp) (e, s, t)).hasFDerivAt
  have h : HasFDerivAt (fun x : ℝ × ℝ × ℝ =>
      (a x.1 x.2.1 - b x.1 x.2.2, planeDet (deriv (a x.1) x.2.1) (deriv (b x.1) x.2.2))) _
      (e, s, t) := hdiff.prodMk hgF
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨du, ds, dt⟩ := v
  have e₁ : du • (timeDeriv a e s - timeDeriv b e t) + ds • deriv (a e) s -
      dt • deriv (b e) t = 0 := by
    rw [← fderiv_diffMap_apply ha hb]; exact congrArg Prod.fst hv
  obtain rfl : du = 0 := by
    have hz := congrArg (planeDetL (deriv (b e) t)) e₁
    simp only [map_add, map_sub, map_smul, planeDetL_apply, map_zero, timeDeriv,
      smul_eq_mul] at hz
    have hself : planeDet (deriv (b e) t) (deriv (b e) t) = 0 := by simp [planeDet, mul_comm]
    have hba : planeDet (deriv (b e) t) (deriv (a e) s) = 0 := by
      simp only [planeDet] at h0 ⊢; linarith
    have hsp : planeDet (deriv (b e) t) (deriv (fun u => a u s) e) -
        planeDet (deriv (b e) t) (deriv (fun u => b u t) e) ≠ 0 := by
      rw [← planeDetL_apply, ← planeDetL_apply, ← map_sub]
      simpa using hspeed
    rw [hself, hba, mul_zero, mul_zero, add_zero, sub_zero] at hz
    exact (mul_eq_zero.1 hz).resolve_right hsp
  rw [zero_smul, zero_add] at e₁
  -- along the branches the second component changes at the rate of the curvature of the first
  have hline : HasDerivAt (fun h : ℝ => g (e, s + h * ds, t + h * dt))
      (fderiv ℝ g (e, s, t) (0, ds, dt)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => ((e, s + h * ds, t + h * dt) : ℝ × ℝ × ℝ))
      0 (by simpa using hgF) ?_
    exact (hasDerivAt_const _ _).prodMk
      ((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s : HasDerivAt
        (fun h : ℝ => s + h * ds) ds 0).prodMk
      (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add t))
  have hA := hasDerivAt_deriv_line ha e s ds
  have hB := hasDerivAt_deriv_line hb e t dt
  rw [hb2, smul_zero] at hB
  have hprod : HasDerivAt (fun h : ℝ => g (e, s + h * ds, t + h * dt))
      (ds * planeDet (deriv (deriv (a e)) s) (deriv (b e) t)) 0 := by
    refine ((planeDetL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA).clm_apply hB).congr_deriv ?_
    simp only [map_smul, smul_apply, planeDetL_apply, smul_eq_mul, map_zero, add_zero, zero_mul,
      Function.comp_apply]
  have hz : fderiv ℝ g (e, s, t) (0, ds, dt) = 0 := congrArg Prod.snd hv
  obtain rfl : ds = 0 :=
    (mul_eq_zero.1 ((hprod.unique hline).trans hz)).resolve_right ha2
  rw [zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at e₁
  simp [e₁.resolve_right hb1]

end LowDimensionalTopology.Moves

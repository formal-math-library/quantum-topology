import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Topology.Homotopy.Affine

/-!
# Homeomorphisms of the solid torus lifted to the infinite cylinder

A homeomorphism of `S¹ × ℂ` that is the identity from the radius one on lifts to `ℂ × ℝ` as one
with the same property that moves points a bounded distance.

## Main definitions

* `Manifold3.AxisGerm.unroll`: the covering `(w, t) ↦ (exp (2πit), w)`.

## Main results

* `Manifold3.AxisGerm.exists_lift`
-/

noncomputable section

open Set Metric Topology Real

namespace Manifold3.AxisGerm

/-- The covering of the solid torus by the infinite cylinder. -/
def unroll (p : ℂ × ℝ) : Circle × ℂ := (Circle.exp (2 * π * p.2), p.1)

/-- It is continuous. -/
@[fun_prop]
theorem continuous_unroll : Continuous unroll := by unfold unroll; fun_prop

/-- A homeomorphism of the solid torus that is the identity from the radius one on lifts to the
infinite cylinder as such a homeomorphism, and the lift moves points a bounded distance. -/
theorem exists_lift (h : Circle × ℂ ≃ₜ Circle × ℂ) (hh : ∀ p, 1 ≤ ‖p.2‖ → h p = p) :
    ∃ (H : ℂ × ℝ ≃ₜ ℂ × ℝ) (C : ℝ), (∀ p, unroll (H p) = h (unroll p)) ∧
      (∀ p, 1 ≤ ‖p.1‖ → H p = p) ∧ ∀ p, ‖H p - p‖ ≤ C := by
  -- the angle by which `h` turns
  let g : C(Circle × ℂ, Circle) := ⟨fun q => (h q).1 * q.1⁻¹, by fun_prop⟩
  have hg : g.Nullhomotopic := by
    refine ⟨1, ?_⟩
    have hk := (ContinuousMap.Homotopic.refl g).comp ((ContinuousMap.Homotopic.refl
      (ContinuousMap.fst : C(Circle × ℂ, Circle))).prodMk
        ⟨ContinuousMap.Homotopy.affine ContinuousMap.snd (ContinuousMap.const _ 1)⟩)
    have e : g.comp (ContinuousMap.fst.prodMk (ContinuousMap.const (Circle × ℂ) (1 : ℂ))) =
        ContinuousMap.const _ 1 := ContinuousMap.ext fun q => by
      simp [g, hh (q.1, 1)]
    exact e ▸ hk
  obtain ⟨θ, hθ⟩ := Circle.exists_lift_of_nullhomotopic g hg
  have hA : IsPreconnected {q : Circle × ℂ | 1 ≤ ‖q.2‖} := by
    have e : {q : Circle × ℂ | 1 ≤ ‖q.2‖} = (fun x : ℝ × ℝ × ℝ =>
        (Circle.exp x.1, (x.2.1 : ℂ) * Circle.exp x.2.2)) '' univ ×ˢ Ici 1 ×ˢ univ := by
      refine Subset.antisymm (fun q hq => ⟨(Complex.arg q.1, ‖q.2‖, Complex.arg q.2),
        ⟨trivial, hq, trivial⟩, ?_⟩) ?_
      · exact Prod.ext (Circle.exp_arg _) (by simp)
      · rintro _ ⟨x, ⟨-, hx, -⟩, rfl⟩
        simpa [abs_of_nonneg (zero_le_one.trans (show 1 ≤ x.2.1 from hx))] using hx
    rw [e]
    exact (isPreconnected_univ.prod (isPreconnected_Ici.prod isPreconnected_univ)).image _
      (by fun_prop)
  have hθ1 : ∀ q : Circle × ℂ, 1 ≤ ‖q.2‖ → θ q = θ (1, 1) := fun q hq =>
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hA θ.continuous.continuousOn
      continuous_const.continuousOn (fun q hq => by simp [hθ, g, hh q hq, hh (1, 1)])
      (a := ((1, 1) : Circle × ℂ)) (by simp) rfl hq
  let t : Circle × ℂ → ℝ := fun q => (θ q - θ (1, 1)) / (2 * π)
  have ht : Continuous t := by fun_prop
  have htexp : ∀ q, Circle.exp (2 * π * t q) = (h q).1 * q.1⁻¹ := fun q => by
    rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_sub, hθ, hθ]
    simp [g, hh (1, 1)]
  have hu : ∀ p : ℂ × ℝ, Circle.exp (2 * π * p.2) = (unroll p).1 := fun p => rfl
  have hH : ∀ p, unroll ((h (unroll p)).2, p.2 + t (unroll p)) = h (unroll p) := fun p =>
    Prod.ext (by rw [← hu, mul_add, Circle.exp_add, htexp, hu, mul_left_comm, mul_inv_cancel,
      mul_one]) rfl
  let H : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun p => ((h (unroll p)).2, p.2 + t (unroll p))
      invFun := fun p => ((h.symm (unroll p)).2, p.2 - t (h.symm (unroll p)))
      left_inv := fun p => by
        simp only [hH, h.symm_apply_apply, add_sub_cancel_right]
        rfl
      right_inv := fun p => by
        have e : unroll ((h.symm (unroll p)).2, p.2 - t (h.symm (unroll p))) =
            h.symm (unroll p) :=
          Prod.ext (by simp [← hu, mul_sub, Circle.exp_sub, htexp]) rfl
        simp only [e, h.apply_symm_apply, sub_add_cancel]
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hH1 : ∀ p : ℂ × ℝ, 1 ≤ ‖p.1‖ → H p = p := fun p hp =>
    Prod.ext (congrArg Prod.snd (hh (unroll p) hp))
      (show p.2 + (θ (unroll p) - θ (1, 1)) / (2 * π) = p.2 by rw [hθ1 (unroll p) hp]; simp)
  -- the displacement
  obtain ⟨C, hC⟩ := ((isCompact_univ (X := Circle)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
      (f := fun q => (((h q).2 - q.2, t q) : ℂ × ℝ)) (by fun_prop)
  refine ⟨H, max C 0, hH, hH1, fun p => ?_⟩
  rcases le_total 1 ‖p.1‖ with hp | hp
  · simp [hH1 p hp]
  · refine (le_of_eq (congrArg norm ?_)).trans
      ((hC (unroll p) ⟨trivial, mem_closedBall_zero_iff.2 hp⟩).trans (le_max_left _ _))
    exact Prod.ext rfl (add_sub_cancel_left _ _)

end Manifold3.AxisGerm

end

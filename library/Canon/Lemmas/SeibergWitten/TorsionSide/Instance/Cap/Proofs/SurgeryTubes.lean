/-
The solid tori of a surgery gluing as tubes with the two circles exchanged.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Surgery.Tube

/-!
# The solid tori of a surgery gluing

A parametrised solid torus which, off its core, is a tube of the link with the two circles
exchanged by an integral matrix agrees with the solid torus of the gluing up to the same change
of coordinates, on the core as well.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_apply_eq_of_exchanged`: the comparison.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Canon.Link.IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {L : Canon.Link} {o : Canon.ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {n : ℕ} (g : L.IsSurgeryGluing o τ ψ σ)
  (e : Fin n ≃ Fin L.numComponents)

/-- **A solid torus of a surgery gluing** is any continuous one that is, off the core, the tube
with the circles exchanged, up to the turning along the core. -/
theorem exists_apply_eq_of_exchanged (i : Fin n) {F : Circle × ℂ → M} (hF : Continuous F)
    (h : ∃ s : ℤ, ∀ t θ u : ℝ, F (Circle.exp t, Real.exp (-u) • (Circle.exp θ : ℂ)) =
      ψ ((Knot.Tube.ofPeriodOne g.tubes e).toSphere i
        (s * t + θ, Real.exp (-u) • (Circle.exp (-t) : ℂ)))) :
    ∃ s : ℤ, ∀ (t : ℝ) (z : ℂ),
      σ (e i) (t, z) = F (Circle.exp (-(2 * Real.pi * t)), z * Canon.unitPoint (s * t)) := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, fun t => congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    (continuous_iff_continuousAt.2 fun z =>
      (g.solid_localDiffeomorph (e i) (t, z)).contMDiffAt.continuousAt.comp
        (by fun_prop : ContinuousAt (fun z : ℂ => (t, z)) z))
    (hF.comp (by fun_prop)) fun z hz => ?_)⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hz' : z = (‖z‖ : ℂ) * Canon.unitPoint (Complex.arg z / (2 * Real.pi)) := by
    rw [Canon.unitPoint, mul_div_cancel₀ _ (by positivity), Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]
  show σ (e i) (t, z) = F (_, _)
  rw [hz', g.gluing _ _ _ _ hr]
  have key := h (-(2 * Real.pi * t)) (2 * Real.pi * (Complex.arg z / (2 * Real.pi) + s * t))
    (-Real.log ‖z‖)
  rw [neg_neg, Real.exp_log hr, neg_neg, Complex.real_smul, Complex.real_smul] at key
  refine Eq.trans ?_ (key.symm.trans (congrArg F (Prod.ext rfl ?_)))
  · refine congrArg ψ ?_
    show Canon.toSphereThree _ = Knot.stereoInv (τ (e i) ((2 * Real.pi)⁻¹ *
      (s * -(2 * Real.pi * t) + 2 * Real.pi * (Complex.arg z / (2 * Real.pi) + s * t)), _))
    rw [Knot.toSphereThree_eq_stereoInv]
    refine congrArg Knot.stereoInv (congrArg (τ (e i)) (Prod.ext ?_ rfl))
    show Complex.arg z / (2 * Real.pi) = _
    field_simp
    ring
  · simp only [mul_assoc, Canon.unitPoint, Circle.coe_exp, ← Complex.exp_add]
    push_cast
    ring_nf

end Canon.Link.IsSurgeryGluing

end

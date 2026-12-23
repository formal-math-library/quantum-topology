import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelSign
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Circles

/-!
# The sign of a crossing at a handle

Where a curve crosses the meridian of a letter along the first handle coordinate, the meridian
followed by the curve is a positive frame of the surface exactly when the sign of the letter times
the speed of the curve is positive.

## Main results

* `Canon.SurgeryDiagram.isPositiveFrame_iff_of_crossing`.
-/

noncomputable section

open Set Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurgeryDiagram

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

/-- The velocity in space of a velocity `d` at a point `P` of the strip. -/
def stripVelocity (P d : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let θ := 2 * Real.pi * (P.1 / w.length)
  let R := Real.exp (-P.2.1)
  let k := 2 * Real.pi * (d.1 / w.length)
  !₂[R * -d.2.1 * Real.cos θ + R * (-Real.sin θ * k),
    R * -d.2.1 * Real.sin θ + R * (Real.cos θ * k), d.2.2]

omit [NeZero w.length] in
theorem hasDerivAt_stripPoint_comp {c : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {t : ℝ}
    (hc : HasDerivAt c d t) :
    HasDerivAt (fun s => stripPoint w (c s)) (stripVelocity w (c t) d) t := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_components hc
  have hθ : HasDerivAt (fun s => 2 * Real.pi * ((c s).1 / w.length))
      (2 * Real.pi * (d.1 / w.length)) t := (h1.div_const _).const_mul _
  have hcd : HasDerivAt (fun s => fun i : Fin 3 => stripPoint w (c s) i)
      (fun i => stripVelocity w (c t) d i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [stripPoint, StrandSystem.sweep, stripVelocity] using h2.fun_neg.exp.fun_mul hθ.cos
    · simpa [stripPoint, StrandSystem.sweep, stripVelocity] using h2.fun_neg.exp.fun_mul hθ.sin
    · simpa [stripPoint, StrandSystem.sweep, stripVelocity] using h3
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    hcd

omit [NeZero w.length] in
/-- The handle coordinates of a letter are positive. -/
theorem det_stripVelocity (P : ℝ × ℝ × ℝ) (ε s a b e : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![stripVelocity w P (-(ε * a) * s, a * s, 0), stripVelocity w P (b * s, ε * b * s, 0),
        stripVelocity w P (0, 0, -(e * s))] =
      (1 + ε ^ 2) * (Real.exp (-P.2.1) ^ 2 * (2 * Real.pi / w.length) * s ^ 3) * (a * b * e) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, stripVelocity]
  linear_combination (1 + ε ^ 2) * (Real.exp (-P.2.1) ^ 2 * (2 * Real.pi / w.length) * s ^ 3) *
    (a * b * e) * Real.sin_sq_add_cos_sq (2 * Real.pi * (P.1 / w.length))

omit [NeZero w.length] in
theorem hasDerivAt_toStrip {k : ℤ} {c : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {t : ℝ} [NeZero w.length]
    (hc : HasDerivAt c d t) :
    HasDerivAt (fun s => toStrip w k (c s))
      (handleScale * (d.1 - handleSign (codeWord w) (codeStep w k) * d.2.1),
        handleScale * (handleSign (codeWord w) (codeStep w k) * d.1 + d.2.1),
        handleScale * d.2.2) t := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_components hc
  exact ((((h1.fun_sub (h2.const_mul _)).const_mul handleScale).const_add _).prodMk
    (((((h1.const_mul _).fun_add h2).const_mul handleScale).const_add _).prodMk
      (h3.const_mul handleScale)))

/-- Downwards from the plane near a crossing the function of the surface increases. -/
theorem fderiv_surfaceFun_down (t : Fin (codeWord w).length) {W : ℝ} (hW : W ^ 2 ≤ 3 / 10) :
    fderiv ℝ (surfaceFun w) (stripPoint w (toStrip w (t : ℕ) (0, W, 0)))
      (stripVelocity w (toStrip w (t : ℕ) (0, W, 0)) (0, 0, -(1 * handleScale))) = handleScale := by
  have hc : HasDerivAt (fun s : ℝ => ((0 : ℝ), W, -s)) (0, 0, -1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_neg' (0 : ℝ)))
  have hs := hasDerivAt_stripPoint_comp w (hasDerivAt_toStrip w (k := (t : ℕ)) hc)
  simp only [neg_zero, mul_zero, sub_zero, add_zero, mul_neg_one] at hs
  have hd := ((contDiff_surfaceFun w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hs
  simp only [neg_zero] at hd
  rw [one_mul]
  refine hd.unique (((hasDerivAt_id' (0 : ℝ)).const_mul handleScale).congr_deriv
    (mul_one _) |>.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show (-(1 / 32) : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 32 by norm_num)] with s hs
  have hW1 : |W| ≤ 1 := by rw [← abs_one]; exact sq_le_sq.1 (by linarith)
  show surfaceFun w (stripPoint w (toStrip w (t : ℕ) (0, W, -s))) = handleScale * s
  rw [← handlePoint_eq, surfaceFun_handlePoint w t ⟨by simp; linarith,
    by simp [abs_lt]; constructor <;> linarith [hs.1, hs.2]⟩,
    bump_sub_eq (show W ^ 2 ≤ 2 by linarith), potential_eq_self_of_le (by
      show -s + W ^ 2 ≤ 3 / 8
      linarith [hs.1])]
  ring

section Crossing

variable {α β : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet} {t : Fin (codeWord w).length}
  {cα cβ : ℝ → ℝ × ℝ × ℝ} {θ η d e W : ℝ}
  (hα : (fun s => RegularFunction.incl (α s)) =ᶠ[𝓝 θ]
    fun s => stripPoint w (toStrip w (t : ℕ) (cα s)))
  (hβ : (fun s => RegularFunction.incl (β s)) =ᶠ[𝓝 η]
    fun s => stripPoint w (toStrip w (t : ℕ) (cβ s)))
  (hαd : HasDerivAt cα (0, d, 0) θ) (hβd : HasDerivAt cβ (e, 0, 0) η)
  (hαW : cα θ = (0, W, 0)) (hβW : cβ η = (0, W, 0))
include hα hβ hαW hβW

/-- The two curves meet at the crossing. -/
theorem eq_of_crossing : α θ = β η :=
  RegularFunction.isEmbedding_incl.injective
    (hα.self_of_nhds.trans (Eq.trans (by simp [hαW, hβW]) hβ.self_of_nhds.symm))

include hαd hβd

/-- The two velocities with the direction downwards span a volume of the sign of `d * e`. -/
theorem exists_det_of_crossing :
    ∃ K : ℝ, 0 < K ∧ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![deriv (fun s => RegularFunction.incl (α s)) θ, deriv (fun s => RegularFunction.incl (β s)) η,
        stripVelocity w (toStrip w (t : ℕ) (0, W, 0)) (0, 0, -(1 * handleScale))] = K * (d * e) := by
  set P := toStrip w (t : ℕ) (0, W, 0)
  set ε := handleSign (codeWord w) t
  have hvα : deriv (fun s => RegularFunction.incl (α s)) θ =
      stripVelocity w P (-(ε * d) * handleScale, d * handleScale, 0) := by
    refine (((hasDerivAt_stripPoint_comp w
      (hasDerivAt_toStrip w (k := (t : ℕ)) hαd)).congr_deriv ?_).congr_of_eventuallyEq hα).deriv
    rw [hαW, codeStep_natCast]
    congr 2 <;> [ring; (congr 1 <;> ring)]
  have hvβ : deriv (fun s => RegularFunction.incl (β s)) η =
      stripVelocity w P (e * handleScale, ε * e * handleScale, 0) := by
    refine (((hasDerivAt_stripPoint_comp w
      (hasDerivAt_toStrip w (k := (t : ℕ)) hβd)).congr_deriv ?_).congr_of_eventuallyEq hβ).deriv
    rw [hβW, codeStep_natCast]
    congr 2 <;> [ring; (congr 1 <;> ring)]
  have hL : (0 : ℝ) < w.length := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨(1 + ε ^ 2) * (Real.exp (-P.2.1) ^ 2 * (2 * Real.pi / w.length) * handleScale ^ 3),
    mul_pos (by positivity) (mul_pos (mul_pos (pow_pos (Real.exp_pos _) 2)
      (div_pos (by positivity) hL)) (pow_pos handleScale_pos 3)), ?_⟩
  rw [hvα, hvβ, det_stripVelocity, mul_one]

/-- The sign of a crossing with the meridian of a letter. -/
theorem isPositiveFrame_iff_of_crossing {C : (surfaceFunction w).LevelCollar}
    {o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet}
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C.toFun) (hW : W ^ 2 ≤ 3 / 10) :
    IsPositiveFrame (o.orient (α θ))
        (![α.velocity θ, β.velocity η] ∘ Fin.cast finrank_euclideanSpace_fin) ↔ 0 < d * e := by
  obtain ⟨K, hK, hdet⟩ := exists_det_of_crossing w hα hβ hαd hβd hαW hβW
  have hN : 0 < fderiv ℝ (surfaceFunction w).toFun (RegularFunction.incl (α θ))
      (stripVelocity w (toStrip w (t : ℕ) (0, W, 0)) (0, 0, -(1 * handleScale))) := by
    have hp : RegularFunction.incl (α θ) = stripPoint w (toStrip w (t : ℕ) (0, W, 0)) :=
      hα.self_of_nhds.trans (by simp [hαW])
    rw [hp]
    exact (fderiv_surfaceFun_down w t hW).symm ▸ handleScale_pos
  have hvβ : differential (𝓡 2) (𝓡 3) RegularFunction.incl (α θ) (β.velocity η) =
      deriv (fun s => RegularFunction.incl (β s)) η := by
    rw [eq_of_crossing w hα hβ hαW hβW, RegularFunction.differential_incl_velocity]
  rw [C.isPositiveFrame_iff ho (α θ) _ _ hN, hvβ, RegularFunction.differential_incl_velocity, hdet]
  exact mul_pos_iff_of_pos_left hK

/-- Curves which cross with nonzero speeds cross transversely. -/
theorem span_velocity_of_crossing (hd : d ≠ 0) (he : e ≠ 0) :
    Submodule.span ℝ {α.velocity θ, β.velocity η} = ⊤ := by
  obtain ⟨K, hK, hdet⟩ := exists_det_of_crossing w hα hβ hαd hβd hαW hβW
  have hli := (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2
    (isUnit_iff_ne_zero.2 (hdet ▸ mul_ne_zero hK.ne' (mul_ne_zero hd he)))).1
  refine RegularFunction.span_velocity_eq_top (eq_of_crossing w hα hβ hαW hβW) ?_
  have h2 := hli.comp ![(0 : Fin 3), 1] (by decide)
  rw [← FinVec.map_eq] at h2
  exact h2

end Crossing

end Canon.SurgeryDiagram

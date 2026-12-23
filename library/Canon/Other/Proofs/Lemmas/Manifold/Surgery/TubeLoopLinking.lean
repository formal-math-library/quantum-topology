import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking

/-!
# The linking numbers of the two families of loops in a thin tube

The circles of the discs of a positive tube of a framed link link its core once and the other
components not at all, the longitudes link the components as the linking matrix says, and a closed
curve that misses a thin tube links the circles zero times and the longitudes as the core.

## Main results

* `Canon.Link.IsOpenTubeFamily.linkingNumber_discCircle`
* `Canon.Link.IsOpenTubeFamily.linkingNumber_discCircle_of_notMem`
* `Canon.Link.IsOpenTubeFamily.linkingNumber_longitude_of_notMem`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

namespace Link.IsOpenTubeFamily

open SolidTorus (coverManifoldOrientation)
open GridPolygon (linkingNumber_eq_of_deformation)

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {i j : Fin L.numComponents} {c : ℝ → EuclideanSpace ℝ (Fin 3)} {δ r : ℝ}

/-- The circle of radius `r` in a disc of a positive tube links the core once and no other
component. -/
theorem linkingNumber_discCircle (h : L.IsOpenTubeFamily τ)
    (hp : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) 0)
    (hr : 0 < r) (hd : AreDisjointLoops (fun t => τ i (0, r * unitPoint t)) (L.curve j)) :
    Canon.linkingNumber hd = if j = i then 1 else 0 := by
  let R : ℝ → ℝ := fun u => 1 + (projIcc 0 1 zero_le_one u : ℝ) * (r - 1)
  have hR : ∀ u, 0 < R u := fun u => by
    obtain ⟨v, hv⟩ : ∃ v : Icc (0 : ℝ) 1, v = projIcc 0 1 zero_le_one u := ⟨_, rfl⟩
    have := v.2.1
    have := v.2.2
    simp only [R, ← hv]
    rcases v.2.2.eq_or_lt with hv₁ | hv₁
    · rw [hv₁]; linarith
    · nlinarith [mul_nonneg v.2.1 hr.le]
  rw [← h.linkingNumber_tubeMeridian_of_positive hp (h.areDisjointLoops_tubeMeridian i j),
    ← linkingNumber_comm hd, ← linkingNumber_comm (h.areDisjointLoops_tubeMeridian i j)]
  symm
  refine linkingNumber_eq_of_deformation (h.areDisjointLoops_tubeMeridian i j).symm hd.symm
    (H := fun u t => τ i (0, (R u : ℂ) * unitPoint t)) ?_
    (fun u => by rw [show unitPoint 1 = unitPoint 0 by
      simpa using unitPoint_add_one 0]) (fun t => by simp [R]) (fun t => by simp [R])
    fun u t s e => ?_
  · exact (h.smooth i).continuous.comp (continuous_const.prodMk
      ((Complex.continuous_ofReal.comp ((continuous_const.add ((continuous_subtype_val.comp
        continuous_projIcc).mul continuous_const)).comp continuous_fst)).mul
        ((show Continuous unitPoint by unfold unitPoint; fun_prop).comp continuous_snd)))
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hR u).ne') (Circle.coe_ne_zero _)
      (h.eq_imp i j _ _ (e.symm.trans (h.core j s).symm)).2.1

/-- A closed curve off a thin tube does not link the circles in its discs. -/
theorem linkingNumber_discCircle_of_notMem (h : L.IsOpenTubeFamily τ) (hr : 0 < r) (hrδ : r < δ)
    (hoff : ∀ t z, ‖z‖ < δ → ∀ s, c s ≠ τ i (t, z))
    (hd : AreDisjointLoops (fun t => τ i (0, r * unitPoint t)) c) :
    Canon.linkingNumber hd = 0 := by
  let R : ℝ → ℝ := fun u => (1 - (projIcc 0 1 zero_le_one u : ℝ)) * r
  have hR : ∀ u, |R u| < δ := fun u => by
    obtain ⟨v, hv⟩ : ∃ v : Icc (0 : ℝ) 1, v = projIcc 0 1 zero_le_one u := ⟨_, rfl⟩
    have := v.2.1
    have := v.2.2
    simp only [R, ← hv, abs_of_nonneg (mul_nonneg (sub_nonneg.2 v.2.2) hr.le)]
    nlinarith
  have h0 : AreDisjointLoops c fun _ : ℝ => τ i (0, 0) :=
    { contDiff_left := hd.contDiff_right
      contDiff_right := contDiff_const
      periodic_left := hd.periodic_right
      periodic_right := fun _ => rfl
      apply_ne := fun s _ => hoff 0 0 (by simpa using hr.trans hrδ) s }
  rw [← linkingNumber_comm hd, linkingNumber_eq_of_deformation hd.symm h0
    (H := fun u t => τ i (0, (R u : ℂ) * unitPoint t))
    ((h.smooth i).continuous.comp (continuous_const.prodMk
      ((Complex.continuous_ofReal.comp (((continuous_const.sub (continuous_subtype_val.comp
        continuous_projIcc)).mul continuous_const).comp continuous_fst)).mul
        ((show Continuous unitPoint by unfold unitPoint; fun_prop).comp continuous_snd))))
    (fun u => by rw [show unitPoint 1 = unitPoint 0 by simpa using unitPoint_add_one 0])
    (fun t => by simp [R]) (fun t => by simp [R]) fun u t s => hoff _ _ (by
      simpa [Real.norm_eq_abs, unitPoint, Circle.coe_exp, Complex.norm_exp] using hR u) s]
  obtain ⟨θ, hθ, hl, hlk⟩ := GridPolygon.exists_lift_solidAngle h0
  have := lift_sub_eq hθ (η := fun _ : ℝ => θ 0) continuous_const
    (fun t => (hl t).trans (hl 0).symm) 1 0
  rw [hlk] at this
  simpa using this

/-- A closed curve off a thin tube links its longitudes as it links the core. -/
theorem linkingNumber_longitude_of_notMem (h : L.IsOpenTubeFamily τ) (hr : 0 < r) (hrδ : r < δ)
    (hoff : ∀ t z, ‖z‖ < δ → ∀ s, c s ≠ τ i (t, z))
    (hd : AreDisjointLoops (fun t => τ i (t, (r : ℂ))) c)
    (hc : AreDisjointLoops (L.curve i) c) :
    Canon.linkingNumber hd = Canon.linkingNumber hc := by
  let R : ℝ → ℝ := fun u => (1 - (projIcc 0 1 zero_le_one u : ℝ)) * r
  have hR : ∀ u, |R u| < δ := fun u => by
    obtain ⟨v, hv⟩ : ∃ v : Icc (0 : ℝ) 1, v = projIcc 0 1 zero_le_one u := ⟨_, rfl⟩
    have := v.2.1
    have := v.2.2
    simp only [R, ← hv, abs_of_nonneg (mul_nonneg (sub_nonneg.2 v.2.2) hr.le)]
    nlinarith
  rw [← linkingNumber_comm hd, ← linkingNumber_comm hc]
  exact linkingNumber_eq_of_deformation hd.symm hc.symm (H := fun u t => τ i (t, (R u : ℂ)))
    ((h.smooth i).continuous.comp (continuous_snd.prodMk (Complex.continuous_ofReal.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).mul
        continuous_const).comp continuous_fst))))
    (fun u => by simpa using h.periodic i 0 (R u : ℂ)) (fun t => by simp [R])
    (fun t => by simp [R, h.core]) fun u t s => hoff _ _ (by
      simpa [Real.norm_eq_abs] using hR u) s

end Link.IsOpenTubeFamily

end Canon

end

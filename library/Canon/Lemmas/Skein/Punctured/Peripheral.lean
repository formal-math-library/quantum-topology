/-
Peripheral loops of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.PeripheralBand
import Canon.Lemmas.Surface.PeripheralLift

/-!
# Peripheral loops of the once-punctured torus

The loop round the puncture which is covered by the circle `Skein.Punctured.punctureLoop` of the
plane is a peripheral loop of the once-punctured torus.  Conversely, every peripheral loop whose
vertical band is a framed link is a smooth simple closed curve
(`Skein.Punctured.exists_smooth_circle`), and its lift to the plane closes up, because the loop
bounds a disc in the torus (`Surface.IsPeripheralLoop.lift_closed`).

## Main results

* `Skein.Punctured.isPeripheralLoop_pSet_punctureLoop`: the standard loop is peripheral.
* `Skein.Punctured.exists_isPLoop_of_isPeripheralLoop`: a peripheral loop with a framed
  vertical band is covered by a lifted simple closed curve which closes up in the plane.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The covering of the torus by the plane sends the point of parameter `s` of the circle round
the origin to the image of the point `exp (2πis)` of the unit circle under the chart
`Torus.discMap`. -/
theorem pexp_punctureLoop (s : ℝ) :
    pexp (punctureLoop s) = Torus.discMap (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [pexp, punctureLoop, smul_smul, mul_one_div_cancel hpi, one_smul, Torus.discMap,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The point of parameter `s` of the loop round the puncture is the image of the point
`exp (2πis)` of the unit circle under the chart `Torus.discMap` of the torus. -/
theorem coe_proj_punctureLoop (s : ℝ) :
    (proj (punctureLoop s) : Circle × Circle) =
      Torus.discMap (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) := by
  have hz : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  have hmem : pexp (punctureLoop s) ∈ Surface.puncturedTorus := by
    rw [pexp_punctureLoop]
    exact fun h => Complex.exp_ne_zero _ ((Torus.discMap_eq_one_iff hz).1 h)
  rw [proj, dif_pos hmem]
  exact pexp_punctureLoop s

/-- The loop covered by the circle round the origin is peripheral. -/
theorem isPeripheralLoop_pSet_punctureLoop : Surface.IsPeripheralLoop (pSet ![punctureLoop]) := by
  refine ⟨Torus.puncturedDiscMap, Torus.isClosedEmbedding_puncturedDiscMap,
    Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    refine mem_iUnion.2 ⟨0, Complex.arg (z : ℂ) / (2 * Real.pi), Subtype.ext ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hexp : Complex.exp ((Complex.arg (z : ℂ) : ℝ) * Complex.I) = (z : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rwa [hz, Complex.ofReal_one, one_mul] at h
    change (proj (punctureLoop (Complex.arg (z : ℂ) / (2 * Real.pi))) : Circle × Circle) =
      Torus.discMap (z : ℂ)
    rw [coe_proj_punctureLoop, mul_div_cancel₀ _ hpi, hexp]
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    have hn : ‖Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    refine ⟨⟨Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), ?_, Complex.exp_ne_zero _⟩, hn,
      Subtype.ext ?_⟩
    · rw [mem_closedBall_zero_iff, hn]
    · rw [Matrix.cons_val_fin_one]
      exact (coe_proj_punctureLoop s).symm

/-- A peripheral loop whose vertical band is a framed link is covered by a lifted simple closed
curve which closes up in the plane. -/
theorem exists_isPLoop_of_isPeripheralLoop {C : Set Surface.puncturedTorus}
    (hC : Surface.IsPeripheralLoop C)
    (hb : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ),
      IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ C ×ˢ Icc (-1 : ℝ) 1 = bandSet b) :
    ∃ c : ℝ → ℝ × ℝ, IsPLoop c 0 ∧ pSet ![c] = C := by
  obtain ⟨σ, hσ, hper, hder, hinj, hrange⟩ := exists_smooth_circle hC hb
  obtain ⟨c, w, hc, hoff, hproj, hshift⟩ := exists_lift hσ hper
  have hfun : (fun s => proj (c s)) = σ := funext hproj
  have hcoe : ∀ s, (σ s : Circle × Circle) =
      (Circle.exp (2 * Real.pi * (c s).1), Circle.exp (2 * Real.pi * (c s).2)) := fun s => by
    rw [← hproj s, coe_proj_of_notMem (hoff s), pexp, SmoothCover.torus_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  -- the lift closes up, because the loop bounds a disc in the torus
  obtain ⟨h1, h2⟩ := hC.lift_closed (c := fun s => (σ s : Circle × Circle))
    (continuous_subtype_val.comp hσ.continuous) (by rw [← hper 0, zero_add])
    (fun t => ⟨σ t, by rw [← hrange]; exact mem_range_self t, rfl⟩)
    (a := fun s => 2 * Real.pi * (c s).1) (b := fun s => 2 * Real.pi * (c s).2)
    (continuous_const.mul (continuous_fst.comp hc.continuous))
    (continuous_const.mul (continuous_snd.comp hc.continuous)) hcoe
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h3 := hshift 0
  rw [zero_add] at h3
  have hw1 : (w.1 : ℝ) = 0 := by
    have h4 : (c 1).1 = (c 0).1 := mul_left_cancel₀ hpi h1
    rw [h3] at h4
    simpa using h4
  have hw2 : (w.2 : ℝ) = 0 := by
    have h4 : (c 1).2 = (c 0).2 := mul_left_cancel₀ hpi h2
    rw [h3] at h4
    simpa using h4
  refine ⟨c, ⟨hc, fun s => ?_, fun s => ?_, hoff, fun s s' h => ?_⟩, ?_⟩
  · rw [hshift s, hw1, hw2]
    simp
  · exact (injective_mfderiv_proj_comp_iff hc hoff s).1 (by rw [hfun]; exact hder s)
  · exact hinj s s' (by
      rw [← hproj s, ← hproj s']
      exact (proj_eq_proj_iff (hoff s) (hoff s')).2 h)
  · rw [← hrange, ← hfun]
    ext x
    simp only [pSet, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨s, by rw [Matrix.cons_val_fin_one]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨0, s, rfl⟩

end Skein.Punctured

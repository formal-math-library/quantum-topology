/-
Holomorphic maps of the torus of the three-sphere carry lines to lines.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordFinger
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Holomorphic maps of the torus

A holomorphic map of the torus of two angles to itself lifts to an entire function.  Its differences
are periodic, so they are constant and the lift is affine.  Hence lines go to lines, and no
injective one carries the longitude or the meridian to its finger, the graph of a cosine.

## Main results

* `StatementNotions.TorusLines.exists_line`: lines go to lines.
* `StatementNotions.TorusLines.image_longitude_ne`, `StatementNotions.TorusLines.image_meridian_ne`: the
  fingers are no images of the two circles.
-/

open FloerAnalysis.CliffordFinger HeegaardFloer HeegaardFloer.TorusSphereMaps Set

open HeegaardFloer.AngleTorus (proj)

open scoped Manifold ContDiff Topology Real

namespace StatementNotions.TorusLines

/-- The projection of the plane is holomorphic. -/
theorem mdifferentiable_proj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) proj := fun z => by
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (proj z) z (mem_chart_source ℂ _)
  exact mdifferentiableAt_iff_target.2 ⟨AngleTorus.continuous_proj.continuousAt,
    ((differentiableAt_id.add_const c).congr_of_eventuallyEq hc).mdifferentiableAt⟩

/-- A holomorphic map of the torus lifts to an entire function. -/
theorem exists_lift {h : AngleTorus → AngleTorus} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, proj (F z) = h (proj z) := by
  have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (h ∘ proj) := contMDiffOn_univ.1
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
      (hh.comp mdifferentiable_proj).mdifferentiableOn)
  obtain ⟨F, hF, hFh⟩ := exists_entire_lift
    (u := fun z => TorusModel.symmDiffeomorph fun _ => h (proj z)) fun z =>
    (TorusModel.symmDiffeomorph.contMDiff.contMDiffAt.comp z
      (TorusModel.contMDiffAt_const_pi (hf z))).mdifferentiableAt (by simp)
  exact ⟨F, hF, fun z => congrFun (TorusModel.mk_injective (hFh z)) 0⟩

/-- Two lifts of a map to the torus differ by a constant. -/
theorem sub_eq_sub {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ z, proj (F z) = proj (G z)) (z w : ℂ) : F z - G z = F w - G w := by
  have h1 : ∀ z, Circle.exp (F z - G z).re = 1 := fun z => by
    rw [Complex.sub_re, Circle.exp_sub]
    exact div_eq_one.2 (congrArg Prod.fst (h z))
  have h2 : ∀ z, Circle.exp (F z - G z).im = 1 := fun z => by
    rw [Complex.sub_im, Circle.exp_sub]
    exact div_eq_one.2 (congrArg Prod.snd (h z))
  exact Complex.ext
    (Circle.isCoveringMap_exp.const_of_comp (g := fun z => (F z - G z).re)
      (Complex.continuous_re.comp (hF.sub hG)) (fun a b => (h1 a).trans (h1 b).symm) z w)
    (Circle.isCoveringMap_exp.const_of_comp (g := fun z => (F z - G z).im)
      (Complex.continuous_im.comp (hF.sub hG)) (fun a b => (h2 a).trans (h2 b).symm) z w)

/-- Periods do not change the point of the torus. -/
theorem proj_add_sub {z z₀ : ℂ} (h : proj z = proj z₀) (w : ℂ) : proj (w + (z - z₀)) = proj w := by
  have h1 : Circle.exp z.re = Circle.exp z₀.re := congrArg Prod.fst h
  have h2 : Circle.exp z.im = Circle.exp z₀.im := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · show Circle.exp (w + (z - z₀)).re = Circle.exp w.re
    simp [h1]
  · show Circle.exp (w + (z - z₀)).im = Circle.exp w.im
    simp [h2]

/-- The lift of a holomorphic map of the torus is affine: its differences are periodic, so they are
constant. -/
theorem apply_add_sub {h : AngleTorus → AngleTorus} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hh : ∀ z, proj (F z) = h (proj z)) (z w : ℂ) : F (z + w) - F z = F w - F 0 := by
  have hper : ∀ {z z₀ : ℂ}, proj z = proj z₀ → F (z + w) - F z = F (z₀ + w) - F z₀ := by
    intro z z₀ hz
    have key := sub_eq_sub (F := fun u => F (u + (z - z₀))) (G := F)
      (hF.continuous.comp (continuous_add_const _)) hF.continuous
      (fun u => by rw [hh, hh, proj_add_sub hz]) (z₀ + w) z₀
    simp only [add_sub_cancel, show z₀ + w + (z - z₀) = z + w by ring] at key
    linear_combination key
  have hbdd : Bornology.IsBounded (range fun z => F (z + w) - F z) := by
    refine (((isCompact_Icc (a := -π) (b := π)).reProdIm (isCompact_Icc (a := -π) (b := π))).image
      ((hF.continuous.comp (continuous_add_const w)).sub hF.continuous)).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨(Circle.exp z.re : ℂ).arg, (Circle.exp z.im : ℂ).arg⟩,
      ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, (Complex.neg_pi_lt_arg _).le,
        Complex.arg_le_pi _⟩, hper (Prod.ext (Circle.exp_arg _) (Circle.exp_arg _))⟩
  have := ((hF.comp (differentiable_id.add_const w)).sub hF).apply_eq_apply_of_bounded hbdd z 0
  simpa using this

/-- **Holomorphic maps of the torus carry lines to lines.** -/
theorem exists_line {h : AngleTorus → AngleTorus} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (a b : ℂ) :
    ∃ c d : ℂ, ∀ t : ℝ, h (proj (a + t • b)) = proj (c + t • d) := by
  obtain ⟨F, hF, hFh⟩ := exists_lift hh
  let f : ℂ →+ ℂ := AddMonoidHom.mk' (fun w => F w - F 0) fun z w => by
    linear_combination apply_add_sub hF hFh z w
  refine ⟨F a, F b - F 0, fun t => ?_⟩
  have key : F (t • b) - F 0 = t • (F b - F 0) :=
    map_real_smul f (hF.continuous.sub continuous_const) t b
  rw [← hFh, ← key]
  congr 1
  linear_combination apply_add_sub hF hFh a (t • b)

/-- A line on the graph of a cosine, in angles, is a point. -/
theorem eq_zero_of_exp_eq {r s p q : ℝ}
    (h : ∀ t : ℝ, Circle.exp (r + t * p) = Circle.exp (π + Real.cos (s + t * q))) :
    p = 0 ∧ q = 0 := by
  have hc : ∀ t, r + t * p - (π + Real.cos (s + t * q)) = r - (π + Real.cos s) := fun t => by
    have := Circle.isCoveringMap_exp.const_of_comp
      (g := fun t : ℝ => r + t * p - (π + Real.cos (s + t * q))) (by fun_prop) (fun a b => by
        rw [Circle.exp_sub, Circle.exp_sub, h, h, div_self', div_self']) t 0
    simpa using this
  have hp : p = 0 := by
    by_contra hp
    have h1 := hc (3 / p)
    rw [div_mul_cancel₀ _ hp] at h1
    linarith [Real.cos_le_one (s + 3 / p * q), Real.neg_one_le_cos s]
  refine ⟨hp, by_contra fun hq => ?_⟩
  subst hp
  have h1 := hc (-s / q)
  have h2 := hc ((π - s) / q)
  rw [div_mul_cancel₀ _ hq] at h1 h2
  simp only [add_neg_cancel, Real.cos_zero, add_sub_cancel, Real.cos_pi] at h1 h2
  linarith

/-- A point of the finger of the longitude. -/
theorem exp_eq_of_mem_finger {z : ℂ} {i : Fin (1 + 1 - 1)} (h : proj z ∈ range (finger i)) :
    Circle.exp z.re = Circle.exp (π + Real.cos z.im) := by
  obtain ⟨v, hv⟩ := h
  have h1 : Circle.exp (π + 1 * (v : ℂ).re) = Circle.exp z.re := congrArg Prod.fst hv
  have h2 : v = Circle.exp z.im := congrArg Prod.snd hv
  rw [← h1, h2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, one_mul]

/-- **The finger of the longitude** is not its image under an injective holomorphic map. -/
theorem image_longitude_ne {h : AngleTorus → AngleTorus} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hi : Function.Injective h) (i j : Fin (1 + 1 - 1)) :
    h '' range (upperCircle i) ≠ range (finger j) := by
  intro he
  obtain ⟨c, d, hcd⟩ := exists_line hh π Complex.I
  have hline : ∀ t : ℝ, proj (π + t • Complex.I) = upperCircle i (Circle.exp t) := fun t =>
    Prod.ext (congrArg Circle.exp (by simp)) (congrArg Circle.exp (by simp))
  obtain ⟨h1, h2⟩ := eq_zero_of_exp_eq (r := c.re) (s := c.im) (p := d.re) (q := d.im) fun t => by
    have := exp_eq_of_mem_finger (he.le ⟨_, ⟨Circle.exp t, rfl⟩, (hline t ▸ hcd t :)⟩)
    simpa using this
  have h3 : upperCircle i (Circle.exp π) = upperCircle i (Circle.exp 0) := hi (by
    rw [← hline, ← hline, hcd, hcd, show d = 0 from Complex.ext h1 h2, smul_zero, smul_zero])
  exact Circle.exp_pi_ne_one ((congrArg Prod.snd h3).trans Circle.exp_zero)

/-- **The finger of the meridian** is not its image under an injective holomorphic map. -/
theorem image_meridian_ne {h : AngleTorus → AngleTorus} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hi : Function.Injective h) (i j : Fin (1 + 1 - 1)) :
    h '' range (lowerCircle i) ≠ range (finger' j) := by
  intro he
  obtain ⟨c, d, hcd⟩ := exists_line hh (π * Complex.I) 1
  have hline : ∀ t : ℝ, proj (π * Complex.I + t • 1) = lowerCircle i (Circle.exp t) := fun t =>
    Prod.ext (congrArg Circle.exp (by simp)) (congrArg Circle.exp (by simp))
  obtain ⟨h1, h2⟩ := eq_zero_of_exp_eq (r := c.im) (s := c.re) (p := d.im) (q := d.re) fun t => by
    obtain ⟨v, hv⟩ := he.le ⟨_, ⟨Circle.exp t, rfl⟩, (hline t ▸ hcd t :)⟩
    have := exp_eq_of_mem_finger (z := ⟨(c + t • d).im, (c + t • d).re⟩) (i := j)
      ⟨v, congrArg swap hv⟩
    simpa using this
  have h3 : lowerCircle i (Circle.exp π) = lowerCircle i (Circle.exp 0) := hi (by
    rw [← hline, ← hline, hcd, hcd, show d = 0 from Complex.ext h2 h1, smul_zero, smul_zero])
  exact Circle.exp_pi_ne_one ((congrArg Prod.fst h3).trans Circle.exp_zero)

end StatementNotions.TorusLines

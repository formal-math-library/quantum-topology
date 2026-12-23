/-
The lemniscate of the half-plane: a smooth closed curve with nowhere vanishing velocity in the
interior of the half-plane which crosses itself, so that its image is not a simple closed curve.
-/
import Canon.Lemmas.SurfaceDiagram.RoundCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The lemniscate of the half-plane

The curve `t ↦ (2 + cos 2πt, sin 2πt cos 2πt)` of the closed half-plane `EuclideanHalfSpace 2`
is smooth, has period `1` and nowhere vanishing velocity, and lies in the interior of the
half-plane.  It passes twice through the point `(2, 0)` in each period, and its image, a figure
eight, is not a simple closed curve: without the point `(2, 0)` it falls into two pieces, while
a circle without a point is connected.  The file does not import the notions of
`Canon.Surface.SmoothMulticurve`: the lemniscate shows that the clause of a smooth simple closed
curve by which the parametrisation is injective modulo the integers cannot be left out.

## Main results

* `Skein.SurfaceDiagram.exists_param_lemniscate`: the lemniscate is the image of a smooth closed
  curve of period `1` with nowhere vanishing velocity in the interior of the half-plane.
* `Skein.SurfaceDiagram.lemniscate_eq`: it is the set of the points `(2 + cos t, sin t cos t)`.
* `Skein.SurfaceDiagram.not_isSimpleClosedCurve_lemniscate`: it is not a simple closed curve.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram

/-- The point of parameter `t` of the lemniscate of the half-plane: the point
`(2 + cos 2πt, sin 2πt cos 2πt)`. -/
def lemniscateParam (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[2 + Real.cos (2 * Real.pi * t),
      Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)], by
    have h := Real.neg_one_le_cos (2 * Real.pi * t)
    simp only [Matrix.cons_val_zero]
    linarith⟩

/-- The lemniscate of the half-plane: the figure eight with its crossing at the point `(2, 0)`,
the image of the curve `t ↦ (2 + cos 2πt, sin 2πt cos 2πt)`. -/
def lemniscate : Set (EuclideanHalfSpace 2) :=
  Set.range lemniscateParam

/-- The point of the plane under the point of parameter `t` of the lemniscate. -/
theorem lemniscateParam_val (t : ℝ) :
    (lemniscateParam t).1 =
      !₂[2 + Real.cos (2 * Real.pi * t),
        Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)] :=
  rfl

/-- The first coordinate of the point of parameter `t` of the lemniscate. -/
theorem lemniscateParam_apply_zero (t : ℝ) :
    (lemniscateParam t).1 0 = 2 + Real.cos (2 * Real.pi * t) :=
  rfl

/-- The parametrisation of the lemniscate is a smooth curve of the half-plane. -/
theorem contMDiff_lemniscateParam : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ lemniscateParam := by
  refine contMDiff_curve_halfSpace ?_
  simp only [lemniscateParam_val]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- The parametrisation of the lemniscate has period `1`. -/
theorem lemniscateParam_add_one (t : ℝ) : lemniscateParam (t + 1) = lemniscateParam t := by
  apply Subtype.ext
  rw [lemniscateParam_val, lemniscateParam_val, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The velocity of the parametrisation of the lemniscate vanishes nowhere: its derivative as a
curve of the half-plane is injective. -/
theorem injective_mfderiv_lemniscateParam (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) lemniscateParam t) := by
  intro (v : ℝ) (w : ℝ) hvw
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) lemniscateParam t :=
    contMDiff_lemniscateParam.mdifferentiableAt (by simp)
  have hg : ∀ i : Fin 2, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => x.1 i :=
    fun i => (EuclideanSpace.proj i).contDiff.contMDiff.comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 2))
  have h : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hs : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h
  have hc : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h
  have h0 := mul_eq_mul_of_mfderiv_curve_eq hγ ((hg 0).mdifferentiableAt (by simp))
    (c := fun s => 2 + Real.cos (2 * Real.pi * s)) (fun s => rfl) (hc.const_add 2) hvw
  have h1 := mul_eq_mul_of_mfderiv_curve_eq hγ ((hg 1).mdifferentiableAt (by simp))
    (c := fun s => Real.sin (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)) (fun s => rfl)
    (hs.mul hc) hvw
  beta_reduce at h1
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hpos : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have e0 : (v - w) * Real.sin (2 * Real.pi * t) = 0 := by
    have : 2 * Real.pi * ((v - w) * Real.sin (2 * Real.pi * t)) = 0 := by
      linear_combination (-1 : ℝ) * h0
    exact (mul_eq_zero.1 this).resolve_left hpos
  have e1 : (v - w) * (Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2) = 0 := by
    have : 2 * Real.pi *
        ((v - w) * (Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2)) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left hpos
  have e2 : v - w = (v - w) * (Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2) +
      2 * ((v - w) * Real.sin (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t) := by
    linear_combination (-(v - w)) * hsc
  rw [e0, e1, mul_zero, zero_mul, add_zero] at e2
  exact sub_eq_zero.1 e2

/-- The lemniscate lies in the interior of the half-plane. -/
theorem isInteriorPoint_lemniscateParam (t : ℝ) :
    (𝓡∂ 2).IsInteriorPoint (lemniscateParam t) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfSpace_iff,
    lemniscateParam_val]
  have h := Real.neg_one_le_cos (2 * Real.pi * t)
  simp only [Matrix.cons_val_zero]
  intro h0
  linarith

/-- The lemniscate is the image of a smooth closed curve of period `1` with nowhere vanishing
velocity in the interior of the half-plane. -/
theorem exists_param_lemniscate :
    ∃ γ : ℝ → EuclideanHalfSpace 2, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧ Set.range γ = lemniscate :=
  ⟨lemniscateParam, contMDiff_lemniscateParam, lemniscateParam_add_one,
    injective_mfderiv_lemniscateParam, isInteriorPoint_lemniscateParam, rfl⟩

/-- The lemniscate is the set of the points `(2 + cos t, sin t cos t)` of the half-plane. -/
theorem lemniscate_eq :
    lemniscate = {x : EuclideanHalfSpace 2 |
      ∃ t : ℝ, x.1 0 = 2 + Real.cos t ∧ x.1 1 = Real.sin t * Real.cos t} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨2 * Real.pi * s, rfl, rfl⟩
  · rintro ⟨t, h0, h1⟩
    refine ⟨t / (2 * Real.pi), Subtype.ext ?_⟩
    rw [lemniscateParam_val, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    ext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm

/-- A point of the lemniscate with first coordinate `2` is the crossing point, the point of
parameter `1 / 4`. -/
theorem lemniscateParam_eq_of_apply_zero_eq {t : ℝ} (h : (lemniscateParam t).1 0 = 2) :
    lemniscateParam t = lemniscateParam (1 / 4) := by
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rw [lemniscateParam_apply_zero] at h
    linarith
  have hq : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  apply Subtype.ext
  rw [lemniscateParam_val, lemniscateParam_val, hc, hq, mul_zero, mul_zero]

/-- The lemniscate is not a simple closed curve: without its crossing point it is not connected,
while a circle without a point is. -/
theorem not_isSimpleClosedCurve_lemniscate : ¬ Surface.IsSimpleClosedCurve lemniscate := by
  rintro ⟨γ, hγ, hr⟩
  have hmem : ∀ t, lemniscateParam t ∈ Set.range γ := fun t => hr ▸ Set.mem_range_self t
  obtain ⟨z₀, hz₀⟩ := hmem (1 / 4)
  have hpc : IsPreconnected (γ '' {z₀}ᶜ) :=
    (Circle.isPathConnected_compl_singleton z₀).isConnected.isPreconnected.image γ
      hγ.continuous.continuousOn
  have hcont : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hU : IsOpen {x : EuclideanHalfSpace 2 | x.1 0 < 2} := isOpen_lt hcont continuous_const
  have hV : IsOpen {x : EuclideanHalfSpace 2 | 2 < x.1 0} := isOpen_lt continuous_const hcont
  have hz₀2 : (γ z₀).1 0 = 2 := by
    rw [hz₀, lemniscateParam_apply_zero, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, add_zero]
  have hsub : γ '' {z₀}ᶜ ⊆ {x : EuclideanHalfSpace 2 | x.1 0 < 2} ∪ {x | 2 < x.1 0} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ : γ z ∈ lemniscate := hr ▸ Set.mem_range_self z
    rcases lt_trichotomy ((γ z).1 0) 2 with h | h | h
    · exact Or.inl h
    · exact absurd (hγ.injective (by
        rw [hz₀, ← ht]
        exact lemniscateParam_eq_of_apply_zero_eq (ht ▸ h))) hz
    · exact Or.inr h
  have hUne : (γ '' {z₀}ᶜ ∩ {x : EuclideanHalfSpace 2 | x.1 0 < 2}).Nonempty := by
    obtain ⟨z, hz⟩ := hmem (1 / 2)
    have h1 : (γ z).1 0 = 1 := by
      rw [hz, lemniscateParam_apply_zero, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
        Real.cos_pi]
      norm_num
    refine ⟨γ z, ⟨z, fun h => ?_, rfl⟩, ?_⟩
    · rw [Set.mem_singleton_iff.1 h, hz₀2] at h1
      norm_num at h1
    · show (γ z).1 0 < 2
      rw [h1]
      norm_num
  have hVne : (γ '' {z₀}ᶜ ∩ {x : EuclideanHalfSpace 2 | 2 < x.1 0}).Nonempty := by
    obtain ⟨z, hz⟩ := hmem 0
    have h1 : (γ z).1 0 = 3 := by
      rw [hz, lemniscateParam_apply_zero, mul_zero, Real.cos_zero]
      norm_num
    refine ⟨γ z, ⟨z, fun h => ?_, rfl⟩, ?_⟩
    · rw [Set.mem_singleton_iff.1 h, hz₀2] at h1
      norm_num at h1
    · show 2 < (γ z).1 0
      rw [h1]
      norm_num
  obtain ⟨x, -, hxU, hxV⟩ := hpc _ _ hU hV hsub hUne hVne
  exact lt_irrefl _ (lt_trans (show x.1 0 < 2 from hxU) (show 2 < x.1 0 from hxV))

end Skein.SurfaceDiagram

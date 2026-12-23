/-
A homeomorphism of the unit interval of class `C¹` whose derivative has a corner.
-/
import Canon.Lemmas.Triangulation.Interval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A triangulation of the unit interval of class `C¹` and not of class `C²`

The function `F (t) = ∫₀ᵗ (1 + |s - 1 / 2|) ds` is of class `C¹` with positive derivative
`1 + |t - 1 / 2|`, which is not differentiable at `1 / 2`.  So `t ↦ F (t) / F (1)` is a
homeomorphism of the unit interval of class `C¹` with positive derivative which is not of class
`C²`.

## Main statements

* `unitInterval.cornerPrimitive`: the function `F`; its derivative, regularity and monotonicity.
* `unitInterval.cornerHomeomorph`: the homeomorphism `t ↦ F (t) / F (1)` of the unit interval.
* `TriangulationB.eq_zero_of_hasMFDerivWithinAt_comp_coord`: a derivative of `(1 - t, t) ↦ φ (t)`
  within a closed face is injective on the directions of the face, when the derivative of `φ`
  does not vanish.
* `TriangulationB.differentiableAt_deriv_of_contMDiffOn_two`: if `(1 - t, t) ↦ φ (t)` is of class
  `C²` on the edge, the derivative of `φ` is differentiable in the open interval.
-/

open scoped Manifold
open Set AbstractSimplicialComplex

namespace unitInterval

/-- The function `t ↦ ∫₀ᵗ (1 + |s - 1 / 2|) ds`, a primitive of a positive continuous function
with a corner at `1 / 2`. -/
noncomputable def cornerPrimitive (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 + |s - 1 / 2|)

/-- The derivative of `F` at `t` is `1 + |t - 1 / 2|`. -/
theorem hasDerivAt_cornerPrimitive (t : ℝ) :
    HasDerivAt cornerPrimitive (1 + |t - 1 / 2|) t :=
  ((by fun_prop : Continuous fun s : ℝ => 1 + |s - 1 / 2|).integral_hasStrictDerivAt 0
    t).hasDerivAt

/-- The derivative of `F` is the function `t ↦ 1 + |t - 1 / 2|`. -/
theorem deriv_cornerPrimitive : deriv cornerPrimitive = fun t => 1 + |t - 1 / 2| :=
  funext fun t => (hasDerivAt_cornerPrimitive t).deriv

/-- The function `F` is of class `C¹`. -/
theorem contDiff_cornerPrimitive : ContDiff ℝ 1 cornerPrimitive := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_cornerPrimitive t).differentiableAt, ?_⟩
  rw [deriv_cornerPrimitive]
  fun_prop

/-- The function `F` is strictly increasing. -/
theorem strictMono_cornerPrimitive : StrictMono cornerPrimitive :=
  strictMono_of_deriv_pos fun t => by
    rw [deriv_cornerPrimitive]
    positivity

/-- The function `F` vanishes at `0`. -/
theorem cornerPrimitive_zero : cornerPrimitive 0 = 0 :=
  intervalIntegral.integral_same

/-- The value `F (1)` is positive. -/
theorem cornerPrimitive_one_pos : 0 < cornerPrimitive 1 := by
  rw [← cornerPrimitive_zero]
  exact strictMono_cornerPrimitive zero_lt_one

/-- The derivative of `F` is not differentiable at `1 / 2`. -/
theorem not_differentiableAt_deriv_cornerPrimitive :
    ¬ DifferentiableAt ℝ (deriv cornerPrimitive) (1 / 2) := by
  rw [deriv_cornerPrimitive]
  intro h
  have h1 : DifferentiableAt ℝ (fun t : ℝ => |t - 1 / 2|) (1 / 2) := by
    have := h.sub_const 1
    simpa using this
  have h2 : DifferentiableAt ℝ (fun t : ℝ => |(t + 1 / 2) - 1 / 2|) 0 := by
    have h3 : DifferentiableAt ℝ (fun t : ℝ => |t - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
      rwa [zero_add]
    exact h3.comp (0 : ℝ) ((differentiableAt_id).add_const (1 / 2))
  apply not_differentiableAt_abs_zero
  convert h2 using 2
  ring_nf

/-- The normalised primitive `t ↦ F (t) / F (1)` maps the unit interval to itself. -/
theorem cornerPrimitive_div_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cornerPrimitive t / cornerPrimitive 1 ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ cornerPrimitive t := by
    rw [← cornerPrimitive_zero]
    exact strictMono_cornerPrimitive.monotone ht.1
  have h1 : cornerPrimitive t ≤ cornerPrimitive 1 := strictMono_cornerPrimitive.monotone ht.2
  exact ⟨div_nonneg h0 cornerPrimitive_one_pos.le, (div_le_one cornerPrimitive_one_pos).2 h1⟩

/-- The homeomorphism `t ↦ F (t) / F (1)` of the unit interval, where
`F (t) = ∫₀ᵗ (1 + |s - 1 / 2|) ds`: it is of class `C¹` with positive derivative, and its
derivative has a corner at `1 / 2`. -/
noncomputable def cornerHomeomorph : unitInterval ≃ₜ unitInterval :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun t : unitInterval => (⟨cornerPrimitive t / cornerPrimitive 1,
        cornerPrimitive_div_mem t.2⟩ : unitInterval))
      ⟨fun a b hab => by
        have h := congrArg Subtype.val hab
        have h' : cornerPrimitive a = cornerPrimitive b := by
          have hne := cornerPrimitive_one_pos.ne'
          field_simp at h
          exact h
        exact Subtype.ext (strictMono_cornerPrimitive.injective h'),
      fun b => by
        have hcont : ContinuousOn cornerPrimitive (Icc (0 : ℝ) 1) :=
          contDiff_cornerPrimitive.continuous.continuousOn
        have hmem : (b : ℝ) * cornerPrimitive 1 ∈ Icc (cornerPrimitive 0) (cornerPrimitive 1) := by
          rw [cornerPrimitive_zero]
          exact ⟨mul_nonneg b.2.1 cornerPrimitive_one_pos.le,
            mul_le_of_le_one_left cornerPrimitive_one_pos.le b.2.2⟩
        obtain ⟨t, ht, hb⟩ := intermediate_value_Icc zero_le_one hcont hmem
        refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
        show cornerPrimitive t / cornerPrimitive 1 = b
        rw [hb, mul_div_assoc, div_self cornerPrimitive_one_pos.ne', mul_one]⟩)
    (by
      refine Continuous.subtype_mk ?_ _
      exact (contDiff_cornerPrimitive.continuous.comp continuous_subtype_val).div_const _)

/-- The value of the homeomorphism `t ↦ F (t) / F (1)`. -/
theorem coe_cornerHomeomorph (t : unitInterval) :
    (cornerHomeomorph t : ℝ) = cornerPrimitive t / cornerPrimitive 1 :=
  rfl

end unitInterval

namespace TriangulationB

/-- Let `g` be a map to the unit interval whose value on the closed face spanned by `s` of the
standard one-simplex is `φ` of the second coordinate, where `φ` has a non-zero derivative at
every point.  A derivative `L` of `g` within this face, at any of its points, is injective on
the directions of the face: a vector vanishing outside `s`, with coordinates of sum zero, which
`L` sends to zero, is zero. -/
theorem eq_zero_of_hasMFDerivWithinAt_comp_coord {s : Finset (Fin 2)} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, φ' t ≠ 0)
    {g : (Fin 2 → ℝ) → unitInterval} (hg : ∀ w ∈ closedFace s, (g w : ℝ) = φ (w 1))
    {y : Fin 2 → ℝ} (hy : y ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y →L[ℝ] TangentSpace (𝓡∂ 1) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) g (closedFace s) y L)
    {v : Fin 2 → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) (hLv : L v = 0) :
    v = 0 := by
  rw [Fin.sum_univ_two] at hsum
  by_cases h0 : (0 : Fin 2) ∈ s
  swap
  · have hv0 := hv 0 h0
    funext i
    fin_cases i
    · exact hv0
    · show v 1 = 0
      linarith
  by_cases h1 : (1 : Fin 2) ∈ s
  swap
  · have hv1 := hv 1 h1
    funext i
    fin_cases i
    · show v 0 = 0
      linarith
    · exact hv1
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ closedFace s, z 1 - y 1 ≠ 0 := by
    by_cases hy1 : y 1 = 0
    · exact ⟨Pi.single 1 1, single_mem_closedFace h1, by simp [hy1]⟩
    · exact ⟨Pi.single 0 1, single_mem_closedFace h0, by simpa using hy1⟩
  have hseg : segment ℝ y z ⊆ closedFace s := (convex_closedFace s).segment_subset hy hz
  have hf : HasFDerivWithinAt (fun w : Fin 2 → ℝ => φ (w 1))
      (φ' (y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
      (closedFace s) y :=
    (hφ (y 1)).comp_hasFDerivWithinAt y (hasFDerivWithinAt_apply (𝕜 := ℝ) (1 : Fin 2) y _)
  have hcore := unitInterval.mfderiv_val_comp_apply_sub hL hg hf hy hseg
  have hy2 : y 0 + y 1 = 1 := by
    have := hy.1.2
    rwa [Fin.sum_univ_two] at this
  have hz2 : z 0 + z 1 = 1 := by
    have := hz.1.2
    rwa [Fin.sum_univ_two] at this
  have hvec : (z 1 - y 1) • v = v 1 • (z - y) := by
    funext i
    fin_cases i
    · show (z 1 - y 1) * v 0 = v 1 * (z 0 - y 0)
      have e1 : v 0 = -v 1 := by linarith
      have e2 : z 0 - y 0 = -(z 1 - y 1) := by linarith
      rw [e1, e2]
      ring
    · show (z 1 - y 1) * v 1 = v 1 * (z 1 - y 1)
      ring
  have hL2 : v 1 • L (z - y) = 0 :=
    calc v 1 • L (z - y) = L (v 1 • (z - y)) := (map_smul L _ _).symm
      _ = L ((z 1 - y 1) • v) := congrArg L hvec.symm
      _ = (z 1 - y 1) • L v := map_smul L _ _
      _ = 0 := by rw [hLv, smul_zero]
  have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g y) (v 1 • L (z - y)) = 0 := by
    rw [hL2, map_zero]
  rw [map_smul, hcore] at h4
  have h3 : v 1 * (φ' (y 1) * (z 1 - y 1)) = 0 := h4
  have hv1 : v 1 = 0 :=
    (mul_eq_zero.1 h3).resolve_right (mul_ne_zero (hφ' (y 1)) hzy)
  funext i
  fin_cases i
  · show v 0 = 0
    linarith
  · exact hv1

/-- Let `g` be a map to the unit interval whose value on the standard one-simplex is `φ` of the
second coordinate.  If `g` is of class `C²` on the simplex, then the derivative of `φ` is
differentiable at every point of the open unit interval. -/
theorem differentiableAt_deriv_of_contMDiffOn_two {φ : ℝ → ℝ}
    {g : (Fin 2 → ℝ) → unitInterval}
    (hg : ∀ w ∈ closedFace (Finset.univ : Finset (Fin 2)), (g w : ℝ) = φ (w 1))
    (hC : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) (𝓡∂ 1) 2 g (closedFace (Finset.univ : Finset (Fin 2))))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (deriv φ) t := by
  have hval : ContMDiff (𝓡∂ 1) 𝓘(ℝ) 2 (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc (n := 2) (x := (0 : ℝ)) (y := 1)
  have h1 : ContDiffOn ℝ 2 (fun w : Fin 2 → ℝ => ((g w : unitInterval) : ℝ))
      (closedFace (Finset.univ : Finset (Fin 2))) :=
    contMDiffOn_iff_contDiffOn.1 (hval.comp_contMDiffOn hC)
  let γ : ℝ → Fin 2 → ℝ := fun x => ![1 - x, x]
  have hγ : ContDiff ℝ 2 γ := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.sub contDiff_id
    · exact contDiff_id
  have hmaps : MapsTo γ (Ioo (0 : ℝ) 1) (closedFace (Finset.univ : Finset (Fin 2))) := by
    intro x hx
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => absurd (Finset.mem_univ i) hi⟩
    · fin_cases i
      · show 0 ≤ 1 - x
        linarith [hx.2]
      · show 0 ≤ x
        exact hx.1.le
    · rw [Fin.sum_univ_two]
      show 1 - x + x = 1
      ring
  have h2 : ContDiffOn ℝ 2 (fun x : ℝ => ((g (γ x) : unitInterval) : ℝ)) (Ioo (0 : ℝ) 1) :=
    h1.comp hγ.contDiffOn hmaps
  have h3 : ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1) :=
    h2.congr fun x hx => (hg (γ x) (hmaps hx)).symm
  have h4 : ContDiffAt ℝ 2 φ t := h3.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  have h5 : ContDiffAt ℝ 1 (fderiv ℝ φ) t := h4.fderiv_right (by norm_num)
  have h6 : DifferentiableAt ℝ (fderiv ℝ φ) t := h5.differentiableAt one_ne_zero
  have h7 : deriv φ = fun x => fderiv ℝ φ x 1 := funext fun x => rfl
  rw [h7]
  exact h6.clm_apply (differentiableAt_const _)

end TriangulationB

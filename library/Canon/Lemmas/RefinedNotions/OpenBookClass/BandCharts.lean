/-
Charts of a surface in which sets given by coordinates of a band are lines.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Charts from coordinates of a band

Near a point where a map from the plane to a surface is a local diffeomorphism, coordinates of the
plane are those of a chart of the surface.

## Main results

* `RefinedNotions.OpenBookClass.exists_chart_of_coordinates`: the chart, for the first coordinate and
  any second one.
* `RefinedNotions.OpenBookClass.exists_complexChart`: for both coordinates of the plane.
* `RefinedNotions.OpenBookClass.exists_cosineChart`: for one in which a multiple of the cosine of the
  first coordinate is constant on lines.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {T : ℝ × ℝ → S} {x : ℝ × ℝ}

/-- **Coordinates of a band are those of a chart.** -/
theorem exists_chart_of_coordinates (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T x)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hb : b ≠ 0)
    (hd : HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) x) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S ℂ ∞, T x ∈ φ.source ∧
      ∀ᶠ p in 𝓝 x, φ (T p) = ⟨p.1 - x.1, f p⟩ := by
  let F : ℝ × ℝ → ℂ := fun p => Complex.equivRealProdCLM.symm (p.1 - x.1, f p)
  have hF : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ F x := by
    have h1 : HasFDerivAt F (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.fst ℝ ℝ ℝ +
          b • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp x ((hasFDerivAt_fst.sub_const x.1).prodMk hd)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun p =>
        (Complex.equivRealProdCLM.symm.contDiff.comp
          ((contDiff_fst.sub contDiff_const).prodMk hf)).contDiffAt.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, h1.fderiv]
    refine Complex.equivRealProdCLM.symm.bijective.comp ⟨fun v w h => ?_, fun w =>
      ⟨(w.1, (w.2 - a * w.1) / b), Prod.ext rfl ?_⟩⟩
    · have h1 : v.1 = w.1 := (Prod.ext_iff.1 h).1
      have h2 : a * v.1 + b * v.2 = a * w.1 + b * w.2 := (Prod.ext_iff.1 h).2
      exact Prod.ext h1 (mul_left_cancel₀ hb (by rwa [h1, add_right_inj] at h2))
    · change a * w.1 + b * ((w.2 - a * w.1) / b) = w.2
      rw [mul_div_cancel₀ _ hb, add_sub_cancel]
  obtain ⟨φ, hφ, he⟩ := hT.localInverse_isLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ (g := F)
    ((hT.localInverse_left_inv hT.localInverse_mem_target).symm ▸ hF)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hT.localInverse_eventuallyEq_left,
    hT.contMDiffAt.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ)] with p hp hp'
  rw [← he hp', comp_apply]
  exact congrArg F hp

/-- The coordinates of a band are those of a chart about any point. -/
theorem exists_complexChart (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T x) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S ℂ ∞, T x ∈ φ.source ∧
      ∀ (A : Set S) (Q : ℝ × ℝ → Prop), (∀ᶠ p in 𝓝 x, T p ∈ A ↔ Q p) →
        ∀ᶠ y in 𝓝 (T x), y ∈ A ↔ Q (x.1 + (φ y).re, x.2 + (φ y).im) := by
  obtain ⟨φ, hφ, h⟩ := exists_chart_of_coordinates hT (contDiff_snd.sub contDiff_const) one_ne_zero
    ((hasFDerivAt_snd.sub_const x.2).congr_fderiv (by simp : _ = (0 : ℝ) • _ + (1 : ℝ) • _))
  refine ⟨φ, hφ, fun A Q hA => ?_⟩
  rw [← hT.map_nhds_eq', eventually_map]
  filter_upwards [hA, h] with p hp hp'
  rw [hp, hp', add_sub_cancel, add_sub_cancel]

/-- A curve on which `(c + r * p.2) * cos p.1` is constant in the coordinates of a band is a line of
a chart. -/
theorem exists_cosineChart (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T x)
    (hx : Real.cos x.1 ≠ 0) {c r : ℝ} (hr : r ≠ 0) {A : Set S}
    (hA : ∀ᶠ p in 𝓝 x, T p ∈ A ↔
      (c + r * p.2) * Real.cos p.1 = (c + r * x.2) * Real.cos x.1) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S ℂ ∞, T x ∈ φ.source ∧
      ∀ᶠ y in 𝓝 (T x), y ∈ A ↔ (φ y).im = 0 := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (c + r * p.2) * Real.cos p.1 -
      (c + r * x.2) * Real.cos x.1)
      ((-((c + r * x.2) * Real.sin x.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.cos x.1 * r) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    ((((hasFDerivAt_snd.const_mul r).const_add c).mul hasFDerivAt_fst.cos).sub_const _).congr_fderiv
      (by rw [smul_smul, smul_smul, mul_neg])
  obtain ⟨φ, hφ, h⟩ := exists_chart_of_coordinates hT (((contDiff_const.add
    (contDiff_const.mul contDiff_snd)).mul (Real.contDiff_cos.comp contDiff_fst)).sub
      contDiff_const) (mul_ne_zero hx hr) hd
  refine ⟨φ, hφ, ?_⟩
  rw [← hT.map_nhds_eq', eventually_map]
  filter_upwards [hA, h] with p hp hp'
  rw [hp, hp', sub_eq_zero, comp_apply]

end RefinedNotions.OpenBookClass

end

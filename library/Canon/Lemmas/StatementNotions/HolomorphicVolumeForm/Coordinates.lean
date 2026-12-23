import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Chart
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Pullback
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Standard

/-!
# Holomorphic volume forms in holomorphic coordinates

In the holomorphic charts of the resolved conifold the holomorphic volume forms are the forms
`h dz ∧ ds ∧ dt` with `h` holomorphic and without zeros.
-/

open ConifoldTransition Function
open scoped Matrix ContDiff

noncomputable section

namespace StatementNotions.HolomorphicVolumeForm

variable {e e' : Fin 2 → ℂ}
  {Ω : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ}

/-- The coefficient of a form in the chart: its value on the coordinate vectors. -/
def coefficient (Ω : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ) (e e' : Fin 2 → ℂ) (y : Fin 3 → ℂ) : ℂ :=
  Ω (chart e e' y) fun i => fderiv ℝ (chart e e') y (Pi.single i 1)

/-- The coefficient of a smooth form is smooth. -/
theorem contDiff_coefficient (h : e 0 * e' 1 - e 1 * e' 0 = 1) (hΩ : ContDiff ℝ ∞ Ω) :
    ContDiff ℝ ∞ (coefficient Ω e e') := by
  have hc := contDiff_chart h
  have hd : ∀ i : Fin 3, ContDiff ℝ ∞ fun y => fderiv ℝ (chart e e') y (Pi.single i 1) := fun i =>
    (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact contDiffOn_univ.1 <| (ContinuousLinearMap.cpolynomialOn_uncurry_of_multilinear
    (f := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
      (((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 3 => (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ℂ))
    (s := Set.univ)).contDiffOn.comp ((hΩ.comp hc).prodMk (contDiff_pi.2 hd)).contDiffOn
      fun _ _ => Set.mem_univ _

/-- A form that is complex linear on tangent vectors is a multiple of `dz ∧ ds ∧ dt` in a chart. -/
theorem apply_fderiv_chart (h : e 0 * e' 1 - e 1 * e' 0 = 1)
    (hΩ : ∀ x ∈ resolvedConifold, ∀ u ∈ resolvedConifoldTangent x, ∀ v ∈ resolvedConifoldTangent x,
      ∀ w ∈ resolvedConifoldTangent x,
      Ω x ![complexStructure x u, v, w] = Complex.I * Ω x ![u, v, w]) (y : Fin 3 → ℂ)
    (w : Fin 3 → Fin 3 → ℂ) : Ω (chart e e' y) (fun i => fderiv ℝ (chart e e') y (w i)) =
      coefficient Ω e e' y * Matrix.det (Matrix.of w) :=
  apply_comp_eq_mul_det (hΩ _ (chart_mem h y)) (fderiv_chart_mem h y) (fderiv_chart_I_smul h y) w

/-- The exterior derivative of a form that is `h dz ∧ ds ∧ dt` in the chart. -/
theorem extDeriv_chart (h : e 0 * e' 1 - e 1 * e' 0 = 1) (hΩ : ContDiff ℝ ∞ Ω)
    (hdet : ∀ y w, Ω (chart e e' y) (fun i => fderiv ℝ (chart e e') y (w i)) =
      coefficient Ω e e' y * Matrix.det (Matrix.of w)) (y : Fin 3 → ℂ) (w : Fin 4 → Fin 3 → ℂ) :
    extDeriv Ω (chart e e' y) (fun i => fderiv ℝ (chart e e') y (w i)) =
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
        (fderiv ℝ (coefficient Ω e e') y (w i) * Matrix.det (Matrix.of (i.removeNth w))) :=
  extDeriv_apply_fderiv (hΩ.differentiable (by simp) _)
    ((contDiff_chart h).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (.of_forall hdet) w

/-- The coordinates are continuous at the points over the line `z = 0`. -/
theorem continuousAt_coordinates (h : e 0 * e' 1 - e 1 * e' 0 = 1) {y : Fin 3 → ℂ} (hy : y 0 = 0) :
    ContinuousAt (coordinates e e') (chart e e' y) ∧ ∀ᶠ x in nhds (chart e e' y),
      (lineProjection x.1 *ᵥ e) 0 * e' 1 - (lineProjection x.1 *ᵥ e) 1 * e' 0 ≠ 0 := by
  have hq : ∀ i, Continuous fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      (lineProjection x.1 *ᵥ e) i := fun i => by
    simp only [lineProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp <;> fun_prop
  have hd : Continuous fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      (lineProjection x.1 *ᵥ e) 0 * e' 1 - (lineProjection x.1 *ᵥ e) 1 * e' 0 :=
    ((hq 0).mul continuous_const).sub ((hq 1).mul continuous_const)
  have hW : ∀ j, Continuous fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      x.2 0 j * e' 1 - x.2 1 j * e' 0 := fun j => by fun_prop
  have hne : (lineProjection (chart e e' y).1 *ᵥ e) 0 * e' 1 -
      (lineProjection (chart e e' y).1 *ᵥ e) 1 * e' 0 ≠ 0 := by
    have he : lineVector e e' (y 0) = e := funext fun i => by simp [lineVector, hy]
    have := (columnLine_spec (lineVector_ne_zero h (y 0))).2
    change lineProjection (chart e e' y).1 *ᵥ lineVector e e' (y 0) = _ at this
    rw [he] at this
    rw [this, h]
    exact one_ne_zero
  refine ⟨continuousAt_pi.2 fun j => ?_, hd.continuousAt.eventually_ne hne⟩
  fin_cases j
  · exact ((continuous_const.mul (hq 1)).sub (continuous_const.mul (hq 0))).continuousAt.div
      hd.continuousAt hne
  · exact (hW 0).continuousAt
  · exact (hW 1).continuousAt

/-- **Two holomorphic volume forms are proportional**: a nowhere vanishing form that is complex
linear on tangent vectors is the standard one times a continuous function without zeros. -/
theorem exists_ratio (hs : ContDiff ℝ ∞ Ω)
    (hΩ : ∀ x ∈ resolvedConifold, ∀ u ∈ resolvedConifoldTangent x, ∀ v ∈ resolvedConifoldTangent x,
      ∀ w ∈ resolvedConifoldTangent x,
      Ω x ![complexStructure x u, v, w] = Complex.I * Ω x ![u, v, w])
    (h0 : ∀ x ∈ resolvedConifold, ∃ u ∈ resolvedConifoldTangent x, ∃ v ∈ resolvedConifoldTangent x,
      ∃ w ∈ resolvedConifoldTangent x, Ω x ![u, v, w] ≠ 0) :
    ∃ g : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → ℂ, ContinuousOn g resolvedConifold ∧
      (∀ x ∈ resolvedConifold, g x ≠ 0) ∧ ∀ x ∈ resolvedConifold,
        ∀ v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ), (∀ i, v i ∈ resolvedConifoldTangent x) →
          Ω x v = g x * holomorphicVolume x v := by
  have hmul : ∀ {e e' : Fin 2 → ℂ}, e 0 * e' 1 - e 1 * e' 0 = 1 → ∀ y,
      ∀ v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
        (∀ i, v i ∈ resolvedConifoldTangent (chart e e' y)) → Ω (chart e e' y) v =
          coefficient Ω e e' y * holomorphicVolume (chart e e' y) v := fun h y v hv => by
    choose w hw using fun i => exists_fderiv_chart_eq h y (hv i)
    rw [← funext hw, apply_fderiv_chart h hΩ, holomorphicVolume_fderiv_chart h]
  have hex : ∀ x, ∃ c : ℂ, x ∈ resolvedConifold →
      ∀ v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ), (∀ i, v i ∈ resolvedConifoldTangent x) →
        Ω x v = c * holomorphicVolume x v := fun x => by
    by_cases hx : x ∈ resolvedConifold
    · obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hx
      exact ⟨_, fun _ => hmul h y⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hex
  have hgc : ∀ {e e' : Fin 2 → ℂ}, e 0 * e' 1 - e 1 * e' 0 = 1 → ∀ y,
      g (chart e e' y) = coefficient Ω e e' y := fun h y => by
    have h1 := hg _ (chart_mem h y) _ fun i => fderiv_chart_mem h y (Pi.single i 1)
    rw [holomorphicVolume_fderiv_chart h,
      show Matrix.of (fun i => Pi.single i (1 : ℂ)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) from
        Matrix.ext fun i j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one,
      mul_one] at h1
    exact h1.symm
  refine ⟨g, fun x hx => ?_, fun x hx h => ?_, hg⟩
  · obtain ⟨e, e', h, y, hy, rfl⟩ := exists_chart_eq hx
    obtain ⟨hc, hev⟩ := continuousAt_coordinates h hy
    refine (((contDiff_coefficient h hs).continuous.continuousAt.comp hc).continuousWithinAt
      (s := resolvedConifold)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxX
      conv_lhs => rw [← chart_coordinates h hxX hx]
      exact hgc h _
    · conv_lhs => rw [← chart_coordinates h hx hev.self_of_nhds]
      exact hgc h _
  · obtain ⟨u, hu, v, hv, w, hw, hne⟩ := h0 x hx
    refine hne ((hg x hx ![u, v, w] fun i => ?_).trans (by rw [h, zero_mul]))
    fin_cases i
    exacts [hu, hv, hw]

end StatementNotions.HolomorphicVolumeForm

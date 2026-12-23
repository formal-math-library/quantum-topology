/-
Points outside a plug, one on each page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit

/-!
# Discs across the pages outside a plug

Outside the plug the pages fill the manifold at each time. We choose a small disc of points such
that each page near a given one passes exactly one of them at the time zero.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.PageDisc`: such discs.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.nonempty_pageDisc`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- A small disc of points outside the plug, across the pages. At the time zero, the page with the
complex time `time + z` passes the point `point z`. -/
structure PlugField.PageDisc (F : PlugField o ι a b c thin T L) where
  /-- The complex time of the page in the middle. -/
  time : ℂ
  /-- The places of the points on their pages. -/
  place : ℝ → ℂ
  /-- The points. -/
  point : ℂ → M
  /-- The radius of the disc. -/
  radius : ℝ
  im_time : time.im = 3
  fderiv_ne_zero : fderiv ℝ F.backHeight (place 0) ≠ 0
  contDiff_place : ContDiff ℝ ∞ place
  continuous_point : Continuous point
  radius_pos : 0 < radius
  planeMap_eq {z : ℂ} : ‖z‖ ≤ radius → F.planeMap time (place z.re, z) = (0, point z)

/-- A curve along which a function on the plane has the speed one. -/
private theorem exists_curve {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) {w₀ : ℂ} (hw₀ : fderiv ℝ h w₀ ≠ 0) :
    ∃ w : ℝ → ℂ, ContDiff ℝ ∞ w ∧ w 0 = w₀ ∧ ∀ᶠ t in 𝓝 (0 : ℝ), h (w t) = h w₀ + t := by
  obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ h w₀ a ≠ 0 := by
    by_contra! h1
    exact hw₀ (ContinuousLinearMap.ext h1)
  let φ (t : ℝ) : ℝ := h (w₀ + t • a)
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hφ0 : deriv φ 0 ≠ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => w₀ + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w₀
    have h2 := ((hh.differentiable (by simp) (w₀ + (0 : ℝ) • a)).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) h1
    rw [zero_smul, add_zero] at h2
    exact h2.deriv.trans_ne ha
  have hφ' : HasStrictDerivAt φ (deriv φ 0) 0 :=
    hφ.contDiffAt.hasStrictDerivAt (by simp)
  let e : OpenPartialHomeomorph ℝ ℝ := hφ'.hasStrictFDerivAt_equiv hφ0 |>.toOpenPartialHomeomorph φ
  have he (t : ℝ) : e t = φ t := rfl
  have he0 : (0 : ℝ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  let U : Set ℝ := {t | t ∈ e.target ∧ deriv φ (e.symm t) ≠ 0}
  have hU : IsOpen U := e.symm.continuousOn.isOpen_inter_preimage (t := {t | deriv φ t ≠ 0})
    e.open_target (isOpen_ne.preimage (hφ.continuous_deriv (by simp)))
  have hU0 : φ 0 + 0 ∈ U := by
    rw [add_zero, ← he]
    exact ⟨e.map_source he0, by rwa [e.left_inv he0]⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hU0))
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => χ t * e.symm (φ 0 + t) :=
    contMDiff_iff_contDiff.1 <| contMDiff_of_tsupport fun t ht => ContDiffAt.contMDiffAt <| by
      have h2 : φ 0 + t ∈ U := hrU (χ.tsupport_eq ▸ tsupport_mul_subset_left ht)
      refine χ.contDiff.contDiffAt.mul (ContDiffAt.comp t ?_ (by fun_prop))
      exact e.contDiffAt_symm_deriv h2.2 h2.1 (hφ.differentiable (by simp) _).hasDerivAt
        hφ.contDiffAt
  refine ⟨fun t => w₀ + (χ t * e.symm (φ 0 + t)) • a, by fun_prop, ?_, ?_⟩
  · beta_reduce
    rw [add_zero, ← he, e.left_inv he0, mul_zero, zero_smul, add_zero]
  · filter_upwards [χ.eventuallyEq_one, closedBall_mem_nhds _ hr] with t h2 ht
    rw [h2, Pi.one_apply, one_mul]
    exact (e.right_inv (hrU ht).1).trans (by simp)

variable (F : PlugField o ι a b c thin T L)

/-- **Discs across the pages** outside the plug exist. -/
theorem PlugField.nonempty_pageDisc [CompactSpace M] [T2Space M] (hct : closedBall 0 2 ⊆ c.target)
    (hT : 6 < T) : Nonempty F.PageDisc := by
  have hh := F.contDiff_backHeight hT
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, fderiv ℝ F.backHeight w₀ ≠ 0 := by
    by_contra! h
    have h1 (w : ℂ) : F.backHeight w = F.backHeight 0 :=
      is_const_of_fderiv_eq_zero (hh.differentiable (by simp)) h w 0
    obtain ⟨q, hq⟩ := ((F.tendsto_backHeight hct hT).eventually_lt_atBot (F.backHeight 0)).exists
    exact hq.ne (h1 _)
  obtain ⟨w, hw, hw0, h1⟩ := exists_curve hh hw₀
  obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  let ρ := min r (1 / 4)
  have hρ : 0 < ρ := lt_min hr (by norm_num)
  let κ (t : ℝ) : ℝ := max (-ρ) (min ρ t)
  have hκ (t : ℝ) : |κ t| ≤ ρ :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hκt {t : ℝ} (ht : |t| ≤ ρ) : κ t = t := by
    simp only [κ]
    rw [min_eq_right (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
  refine ⟨⟨⟨F.backHeight w₀, 3⟩, w, fun z => F.back (w (κ z.re), 3 + κ z.im), ρ, rfl,
    hw0 ▸ hw₀, hw, ?_, hρ, fun {z} hz => ?_⟩⟩
  · refine F.back.continuousOn.comp_continuous (by fun_prop) fun z => ?_
    have h3 := (F.mem_back_source_of_mem (σ₀ := ⟨0, 3 + κ z.im⟩) ?_ hT (w (κ z.re))).1
    · exact h3
    · have := abs_le.1 (hκ z.im)
      have h4 : ρ ≤ 1 / 4 := min_le_right _ _
      exact ⟨by simp only; linarith, by simp only; linarith⟩
  · have h3 := (abs_re_le_norm z).trans hz
    have h4 := (abs_im_le_norm z).trans hz
    have h5 : F.backHeight (w z.re) = F.backHeight w₀ + z.re :=
      h2 (mem_closedBall_zero_iff.2 (h3.trans (min_le_left _ _)))
    rw [F.planeMap_eq, hκt h3, hκt h4]
    refine Prod.ext ?_ rfl
    change F.backHeight w₀ + z.re - F.backHeight (w z.re) = 0
    rw [h5, sub_self]

end SeibergWitten.HeegaardPlug

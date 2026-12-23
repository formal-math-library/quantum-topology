/-
The energy of solutions with a large perturbation along short arcs.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LocalSection
import Canon.Lemmas.SeibergWitten.LargeField.VortexArc
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.LocalSection.NormSpinorQuotientLe
import Canon.Lemmas.SeibergWitten.LargeField.VortexArc.MulLeLintegral

/-!
# The energy of solutions along short arcs

Let `α` be the main part of the spinor of a solution with a large perturbation along a unit field.
If `|α|² ≤ 1 / 2` at a point, then near the flow line through it the energy is nearly at least `4π`
times the length.

## Main result

* `SeibergWitten.LargeField.exists_le_arc_energy`
-/

open Set Filter Topology Manifold MeasureTheory FurtherProofs.MonopoleKnot
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The energy along a short arc** of the flow is nearly at least `4π` times its length. -/
theorem exists_le_arc_energy {Θ : ℝ → Y → Y} (hΘc : Continuous fun p : ℝ × Y => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) fun x => ∑ k, v x k • e k x)
    {c : ℝ} (hc : c < 4 * Real.pi) :
    ∃ T > 0, ∀ τ ∈ Ioc 0 T, ∀ q, ∀ U : Set Y, IsOpen U → (∀ s ∈ Icc 0 τ, Θ s q ∈ U) →
      ∃ W ∈ 𝓝 q, ∃ R : ℝ, ∀ r, R ≤ r → ∀ x, IsPath he u v b r (fun _ => x) → ∀ w ∈ W,
        ‖alphaPath he u v (fun _ => x) 0 w‖ ^ 2 ≤ 1 / 2 → ENNReal.ofReal (c * τ) ≤
          ∫⁻ y in U, ENNReal.ofReal (r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2))
            ∂frameVolume e := by
  obtain ⟨l, hl, hsp⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  choose N hN C hC hsec using exists_local_section hdir hn hv hv1 hb
  have hxN (x : Y) : x ∈ interior (N x) := mem_interior_iff_mem_nhds.2 (hN x)
  choose T hT V hV hxV hE using fun x => exists_arc_energy_le he hv.continuous hv1 hΘc hΘ0 hΘ
    isOpen_interior (hxN x) (C := C x + l) (add_pos (hC x) hl).le hc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => V x ∩ interior (N x)) fun x _ =>
    inter_mem ((hV x).mem_nhds (hxV x)) (isOpen_interior.mem_nhds (hxN x))
  obtain ⟨T₀, hT₀, hTt⟩ : ∃ T₀, 0 < T₀ ∧ ∀ x ∈ t, T₀ ≤ T x := by
    have h1 : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ ∀ x ∈ t, b ≤ T x :=
      Eventually.and self_mem_nhdsWithin ((t.eventually_all).2 fun x _ =>
        Filter.mem_of_superset (Ioc_mem_nhdsGT (hT x)) fun _ h => h.2)
    exact h1.exists
  refine ⟨T₀, hT₀, fun τ hτ q U hU hqU => ?_⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  obtain ⟨W, hW, R, hR⟩ := hE p τ ⟨hτ.1, hτ.2.trans (hTt p hp)⟩ q hqp.1 U hU hqU
  refine ⟨W ∩ interior (N p), inter_mem hW (isOpen_interior.mem_nhds hqp.2),
    max (max 1 (C p)) (R ^ 2), fun r hr x hx w hw hw' => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrC : C p ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrR : R ≤ √r := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hr)
  obtain ⟨f, A, hf, hA, hfA⟩ := hsec p r hrC x hx
  have hfα (y : Y) (hy : y ∈ interior (N p)) := (hfA y (interior_subset hy)).1
  have h1 := hR (√r) hrR f A hf hA (fun y hy => ?_) w hw.1 (by rwa [hfα w hw.2])
  · refine h1.trans ((setLIntegral_congr_fun (hU.inter isOpen_interior).measurableSet fun y hy => ?_
      ).trans_le (lintegral_mono_set inter_subset_left))
    simp only [Real.sq_sqrt hr0.le, hfα y hy.2]
  · obtain ⟨h2, h3, h4, h5⟩ := hfA y (interior_subset hy)
    have hCl : C p ≤ C p + l := le_add_of_nonneg_right hl.le
    exact {
      norm_sq_le := by
        obtain ⟨B, hB, -⟩ := exists_slice_le hdir hx
        have h6 := hsp r hr0 _ B hx (fun _ => hB) 0 y
        rw [norm_sq_spinor_eq (he := he) (u := u) (z := fun _ => x) hn hv1 0 y] at h6
        have h7 : l / r ≤ (C p + l) / √r :=
          div_le_div₀ (add_nonneg (hC p).le hl.le) (le_add_of_nonneg_left (hC p).le) (by positivity)
            (Real.sqrt_le_iff.2 ⟨hr0.le, by nlinarith⟩)
        rw [h2]
        linarith [sq_nonneg ‖betaPath he u v (fun _ => x) 0 y‖]
      norm_deriv_le := fun k => (h3 k).trans (by gcongr)
      norm_dbar_le := fun c => (h4 c).trans (by gcongr)
      abs_curl_sub_le := fun k => by
        rw [Real.sq_sqrt hr0.le]
        exact (h5 k).trans (by gcongr) }

end SeibergWitten.LargeField

/-
The lower part of the meridian plane in the chart of a slide.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.MeridianPlane

/-!
# The meridian plane near the band

The lower part of the punctured plane of the wide tube of a slide chart lies in the plane `s = 1` of
this chart.

## Main results

* `Links5.Cerf.IsWide.exists_chart`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {m : ℕ}

omit [T2Space M] in
/-- **The lower part of the punctured plane lies in the chart of the slide.**  The upward direction
is the direction of growing depth on the circle of radius `20` and stays in the plane `s = 1`. -/
theorem IsWide.exists_chart (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) {i j : Fin m} {V : ℝ × ℂ → M} {β : ℝ × ℝ × ℝ → M} {δ ζ : ℝ}
    (hS : IsSlideChart h T i j V β δ) {φ p : ℝ → ℝ} {η : ℝ} (hW : IsWide h (T j) V β δ ζ φ p η)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hz : 9 / 5 < ‖z‖) (hz' : ‖z‖ ≤ 20)
    (hlow : z.im ≤ 77 / 100 * ‖z‖) (hup : ‖z‖ = 20 → 0 < z.im) :
    ∃ u ∈ Ioc (1 / 2 - δ) (1 / 2), ∃ τ ∈ Ioo (-ζ) (1 + ζ),
      meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1 (z, 0) = β (u, 1, τ) ∧
      ∃ v : ℝ × ℝ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
          (meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1) (z, 0) (Complex.I, (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u, 1, τ) v ∧
        (u = 1 / 2 ∧ 0 < v.1 ∨ u < 1 / 2 ∧ v.2.1 = 0) := by
  have hz0 : 0 < ‖z‖ := lt_trans (by norm_num) hz
  have hpm := strictMono_of_deriv_pos hW.deriv_dist_pos
  obtain ⟨τ, hτ, hb, e⟩ := hW.low (ε * (π / 2) + ε * z.arg) (by
    rw [cos_meridian hε]
    exact neg_le_neg ((div_le_iff₀ hz0).2 hlow)) ‖z‖ ⟨by linarith, hz'⟩
  have hu : 3 * p ‖z‖ - 2 ≤ 1 / 2 := by
    have := hpm.monotone hz'
    rw [hW.dist_twenty] at this
    linarith
  have hb0 := hb.1.1
  refine ⟨_, ⟨hb0, hu⟩, τ, hτ, (meridianMap_wideTube z).trans e, ?_⟩
  set Ξ := meridianMap (wideTube (T j) φ p η) (ε * (π / 2)) ε 1 1
  -- the curve upwards in the two charts
  let γ : ℝ → ℂ × ℝ := fun y => (z + y * Complex.I, 0)
  have hγ0 : γ 0 = (z, 0) := by simp [γ]
  have hγ : HasDerivAt γ (Complex.I, 0) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add z
    rw [Complex.ofReal_one, one_mul] at h
    exact h.prodMk (hasDerivAt_const _ _)
  have hΞs := contMDiffOn_meridianMap (a := ε * (π / 2)) hW.isTubeSystem hε
  have hγm : ∀ᶠ y in 𝓝 0, γ y ∈ arcRegion := hγ.continuousAt.preimage_mem_nhds
    (isOpen_arcRegion.mem_nhds (by rw [hγ0]; exact ⟨hz, by simp⟩))
  have hγs : ContDiff ℝ ∞ γ :=
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).prodMk contDiff_const
  have hbox := isOpen_squareBox (1 / 2) δ
  obtain ⟨c, hc, hc0, hce⟩ := exists_level_coord hh hreg (E := ℝ × ℝ × ℝ) (by simp)
    (by filter_upwards [hbox.mem_nhds hb] with q hq using
      ⟨hS.contMDiffOn.contMDiffAt (hbox.mem_nhds hq), hS.level q hq⟩) (hS.mfderiv_injective _ hb)
    (G := Ξ ∘ γ) (y := (0 : ℝ)) (by
      filter_upwards [hγm] with y hy using
        ⟨(hΞs.contMDiffAt (isOpen_arcRegion.mem_nhds hy)).comp y hγs.contMDiff.contMDiffAt,
          hW.isTubeSystem.mem 0 _⟩)
    ((congrArg Ξ hγ0).trans ((meridianMap_wideTube z).trans e))
  have hcb : ∀ᶠ y in 𝓝 0, c y ∈ squareBox (1 / 2) δ :=
    hc.continuousAt.preimage_mem_nhds (hbox.mem_nhds (by rwa [hc0]))
  -- the distance from the puncture
  have hn : HasDerivAt (fun y : ℝ => ‖z + y * Complex.I‖) (z.im / ‖z‖) 0 := by
    have e : (fun y : ℝ => ‖z + y * Complex.I‖) = fun y => √(z.re ^ 2 + (z.im + y) ^ 2) :=
      funext fun y => by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
    have h0 : z.re ^ 2 + (z.im + 0) ^ 2 ≠ 0 := fun h => hz0.ne' (by
      rw [Complex.norm_eq_sqrt_sq_add_sq, ← add_zero z.im, h, Real.sqrt_zero])
    rw [e]
    refine (((((hasDerivAt_id (0 : ℝ)).const_add z.im).fun_pow 2).const_add (z.re ^ 2)).sqrt
      h0).congr_deriv ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [id, add_zero]
    field_simp
    ring
  have hp : HasDerivAt (fun y : ℝ => 3 * p ‖z + y * Complex.I‖ - 2)
      (3 * (deriv p ‖z‖ * (z.im / ‖z‖))) 0 := by
    have h : HasDerivAt p (deriv p ‖z‖) ‖z + (0 : ℝ) * Complex.I‖ := by
      simpa using (hW.contDiff_dist.differentiable (by simp) ‖z‖).hasDerivAt
    exact ((h.comp 0 hn).const_mul 3).sub_const 2
  have hpm' : ∀ᶠ y : ℝ in 𝓝 0, p ‖z + y * Complex.I‖ ∈ Icc (0 : ℝ) 1 := by
    have h := (hW.contDiff_dist.continuous.continuousAt.comp hn.continuousAt).preimage_mem_nhds
      (Icc_mem_nhds (a := 0) (b := 1) ?_ ?_)
    · exact h
    · have := hpm hz0
      rw [hW.dist_zero] at this
      simpa using this
    · have : p ‖z‖ < 1 := by linarith
      simpa using this
  have hcv : ∀ᶠ y : ℝ in 𝓝 0, (c y).2.1 = 1 ∧ (c y).1 = 3 * p ‖z + y * Complex.I‖ - 2 := by
    filter_upwards [hce, hcb, hpm'] with y hy hb hpy
    replace hy := hy.trans (meridianMap_wideTube (z + y * Complex.I))
    have h1 := hS.eq_right _ hb _ _ hpy hy
    obtain ⟨t, ht⟩ := hS.right _ hb h1
    have h2 := (hT.injective _ _ _ _ _ _ (ht.symm.trans hy)).2.1
    exact ⟨h1, by
      have h3 : (2 + (c y).1) / 3 = p ‖z + y * Complex.I‖ := by exact_mod_cast h2
      linarith⟩
  have hcd := (hc.differentiableAt (by simp)).hasDerivAt
  refine ⟨deriv c 0, ?_, ?_⟩
  · have h1 := mfderiv_curve (f := Ξ) (γ := γ) (t := 0) ((hΞs.contMDiffAt (isOpen_arcRegion.mem_nhds
      hγm.self_of_nhds)).mdifferentiableAt (by simp)) hγ
    have h2 := mfderiv_curve (f := β) (γ := c) (t := 0) ((hS.contMDiffOn.contMDiffAt
      (hbox.mem_nhds hcb.self_of_nhds)).mdifferentiableAt (by simp)) hcd
    have h3 : β ∘ c =ᶠ[𝓝 0] Ξ ∘ γ := hce
    rw [hγ0] at h1
    rw [hc0] at h2
    exact h1.symm.trans ((DFunLike.congr_fun h3.mfderiv_eq (1 : ℝ)).symm.trans h2)
  · have hc1 : HasDerivAt (fun y => (c y).1) (deriv c 0).1 0 := hcd.fst
    have hc2 : HasDerivAt (fun y => (c y).2.1) (deriv c 0).2.1 0 := hcd.snd.fst
    have h1 := hc1.unique (hp.congr_of_eventuallyEq (hcv.mono fun y h => h.2))
    have h2 := hc2.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (hcv.mono fun y h => h.1))
    rcases hu.eq_or_lt with h | h
    · refine .inl ⟨h, ?_⟩
      have h3 : ‖z‖ = 20 := hpm.injective (by rw [hW.dist_twenty]; linarith)
      rw [h1]
      have := hW.deriv_dist_pos ‖z‖
      have := hup h3
      positivity
    · exact .inr ⟨h, h2⟩

end Links5.Cerf

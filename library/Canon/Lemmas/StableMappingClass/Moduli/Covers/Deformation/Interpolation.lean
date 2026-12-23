/-
Near-identity holomorphic maps extended by the identity.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Interpolation with the identity

A holomorphic map near the identity on an open set, damped by a cut-off with compact support in
the set, extends by the identity to a diffeomorphism of the plane of small dilatation.

## Main results

* `StableMappingClass.Moduli.exists_annulus_cutoff`: a cut-off on a round annulus.
* `StableMappingClass.Moduli.eventually_interpolation`: the diffeomorphisms.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff NNReal

noncomputable section

namespace StableMappingClass.Moduli

/-- A cut-off equal to `1` for `b ≤ |z| ≤ c` and supported in `a ≤ |z| ≤ d`. -/
theorem exists_annulus_cutoff {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧ (∀ z, b ≤ ‖z‖ → ‖z‖ ≤ c → χ z = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ d} := by
  let B₁ : ContDiffBump (0 : ℂ) := ⟨a, b, ha, hab⟩
  let B₂ : ContDiffBump (0 : ℂ) := ⟨c, d, by linarith, hcd⟩
  refine ⟨fun z => B₂ z - B₁ z, B₂.contDiff.sub B₁.contDiff, fun z h₁ h₂ => ?_, ?_, ?_⟩
  · change B₂ z - B₁ z = 1
    rw [B₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h₂),
      B₁.zero_of_le_dist (by rwa [dist_zero_right]), sub_zero]
  · exact B₂.hasCompactSupport.sub B₁.hasCompactSupport
  · refine closure_minimal (fun z hz => ?_)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    by_contra h
    refine hz ?_
    change B₂ z - B₁ z = 0
    rcases not_and_or.1 h with h | h <;> rw [not_le] at h
    · rw [B₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by linarith)),
        B₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h.le), sub_self]
    · rw [B₂.zero_of_le_dist (by rw [dist_zero_right]; exact h.le),
        B₁.zero_of_le_dist (by rw [dist_zero_right]; change b ≤ ‖z‖; linarith), sub_zero]

/-- A map of the plane that differs from the identity by a short map is a homeomorphism. -/
theorem exists_homeomorph_id_add {ψ : ℂ → ℂ} {δ : ℝ≥0} (hδ : δ < 1) (hψ : LipschitzWith δ ψ) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ z, G z = z + ψ z := by
  have hanti : AntilipschitzWith (1⁻¹ - δ)⁻¹ fun z : ℂ => z + ψ z :=
    AntilipschitzWith.add_lipschitzWith AntilipschitzWith.id hψ (by simpa using hδ)
  have hsurj : Surjective fun z => z + ψ z := fun y => by
    have hc : ContractingWith δ fun z => y - ψ z := ⟨hδ, LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_sub_left]
      exact hψ.dist_le_mul a b⟩
    refine ⟨hc.fixedPoint, ?_⟩
    have h : y - ψ hc.fixedPoint = hc.fixedPoint := hc.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.1 h).symm
  refine ⟨(Equiv.ofBijective _ ⟨hanti.injective, hsurj⟩).toHomeomorphOfIsInducing
    (hanti.isInducing (continuous_id.add hψ.continuous)), fun z => rfl⟩

/-- A family of maps continuous near `w₀` and the identity at it is uniformly near the identity
on a compact set. -/
theorem eventually_forall_norm_sub_lt {W : Type*} [TopologicalSpace W] {w₀ : W} {g : W → ℂ → ℂ}
    {S : Set ℂ} (hS : IsCompact S) (hcont : ∀ z ∈ S, ContinuousAt (uncurry g) (w₀, z))
    (h0 : ∀ z ∈ S, g w₀ z = z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 w₀, ∀ z ∈ S, ‖g w z - z‖ < δ := by
  refine hS.eventually_forall_of_forall_eventually (P := fun w z => ‖g w z - z‖ < δ) fun z hz => ?_
  have h : ContinuousAt (fun p : W × ℂ => ‖g p.1 p.2 - p.2‖) (w₀, z) :=
    ((hcont z hz).sub continuousAt_snd).norm
  exact h.eventually_lt continuousAt_const (by simpa [h0 z hz] using hδ)

/-- **Interpolation with the identity.**  Near `w₀` the map `z + χ z (g w z - z)` is a `C¹`
diffeomorphism of the plane, uniformly near the identity and of small dilatation; it is `g w`
where `χ = 1` and the identity where `χ = 0`. -/
theorem eventually_interpolation {W : Type*} [TopologicalSpace W] {w₀ : W} {g : W → ℂ → ℂ}
    {O : Set ℂ} (hO : IsOpen O) (hdiff : ∀ᶠ w in 𝓝 w₀, DifferentiableOn ℂ (g w) O)
    (hcont : ∀ z ∈ O, ContinuousAt (uncurry g) (w₀, z)) (h0 : ∀ z ∈ O, g w₀ z = z)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ O)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ w in 𝓝 w₀, ∃ G : ℂ ≃ₜ ℂ, ContDiff ℝ 1 G ∧ (∀ z, χ z = 1 → G z = g w z) ∧
      (∀ z, χ z = 0 → G z = z) ∧ (∀ z, ‖G z - z‖ ≤ η) ∧ HasDilatationLE G univ ε := by
  obtain ⟨r, hr, hrO⟩ := hc.isCompact.exists_cthickening_subset_open hO hsub
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M', hM'⟩ := (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  set δ : ℝ := min (1 / 2) (min η (ε / (2 + 2 * ε))) with hδdef
  have hδ : 0 < δ := lt_min one_half_pos (lt_min hη (by positivity))
  set δ₀ : ℝ := δ / ((M + 1) * (1 + 1 / r) + M' + 1) with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  filter_upwards [hdiff, eventually_forall_norm_sub_lt (hc.isCompact.cthickening (r := r))
    (fun z hz => hcont z (hrO hz)) (fun z hz => h0 z (hrO hz)) hδ₀] with w hw hsmall
  let f : ℂ → ℂ := fun z => g w z - z
  let ψ : ℂ → ℂ := fun z => χ z • f z
  have hfd : DifferentiableOn ℂ f O := hw.sub differentiableOn_id
  have hdf : ∀ z ∈ tsupport χ, ‖deriv f z‖ ≤ δ₀ / r := fun z hz => by
    have hball : closedBall z r ⊆ cthickening r (tsupport χ) :=
      closedBall_subset_cthickening hz r
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_
      fun v hv => (hsmall v (hball (sphere_subset_closedBall hv))).le
    exact (hfd.mono (hball.trans hrO)).diffContOnCl_ball Subset.rfl
  have hoff : ∀ z ∉ tsupport χ, ψ =ᶠ[𝓝 z] 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with v hv
    simp [ψ, image_eq_zero_of_notMem_tsupport hv]
  have hψd : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.smul
        (((hfd.contDiffOn hO).restrict_scalars ℝ).contDiffAt (hO.mem_nhds (hsub hz)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff z hz)
  have hbound : ∀ z, ‖ψ z‖ ≤ δ ∧ ‖fderiv ℝ ψ z‖ ≤ δ := by
    intro z
    have hsum : ((M + 1) * (1 + 1 / r) + M' + 1) * δ₀ = δ := by
      rw [hδ₀def]; field_simp
    by_cases hz : z ∈ tsupport χ
    · have hf : ‖f z‖ ≤ δ₀ :=
        (hsmall z (self_subset_cthickening _ hz)).le
      have hχz : ‖χ z‖ ≤ M := hM z
      refine ⟨?_, ?_⟩
      · calc ‖ψ z‖ ≤ M * δ₀ := by
              rw [show ψ z = χ z • f z from rfl, norm_smul]
              exact mul_le_mul hχz hf (norm_nonneg _) hM0
          _ ≤ ((M + 1) * (1 + 1 / r) + M' + 1) * δ₀ := by
              refine mul_le_mul_of_nonneg_right ?_ hδ₀.le
              nlinarith [div_nonneg zero_le_one hr.le]
          _ = δ := hsum
      · have hfz : DifferentiableAt ℂ f z := hfd.differentiableAt (hO.mem_nhds (hsub hz))
        have h₁ : ‖fderiv ℝ f z‖ ≤ δ₀ / r := by
          rw [hfz.fderiv_restrictScalars ℝ, ContinuousLinearMap.norm_restrictScalars,
            ← norm_deriv_eq_norm_fderiv]
          exact hdf z hz
        have hder : fderiv ℝ ψ z = χ z • fderiv ℝ f z + (fderiv ℝ χ z).smulRight (f z) :=
          fderiv_smul (hχ.differentiable one_ne_zero z) (hfz.restrictScalars ℝ)
        calc ‖fderiv ℝ ψ z‖ ≤ M * (δ₀ / r) + M' * δ₀ := by
              rw [hder]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul]
                exact mul_le_mul hχz h₁ (norm_nonneg _) hM0
              · rw [ContinuousLinearMap.norm_smulRight_apply]
                exact mul_le_mul (hM' z) hf (norm_nonneg _) hM'0
          _ ≤ ((M + 1) * (1 + 1 / r) + M' + 1) * δ₀ := by
              rw [div_eq_mul_one_div δ₀ r]
              nlinarith [mul_nonneg (div_nonneg zero_le_one hr.le) hδ₀.le, hδ₀]
          _ = δ := hsum
    · have h := (hoff z hz).fderiv_eq (𝕜 := ℝ)
      have hzero : ψ z = 0 := (hoff z hz).self_of_nhds
      refine ⟨by simpa [hzero] using hδ.le, ?_⟩
      rw [h, fderiv_zero]
      simpa using hδ.le
  have hlip : LipschitzWith ⟨δ, hδ.le⟩ ψ :=
    lipschitzWith_of_nnnorm_fderiv_le (hψd.differentiable one_ne_zero) fun z => (hbound z).2
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / (2 + 2 * ε) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨G, hG⟩ := exists_homeomorph_id_add
    (show (⟨δ, hδ.le⟩ : ℝ≥0) < 1 from NNReal.coe_lt_coe.1 (show δ < 1 by linarith)) hlip
  have hGe : (G : ℂ → ℂ) = fun z => z + ψ z := funext hG
  refine ⟨G, hGe ▸ contDiff_id.add hψd, fun z hz => ?_, fun z hz => ?_, fun z => ?_, ?_⟩
  · rw [hG, show ψ z = χ z • f z from rfl, hz, one_smul]
    exact add_sub_cancel z (g w z)
  · simp [hG, ψ, hz]
  · rw [hG, add_sub_cancel_left]
    exact (hbound z).1.trans hδη
  · intro z _ L hL
    rw [mfderiv_eq_fderiv, hGe] at hL
    have hL' : ∀ v, L v = v + fderiv ℝ ψ z v := fun v => by
      rw [hL, fderiv_fun_add (f := fun y => y) differentiableAt_fun_id
        (hψd.differentiable one_ne_zero z), fderiv_fun_id]
      rfl
    have hv : ∀ v, ‖fderiv ℝ ψ z v‖ ≤ δ * ‖v‖ := fun v =>
      ((fderiv ℝ ψ z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbound z).2 (norm_nonneg _))
    have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v h => by
      rw [hL', add_eq_zero_iff_eq_neg] at h
      have h' : ‖v‖ ≤ δ * ‖v‖ := by
        conv_lhs => rw [h, norm_neg]
        exact hv v
      exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
    refine ⟨⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩, ?_⟩
    have e₁ : L 1 + Complex.I * L Complex.I =
        fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I := by
      rw [hL', hL']; linear_combination Complex.I_mul_I
    have e₂ : L 1 - Complex.I * L Complex.I =
        2 + (fderiv ℝ ψ z 1 - Complex.I * fderiv ℝ ψ z Complex.I) := by
      rw [hL', hL']; linear_combination -Complex.I_mul_I
    have h1 := hv 1
    have h2 : ‖Complex.I * fderiv ℝ ψ z Complex.I‖ ≤ δ := by
      simpa using hv Complex.I
    rw [norm_one, mul_one] at h1
    have h3 : ‖(2 : ℂ)‖ ≤ ‖L 1 - Complex.I * L Complex.I‖ + 2 * δ := by
      have := norm_sub_le (L 1 - Complex.I * L Complex.I)
        (fderiv ℝ ψ z 1 - Complex.I * fderiv ℝ ψ z Complex.I)
      rw [e₂, add_sub_cancel_right] at this
      rw [e₂]
      linarith [norm_sub_le (fderiv ℝ ψ z 1) (Complex.I * fderiv ℝ ψ z Complex.I)]
    have h4 : ‖L 1 + Complex.I * L Complex.I‖ ≤ 2 * δ := by
      rw [e₁]
      exact (norm_add_le _ _).trans (by linarith)
    simp only [Complex.norm_ofNat] at h3
    have h5 : δ * (2 + 2 * ε) ≤ ε := (le_div_iff₀ (by positivity)).1 hδε
    nlinarith

end StableMappingClass.Moduli

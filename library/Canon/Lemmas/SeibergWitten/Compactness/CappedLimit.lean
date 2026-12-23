/-
Solutions capped by known solutions subconverge, after gauge, where they are not capped.
-/
import Canon.Lemmas.Manifold.JetCutoff
import Canon.Lemmas.SeibergWitten.Compactness.InteriorLimit
import Canon.Lemmas.SeibergWitten.Compactness.SmoothCoulomb
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Pointwise

/-!
# Capped solutions

Let smooth configurations `v` solve the equations where `χ` is not zero and be close, where `χ`
passes from one to zero, to solutions `R` on an open set containing the rest.  The convex
combinations `χ v + (1 - χ) R` are configurations of the closed manifold with bounded values of
the equations, whatever the gauge, since only the difference `v - R` enters.  So smooth gauge
transformations bound them in `L²_1` and make them subconverge where `χ` is constant.  This
compactifies a manifold with a long neck: the neck of any fixed length is capped by the gauge
images of the constant solution.

## Main results

* `SeibergWitten.exists_norm_cap_le`: the bound on the values.
* `SeibergWitten.exists_subseq_tendsto_cap`: the convergence.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.FrameHodge Manifold.SobolevEmbedding SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {χ : M → ℝ} {V : Set M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
/-- A configuration capped by one on an open set is smooth. -/
theorem contMDiff_cap (hV : IsOpen V) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hone : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, χ y = 1) {v R : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v)
    (hR : ContMDiffOn I 𝓘(ℝ, C₇) ∞ R V) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => χ x • v x + (1 - χ x) • R x := fun x => by
  by_cases hx : x ∈ V
  · exact ((hχ x).smul (hv x)).add
      ((contMDiffAt_const.sub (hχ x)).smul (hR.contMDiffAt (hV.mem_nhds hx)))
  · refine (hv x).congr_of_eventuallyEq ?_
    filter_upwards [hone x hx] with y hy
    simp [hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
/-- The derivative of a capped configuration. -/
theorem frameDeriv_cap (i : Fin 3) {v R : M → C₇} {x : M} (hv : MDifferentiableAt I 𝓘(ℝ, C₇) v x)
    (hR : MDifferentiableAt I 𝓘(ℝ, C₇) R x) (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) :
    frameDeriv e i (fun y => χ y • v y + (1 - χ y) • R y) x = frameDeriv e i R x +
      (χ x • (frameDeriv e i v x - frameDeriv e i R x) + frameDeriv e i χ x • (v x - R x)) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, C₇) (fun y => v y - R y) x := hv.sub hR
  have hp : MDifferentiableAt I 𝓘(ℝ, C₇) (fun y => χ y • (v y - R y)) x := hχ.smul hd
  have hsub : frameDeriv e i (fun y => v y - R y) x =
      frameDeriv e i v x - frameDeriv e i R x := by
    refine eq_sub_of_add_eq ?_
    rw [← frameDeriv_fun_add e i hd hR]
    simp only [sub_add_cancel]
  rw [show (fun y => χ y • v y + (1 - χ y) • R y) = fun y => R y + χ y • (v y - R y) from
    funext fun y => by module, frameDeriv_fun_add e i hR hp, frameDeriv_fun_smul e i hχ hd, hsub]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- The bound of the values of capped configurations: where the cap is put on they are of the
size of the difference. -/
theorem exists_norm_cap_le (he : IsLocalFrameOn I E ∞ e univ) (hV : IsOpen V)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, χ y = 1) (δ : ℝ) :
    ∃ B : ℝ, ∀ (u : (x : M) → TangentSpace I x)
      (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (v R : M → C₇),
      ContMDiff I 𝓘(ℝ, C₇) ∞ v → ContMDiffOn I 𝓘(ℝ, C₇) ∞ R V →
      (∀ x, χ x ≠ 0 → seibergWittenAt he u η x (v x, fun i => frameDeriv e i v x) = 0) →
      (∀ x ∈ V, χ x ≠ 1 → seibergWittenAt he u η x (R x, fun i => frameDeriv e i R x) = 0) →
      (∀ x ∈ V, (χ x ∈ Ioo (0 : ℝ) 1 ∨ ∃ i, frameDeriv e i χ x ≠ 0) → ‖v x - R x‖ ≤ δ) →
      ∀ x, ‖seibergWittenAt he u η x (χ x • v x + (1 - χ x) • R x,
        fun i => frameDeriv e i (fun y => χ y • v y + (1 - χ y) • R y) x)‖ ≤ B := by
  have hd : Continuous fun x => (fun i => frameDeriv e i χ x : Fin 3 → ℝ) := continuous_pi fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hχ (by simp)
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨residualConstant * (|D| * |δ| + |δ| * |δ|), fun u η v R hv hR hsol hRsol hb x => ?_⟩
  have hB : 0 ≤ residualConstant * (|D| * |δ| + |δ| * |δ|) :=
    mul_nonneg residualConstant_nonneg (by positivity)
  by_cases hx : x ∈ V
  · have hvd : MDifferentiableAt I 𝓘(ℝ, C₇) v x := hv.mdifferentiableAt (by simp)
    have hRd : MDifferentiableAt I 𝓘(ℝ, C₇) R x :=
      (hR.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    have hχd : MDifferentiableAt I 𝓘(ℝ) χ x := hχ.mdifferentiableAt (by simp)
    set K : C₇ × (Fin 3 → C₇) :=
      (v x - R x, fun i => frameDeriv e i v x - frameDeriv e i R x)
    have hjet : ((χ x • v x + (1 - χ x) • R x,
        fun i => frameDeriv e i (fun y => χ y • v y + (1 - χ y) • R y) x) :
        C₇ × (Fin 3 → C₇)) = (R x, fun i => frameDeriv e i R x) +
          (χ x • K.1, fun i => χ x • K.2 i + frameDeriv e i χ x • K.1) := by
      refine Prod.ext (by simp only [K, Prod.fst_add]; module) (funext fun i => ?_)
      exact frameDeriv_cap i hvd hRd hχd
    rw [hjet]
    refine (norm_seibergWittenAt_cut_le he u η x _ K (χ x) _ (fun h => ?_) (hRsol x hx)).trans ?_
    · rw [show ((R x, fun i => frameDeriv e i R x) : C₇ × (Fin 3 → C₇)) + K =
        (v x, fun i => frameDeriv e i v x) from
          Prod.ext (by simp [K]) (funext fun i => by simp [K])]
      exact hsol x h
    refine mul_le_mul_of_nonneg_left ?_ residualConstant_nonneg
    by_cases hc : χ x ∈ Ioo (0 : ℝ) 1 ∨ ∃ i, frameDeriv e i χ x ≠ 0
    · have hK : ‖K.1‖ ≤ |δ| := (hb x hx hc).trans (le_abs_self δ)
      refine add_le_add (mul_le_mul ((hD x (mem_univ x)).trans (le_abs_self D)) hK (norm_nonneg _)
        (abs_nonneg _)) ((mul_le_of_le_one_left (by positivity) ?_).trans
        (mul_le_mul hK hK (norm_nonneg _) (abs_nonneg _)))
      rw [abs_le]
      constructor <;> nlinarith [(hI x).1, (hI x).2]
    · simp only [not_or, not_exists, not_not] at hc
      have h01 : χ x ^ 2 - χ x = 0 := by
        rcases (hI x).1.eq_or_lt with h0 | h0
        · rw [← h0]
          norm_num
        · rw [((hI x).2.eq_or_lt.resolve_right fun h1 => hc.1 ⟨h0, h1⟩)]
          norm_num
      rw [h01, show (fun i => frameDeriv e i χ x) = 0 from funext hc.2]
      simp only [norm_zero, zero_mul, abs_zero, add_zero]
      positivity
  · have hev : (fun y => χ y • v y + (1 - χ y) • R y) =ᶠ[𝓝 x] v := by
      filter_upwards [hone x hx] with y hy
      simp [hy]
    have hd' : ∀ i, frameDeriv e i (fun y => χ y • v y + (1 - χ y) • R y) x =
        frameDeriv e i v x := fun i =>
      congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e i x)) hev.mfderiv_eq
    rw [show χ x • v x + (1 - χ x) • R x = v x from hev.eq_of_nhds, funext hd',
      hsol x (by rw [(hone x hx).self_of_nhds]; norm_num), norm_zero]
    exact hB

/-- **Capped solutions converge.**  After smooth gauge transformations the capped configurations
are bounded in `L²_1` and, cut off where the cap is off or complete, subconverge. -/
theorem exists_subseq_tendsto_cap (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hV : IsOpen V) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, χ y = 1) {v R : ℕ → M → C₇}
    (hv : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (v n)) (hR : ∀ n, ContMDiffOn I 𝓘(ℝ, C₇) ∞ (R n) V)
    (hsol : ∀ n x, χ x ≠ 0 →
      seibergWittenAt he u η x (v n x, fun i => frameDeriv e i (v n) x) = 0)
    (hRsol : ∀ n, ∀ x ∈ V, χ x ≠ 1 →
      seibergWittenAt he u η x (R n x, fun i => frameDeriv e i (R n) x) = 0)
    {δ : ℝ} (hb : ∀ n, ∀ x ∈ V, (χ x ∈ Ioo (0 : ℝ) 1 ∨ ∃ i, frameDeriv e i χ x ≠ 0) →
      ‖v n x - R n x‖ ≤ δ)
    {ξ : M → ℝ} (hξ : IsBoundedCutoff e ξ)
    (hξχ : ∀ x, ξ x ≠ 0 → (χ x = 0 ∨ χ x = 1) ∧ ∀ i, frameDeriv e i χ x = 0) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → M → ℂ) (w : ℕ → M → C₇) (hw : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (w n))
      (c₀ : Configuration he) (B : ℝ),
      StrictMono φ ∧ (∀ n, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g n)) ∧ (∀ n x, ‖g n x‖ = 1) ∧
      (∀ n x, w n x = (spinorSMul (direction he u x) (g n x)⁻¹
          (χ x • v (φ n) x + (1 - χ x) • R (φ n) x).1,
        fun i => (χ x • v (φ n) x + (1 - χ x) • R (φ n) x).2 i +
          2 * ((g n x)⁻¹ * frameDeriv e i (g n) x).im)) ∧
      (∀ n, ‖smoothJet he (hw n)‖ ≤ B) ∧
      Tendsto (fun n => jetSmul he hξ (smoothJet he (hw n))) atTop (𝓝 c₀) := by
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu.1 hu.2
  obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu.1 hu.2
  obtain ⟨F₀, hF₀⟩ := exists_monopoleConstLp he hu.1 hu.2 η (memLp_pi_iff.2 hη)
  have hF : ∀ c, ⇑(F₀ + L c + Q c c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x) :=
    fun c => (coeFn_monopoleValue hF₀ hL hQ c).1
  have := isFiniteMeasure_frameVolume he
  obtain ⟨B, hB⟩ := exists_norm_cap_le he hV hχ hI hone δ
  set c : ℕ → M → C₇ := fun n x => χ x • v n x + (1 - χ x) • R n x
  have hc : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (c n) := fun n => contMDiff_cap hV hχ hone (hv n) (hR n)
  have hval : ∀ n, ∀ᵐ x ∂frameVolume e,
      ‖(F₀ + L (smoothJet he (hc n)) + Q (smoothJet he (hc n)) (smoothJet he (hc n)) :
        Lp C₇ 2 (frameVolume e)) x‖ ≤ |B| := fun n => by
    filter_upwards [hF (smoothJet he (hc n)), coeFn_smoothJet he (hc n)] with x h1 h2
    rw [h1, h2]
    exact (hB u η (v n) (R n) (hv n) (hR n) (hsol n) (hRsol n) (hb n) x).trans (le_abs_self B)
  set B' := ((frameVolume e univ).toNNReal : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * |B|
  obtain ⟨C, hC⟩ := exists_contMDiff_gauge_norm_le hE hu hη hF B'
  have hnorm : ∀ n, ‖F₀ + L (smoothJet he (hc n)) +
      Q (smoothJet he (hc n)) (smoothJet he (hc n))‖ ≤ B' := fun n => by
    exact Lp.norm_le_of_ae_bound (abs_nonneg B) (hval n)
  choose g w hw hg hg1 hform hco hle using fun n => hC (c n) (hc n) (hnorm n)
  have hzero : ∀ n, ∀ᵐ x ∂frameVolume e, ξ x ≠ 0 →
      seibergWittenAt he u η x ((smoothJet he (hw n)).1 x) = 0 := fun n => by
    filter_upwards [(isGaugeImage_smoothJet (hg n) (hc n) (hw n) (hform n)).ae_seibergWittenAt hE hu
      η (isGaugeTransformation_of_smooth he (hg n) (hg1 n)), coeFn_smoothJet he (hc n)]
      with x h1 h2 hx
    rw [h1, h2]
    have h0 : seibergWittenAt he u η x (c n x, fun i => frameDeriv e i (c n) x) = 0 := by
      obtain ⟨h01, hdχ⟩ := hξχ x hx
      by_cases hxV : x ∈ V
      · have hvd := (hv n).mdifferentiableAt (by simp) (x := x)
        have hRd := ((hR n).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
        have hχd : MDifferentiableAt I 𝓘(ℝ) χ x := hχ.mdifferentiableAt (by simp)
        have hd : ∀ i, frameDeriv e i (c n) x =
            χ x • frameDeriv e i (v n) x + (1 - χ x) • frameDeriv e i (R n) x := fun i => by
          refine (frameDeriv_cap i hvd hRd hχd).trans ?_
          rw [hdχ i]
          module
        rw [funext hd]
        simp only [c]
        rcases h01 with h | h
        · simp only [h, zero_smul, zero_add, sub_zero, one_smul]
          exact hRsol n x hxV (by rw [h]; norm_num)
        · simp only [h, one_smul, sub_self, zero_smul, add_zero]
          exact hsol n x (by rw [h]; norm_num)
      · have hev : c n =ᶠ[𝓝 x] v n := by
          filter_upwards [hone x hxV] with y hy
          simp [c, hy]
        have hd' : ∀ i, frameDeriv e i (c n) x = frameDeriv e i (v n) x := fun i =>
          congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e i x)) hev.mfderiv_eq
        rw [hev.eq_of_nhds, funext hd']
        exact hsol n x (by rw [(hone x hxV).self_of_nhds]; norm_num)
    rw [h0]
    exact Prod.ext (by simp [spinorSMul]) rfl
  obtain ⟨φ, c₀, hφ, hlim⟩ := exists_subseq_tendsto_cutoff hE hu hη hξ.contMDiff
    (C := jetSmul he hξ) (coeFn_jetSmul he hξ) (c := fun n => smoothJet he (hw n)) hle hco hzero
  exact ⟨φ, fun n => g (φ n), fun n => w (φ n), fun n => hw (φ n), c₀, C, hφ, fun n => hg _,
    fun n => hg1 _, fun n => hform _, fun n => hle _, hlim⟩

end SeibergWitten

end

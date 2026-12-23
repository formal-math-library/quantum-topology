/-
Conjugations of monopoles on a manifold with an end, made trivial far along the end.
-/
import Canon.Lemmas.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationLimit.Ball
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftConvergence
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Assembly
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Phase
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutting a conjugation off along an end

Let a conjugation of two configurations on a manifold with an end tend to one along the end, where
both fields have one direction and both configurations differ from one constant solution by
jets of class `L²_1`.  Far out it is the phase of a small angle, and the angle and its derivative
are bounded by the two differences.  Taking the angle back beyond a depth gives conjugations which
are one outside compact sets and carry the first configuration to configurations that tend to the
second in `L²_1`.

## Main results

* `SeibergWitten.frameDeriv_conjugated`: the jet of a conjugate configuration.
* `SeibergWitten.Cylinder.exists_cut_conjugations`: the conjugations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The jet of a conjugate configuration is the conjugate of the jet. -/
theorem frameDeriv_conjugated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (x : M) :
    ((((f x).1 * g x, (f x).2 + conjugationForm he u g x), fun i => frameDeriv e i
      (fun y => ((f y).1 * g y, (f y).2 + conjugationForm he u g y)) x) : C₇ × (Fin 3 → C₇)) =
      conjugationJet he u g x (f x, fun i => frameDeriv e i f x) := by
  set p := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set q := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have hs : ContMDiff I 𝓘(ℝ, C₇) ∞
      fun y => ((f y).1 * g y, (f y).2 + conjugationForm he u g y) :=
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (p.contMDiff.comp hf) hg).prodMk_space
      ((q.contMDiff.comp hf).add (contMDiff_conjugationForm hdir hg))
  refine Prod.ext rfl (funext fun i => Prod.ext ?_ ?_)
  · refine ((frameDeriv_clm_apply e i p (hs.mdifferentiableAt (by simp))).symm).trans ?_
    show frameDeriv e i (fun y => (f y).1 * g y) x = _
    rw [frameDeriv_fun_mul e i (p := fun y => (f y).1)
      ((p.contMDiff.comp hf).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
      add_comm]
    show frameDeriv e i (fun y => p (f y)) x * _ + _ = _
    rw [frameDeriv_clm_apply e i p (hf.mdifferentiableAt (by simp))]
    rfl
  · refine ((frameDeriv_clm_apply e i q (hs.mdifferentiableAt (by simp))).symm).trans ?_
    show frameDeriv e i (fun y => q (f y) + conjugationForm he u g y) x = _
    rw [frameDeriv_fun_add e i (f := fun y => q (f y))
      ((q.contMDiff.comp hf).mdifferentiableAt (by simp))
      ((contMDiff_conjugationForm hdir hg).mdifferentiableAt (by simp))]
    show frameDeriv e i (fun y => q (f y)) x + _ = _
    rw [frameDeriv_clm_apply e i q (hf.mdifferentiableAt (by simp))]
    rfl

namespace Cylinder

/-- The angle of a sine is at most twice the sine. -/
private theorem abs_arcsin_le_two_mul {b : ℝ} (hb : |b| ≤ 1) : |Real.arcsin b| ≤ 2 * |b| := by
  have h := Real.mul_abs_le_abs_sin (x := Real.arcsin b)
    (abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin b, Real.arcsin_le_pi_div_two b⟩)
  rw [Real.sin_arcsin (abs_le.1 hb).1 (abs_le.1 hb).2] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le_two)
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (abs_nonneg _) ?_
  rw [← mul_div_assoc, le_div_iff₀ Real.pi_pos]
  linarith [Real.pi_le_four]

/-- The first two derivatives of the smooth transition are bounded. -/
private theorem exists_bound_smoothTransition : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t, |deriv Real.smoothTransition t| ≤ C ∧ |deriv (deriv Real.smoothTransition) t| ≤ C := by
  have hψ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 := (contDiff_infty_iff_deriv.1 hψ).2
  have hd : ∀ t ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition t = 0 := fun t ht => by
    rcases lt_or_ge t 0 with h | h
    · exact (show Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) by
        filter_upwards [Iio_mem_nhds h] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)).deriv_eq.trans (deriv_const _ _)
    · have h2 : 1 < t := not_le.1 fun h2 => ht ⟨h, h2⟩
      exact (show Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) by
        filter_upwards [Ioi_mem_nhds h2] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)).deriv_eq.trans (deriv_const _ _)
  have hc1 : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro isCompact_Icc hd
  obtain ⟨A, hA⟩ := h1.continuous.bounded_above_of_compact_support hc1
  obtain ⟨B, hB⟩ := (h1.continuous_deriv (by simp)).bounded_above_of_compact_support hc1.deriv
  exact ⟨max A B, ((norm_nonneg _).trans (hA 0)).trans (le_max_left _ _), fun t =>
    ⟨(Real.norm_eq_abs _).symm.trans_le ((hA t).trans (le_max_left _ _)),
      (Real.norm_eq_abs _).symm.trans_le ((hB t).trans (le_max_right _ _))⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : N) → TangentSpace I x} {τ : N → ℝ} {c R : N → C₇}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- A function of the exhaustion cuts with bounded derivatives of first and second order where
the end is cylindrical. -/
private theorem abs_frameDeriv_comp_exhaustion_le (hend : IsCylindricalEnd he u τ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hC : ∀ t, |deriv φ t| ≤ C ∧ |deriv (deriv φ) t| ≤ C)
    {x : N} (hx : 0 < τ x) (i l : Fin 3) :
    |frameDeriv e i (fun y => φ (τ y)) x| ≤ C ∧
      |frameDeriv e i (frameDeriv e l fun y => φ (τ y)) x| ≤ C := by
  have hτ : ∀ y, MDifferentiableAt I 𝓘(ℝ) τ y := fun y =>
    hend.contMDiff.mdifferentiableAt (by simp)
  have hfirst : ∀ (F : ℝ → ℝ) (m : Fin 3) y, Differentiable ℝ F →
      frameDeriv e m (fun z => F (τ z)) y = deriv F (τ y) * frameDeriv e m τ y := fun F m y hF => by
    rw [frameDeriv_comp (hF (τ y)) (hτ y) m, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  have hle : ∀ y, 0 < τ y → ∀ m, |frameDeriv e m τ y| ≤ 1 := fun y hy m => by
    rw [hend.abs_frameDeriv_eq y hy m]
    split_ifs <;> norm_num
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  refine ⟨?_, ?_⟩
  · rw [hfirst φ i x (hφ.differentiable (by simp)), abs_mul]
    exact (mul_le_mul (hC _).1 (hle x hx i) (abs_nonneg _) hC0).trans (mul_one C).le
  -- the derivative of the exhaustion is locally constant
  set a := frameDeriv e l τ x
  have hconst : frameDeriv e l τ =ᶠ[𝓝 x] fun _ => a := by
    have hc : Continuous (frameDeriv e l τ) := continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he l).continuous hend.contMDiff (by simp)
    filter_upwards [(isOpen_lt continuous_const hend.contMDiff.continuous).mem_nhds hx,
      hc.continuousAt.eventually (Metric.ball_mem_nhds a one_pos)] with y hy hd
    have h1 := hend.abs_frameDeriv_eq y hy l
    have h2 : |a| = if l = 2 then 1 else 0 := hend.abs_frameDeriv_eq x hx l
    rw [← h2] at h1
    rcases abs_eq_abs.1 h1 with h | h
    · exact h
    · rw [h, Real.dist_eq, show -a - a = -(2 * a) by ring, abs_neg, abs_mul, abs_two] at hd
      split_ifs at h2 with hl
      · linarith
      · rw [abs_eq_zero.1 h2] at h ⊢
        simpa using h
  have hev : (frameDeriv e l fun y => φ (τ y)) =ᶠ[𝓝 x] fun y => deriv φ (τ y) * a := by
    filter_upwards [hconst] with y hy
    rw [hfirst φ l y (hφ.differentiable (by simp)), hy]
  have hφ' := (contDiff_infty_iff_deriv.1 hφ).2
  rw [frameDeriv_congr_germ i hev,
    hfirst (fun t => deriv φ t * a) i x ((hφ'.differentiable (by simp)).mul_const a),
    deriv_mul_const ((hφ'.differentiable (by simp)) _), abs_mul, abs_mul]
  exact (mul_le_mul ((mul_le_mul (hC _).2 (hle x hx l) (abs_nonneg _) hC0).trans (mul_one C).le)
    (hle x hx i) (abs_nonneg _) hC0).trans (mul_one C).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- Far out a conjugation which tends to one is the phase of a small angle, defined everywhere. -/
private theorem exists_angle (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I N)) ∧ ∀ x, v x ≠ 0)
    {R₁ : ℝ} (huv : ∀ x, R₁ < τ x → direction he u x = direction he v x)
    {Γ : N → ℍ[ℝ]} (hΓ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Γ) (hΓ1 : ∀ x, normSq (Γ x) = 1)
    (hgc : ∀ x, imQ (direction he v x) = star (Γ x) * imQ (direction he u x) * Γ x)
    (hlim : Tendsto Γ (comap τ atTop) (𝓝 1)) :
    ∃ (L : ℝ) (θ : N → ℝ), R₁ < L ∧ 0 < L ∧ ContMDiff I 𝓘(ℝ) ∞ θ ∧
      ∀ x, L < τ x → Γ x = phaseQuat (direction he v x) (θ x) ∧
        |θ x| ≤ 2 * ‖Γ x - 1‖ ∧ |θ x| ≤ 1 := by
  have hvd := contMDiff_direction he v hv.1 hv.2
  have hn : ∀ x, direction he v x ⬝ᵥ direction he v x = 1 := fun x =>
    dotProduct_direction_self he v (hv.2 x)
  have hnorm : ∀ x, ‖Γ x‖ = 1 := fun x => by
    have h := hΓ1 x
    rw [normSq_eq_norm_mul_self] at h
    exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (Γ x)])
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_comap.1
    (Metric.tendsto_nhds.1 hlim (1 / 2) (by norm_num)))
  set L₀ := max (max R₁ 0) L₁
  have hL : ∀ x, L₀ < τ x → R₁ < τ x ∧ ‖Γ x - 1‖ < 1 / 2 := fun x hx => by
    simp only [L₀, max_lt_iff] at hx
    exact ⟨hx.1.1, by simpa [dist_eq_norm] using hL₁ _ hx.2.le x rfl⟩
  set β : N → ℝ := fun x => imVec (Γ x) ⬝ᵥ direction he v x
  have hβ : ContMDiff I 𝓘(ℝ) ∞ β := by
    have h1 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 ⬝ᵥ p.2 := by
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    exact h1.comp_contMDiff ((imVecCLM.contMDiff.comp hΓ).prodMk_space hvd)
  have hfar : ∀ x, L₀ < τ x → |β x| < 1 ∧ |β x| ≤ ‖Γ x - 1‖ ∧
      Γ x = phaseQuat (direction he v x) (Real.arcsin (β x)) := fun x hx => by
    obtain ⟨hR₁, h12⟩ := hL x hx
    have hc := hgc x
    rw [huv x hR₁] at hc
    have hcomm : Γ x * imQ (direction he v x) = imQ (direction he v x) * Γ x := by
      conv_lhs => rw [hc, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hΓ1,
        Quaternion.coe_one, one_mul]
    have h2 := (eq_re_add_smul_imQ_of_commute (hn x) hcomm.symm).2
    rw [hΓ1] at h2
    have h3 : ‖Γ x - 1‖ ^ 2 = 2 - 2 * (Γ x).re := by
      rw [norm_sub_sq_real, hnorm, Quaternion.inner_def]
      simp
      ring
    have hre : 1 / 2 < (Γ x).re := by nlinarith [norm_nonneg (Γ x - 1)]
    have hre1 : (Γ x).re ≤ 1 := by nlinarith [sq_nonneg (β x), sq_nonneg ((Γ x).re - 1)]
    have hβ1 : |β x| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]
      nlinarith
    refine ⟨hβ1, ?_, eq_phaseQuat_of_commute (hn x) hcomm.symm ?_ ?_⟩
    · refine (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [sq_abs, h3]
      nlinarith
    · rw [Real.cos_arcsin, show 1 - β x ^ 2 = (Γ x).re ^ 2 by linarith,
        Real.sqrt_sq (by linarith)]
    · rw [Real.sin_arcsin (abs_le.1 hβ1.le).1 (abs_le.1 hβ1.le).2]
  refine ⟨L₀ + 2, fun x => Real.smoothTransition (τ x - (L₀ + 1)) * Real.arcsin (β x),
    ?_, ?_, fun x => ?_, fun x hx => ?_⟩
  · simp only [L₀]
    linarith [le_max_left R₁ 0, le_max_left (max R₁ 0) L₁]
  · simp only [L₀]
    linarith [le_max_right R₁ 0, le_max_left (max R₁ 0) L₁]
  · rcases lt_or_ge L₀ (τ x) with hx | hx
    · have hb1 := abs_lt.1 (hfar x hx).1
      exact ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
          |>.comp_contMDiffAt (f := τ) (hτ x)).mul
        ((Real.contDiffAt_arcsin hb1.1.ne' hb1.2.ne).comp_contMDiffAt (hβ x))
    · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage hτ.continuous).mem_nhds
        (show τ x < L₀ + 1 by linarith)] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [show τ y < L₀ + 1 from hy]), zero_mul]
  · obtain ⟨hβ1, hβle, hΓx⟩ := hfar x (by linarith)
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    have h := abs_arcsin_le_two_mul hβ1.le
    exact ⟨hΓx, by linarith, by linarith [(hL x (by linarith)).2]⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- Let `h` be the translate of `f` by the phase of a small angle near a point.  Then the
translate of `h` by a multiple of the angle is as near to `h` as `f` and `h` are to the constant
solution. -/
private theorem norm_jet_phaseGauge_sub_le
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I N)) ∧ ∀ x, v x ≠ 0)
    {f h : N → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hh : ContMDiff I 𝓘(ℝ, C₇) ∞ h)
    {θ η : N → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hη : ContMDiff I 𝓘(ℝ) ∞ η) {x : N}
    (hev : h =ᶠ[𝓝 x] phaseGauge he v θ f) {W C A Bi : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hBi : 0 ≤ Bi) (hη1 : |η x| ≤ 1)
    (hdη : ∀ i j, |frameDeriv e i η x| ≤ C ∧ |frameDeriv e i (frameDeriv e j η) x| ≤ C)
    (hθ1 : |θ x| ≤ 1) (hθA : |θ x| ≤ A * W) (hθf : |θ x| * ‖(f x).1‖ ≤ 3 * W)
    (hd : ∀ j, |(h x).2 j - (f x).2 j| ≤ W) (hdf : ∀ i, ‖frameDeriv e i f x‖ ≤ W)
    (hdh : ∀ i, ‖frameDeriv e i h x‖ ≤ W)
    (hdn : ∀ i, ‖imQ (frameDeriv e i (direction he v) x)‖ ≤ Bi) :
    ‖((phaseGauge he v (fun y => η y * θ y) h x - h x, fun i => frameDeriv e i
        (phaseGauge he v (fun y => η y * θ y) h) x - frameDeriv e i h x) :
          C₇ × (Fin 3 → C₇))‖ ≤ (10 + 20 * C + 6 * Bi + 4 * (C * A)) * W := by
  have hn : ∀ y, direction he v y ⬝ᵥ direction he v y = 1 := fun y =>
    dotProduct_direction_self he v (hv.2 y)
  have hN : ‖imQ (direction he v x)‖ = 1 := norm_imQ (hn x)
  have hh1 : ‖(h x).1‖ = ‖(f x).1‖ := by
    rw [hev.eq_of_nhds]
    simp [phaseGauge, norm_phaseQuat (hn x)]
  set k : N → ℝ := fun y => η y * θ y
  have hk : ContMDiff I 𝓘(ℝ) ∞ k := hη.mul hθ
  have hdθ : ∀ j, |frameDeriv e j θ x| ≤ W := fun j => by
    have e1 : (h x).2 j - (f x).2 j = 2 * frameDeriv e j θ x := by
      rw [hev.eq_of_nhds]
      simp [phaseGauge]
    have e2 := hd j
    rw [e1, abs_mul, abs_two] at e2
    linarith [abs_nonneg (frameDeriv e j θ x)]
  have hdh' : ∀ i, frameDeriv e i h x = (frameDeriv e i θ x • ((f x).1 *
        (phaseQuat (direction he v x) (θ x) * imQ (direction he v x))) +
      ((frameDeriv e i f x).1 * phaseQuat (direction he v x) (θ x) +
        Real.sin (θ x) • ((f x).1 * imQ (frameDeriv e i (direction he v) x))),
      (frameDeriv e i f x).2 + (2 : ℝ) • fun j => frameDeriv e i (frameDeriv e j θ) x) :=
    fun i => (frameDeriv_congr_germ i hev).trans (frameDeriv_phaseGauge hv hf hθ x i)
  have hddθ : ∀ i j, |frameDeriv e i (frameDeriv e j θ) x| ≤ W := fun i j => by
    have e1 : (frameDeriv e i h x).2 j =
        (frameDeriv e i f x).2 j + 2 * frameDeriv e i (frameDeriv e j θ) x := by
      rw [hdh' i]
      simp
    have e2 := ((norm_le_pi_norm _ j).trans (norm_snd_le _)).trans (hdh i)
    have e3 := ((norm_le_pi_norm _ j).trans (norm_snd_le _)).trans (hdf i)
    rw [Real.norm_eq_abs, abs_le] at e2 e3
    rw [abs_le]
    constructor <;> linarith [e2.1, e2.2, e3.1, e3.2]
  have hsin : ∀ i (t : ℝ), |t| * ‖(f x).1‖ ≤ 3 * W →
      |Real.sin t| * (‖(f x).1‖ * ‖imQ (frameDeriv e i (direction he v) x)‖) ≤ 3 * Bi * W :=
    fun i t ht => calc
      _ ≤ |t| * (‖(f x).1‖ * Bi) :=
        mul_le_mul Real.abs_sin_le_abs (mul_le_mul_of_nonneg_left (hdn i) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = |t| * ‖(f x).1‖ * Bi := (mul_assoc _ _ _).symm
      _ ≤ 3 * W * Bi := mul_le_mul_of_nonneg_right ht hBi
      _ = _ := by ring
  have hdθf : ∀ i, |frameDeriv e i θ x| * ‖(f x).1‖ ≤ (2 + 3 * Bi) * W := fun i => by
    have e1 := congrArg Prod.fst (hdh' i)
    simp only at e1
    rw [← sub_eq_iff_eq_add] at e1
    have e2 := congrArg (‖·‖) e1
    simp only [norm_smul, norm_mul, norm_phaseQuat (hn x), hN, mul_one, Real.norm_eq_abs] at e2
    rw [← e2]
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    rw [norm_mul, norm_smul, norm_mul, norm_phaseQuat (hn x), mul_one, Real.norm_eq_abs]
    linarith [(norm_fst_le (frameDeriv e i h x)).trans (hdh i),
      (norm_fst_le (frameDeriv e i f x)).trans (hdf i), hsin i (θ x) hθf]
  -- the multiple
  have hks : |k x| ≤ |θ x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hη1
  have hkf : |k x| * ‖(f x).1‖ ≤ 3 * W :=
    (mul_le_mul_of_nonneg_right hks (norm_nonneg _)).trans hθf
  have hdk : ∀ j y, frameDeriv e j k y = η y * frameDeriv e j θ y + frameDeriv e j η y * θ y :=
    fun j y => frameDeriv_fun_mul e j (hη.mdifferentiableAt (by simp))
      (hθ.mdifferentiableAt (by simp))
  have hsm : ∀ {w : N → ℝ}, ContMDiff I 𝓘(ℝ) ∞ w → ∀ j,
      ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e j w) := fun hw j =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hw
  have hddk : ∀ i j, |frameDeriv e i (frameDeriv e j k) x| ≤ (2 * C + 1) * W + C * A * W :=
    fun i j => by
    rw [show frameDeriv e j k = fun y => η y * frameDeriv e j θ y +
        frameDeriv e j η y * θ y from funext (hdk j),
      frameDeriv_fun_add e i (f := fun y => η y * frameDeriv e j θ y)
        (g := fun y => frameDeriv e j η y * θ y)
        ((hη.mul (hsm hθ j)).mdifferentiableAt (by simp))
        (((hsm hη j).mul hθ).mdifferentiableAt (by simp)),
      frameDeriv_fun_mul e i (hη.mdifferentiableAt (by simp))
        ((hsm hθ j).mdifferentiableAt (by simp)),
      frameDeriv_fun_mul e i ((hsm hη j).mdifferentiableAt (by simp))
        (hθ.mdifferentiableAt (by simp))]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    have a1 := mul_le_mul hη1 (hddθ i j) (abs_nonneg _) zero_le_one
    have a2 := mul_le_mul (hdη i j).1 (hdθ j) (abs_nonneg _) hC
    have a3 := mul_le_mul (hdη j j).1 (hdθ i) (abs_nonneg _) hC
    have a4 := mul_le_mul (hdη i j).2 hθA (abs_nonneg _) hC
    linarith
  have hdk1 : ∀ j, |frameDeriv e j k x| ≤ (C * A + 1) * W := fun j => by
    rw [hdk j x]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have a1 := mul_le_mul hη1 (hdθ j) (abs_nonneg _) zero_le_one
    have a2 := mul_le_mul (hdη j j).1 hθA (abs_nonneg _) hC
    linarith
  have hdkf : ∀ j, |frameDeriv e j k x| * ‖(f x).1‖ ≤ (3 * C + 2 + 3 * Bi) * W := fun j => by
    rw [hdk j x]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans ?_
    simp only [abs_mul, add_mul, mul_assoc]
    have a1 := mul_le_mul hη1 (hdθf j) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one
    have a2 := mul_le_mul (hdη j j).1 hθf (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hC
    linarith
  have hCA : 0 ≤ C * A * W := mul_nonneg (mul_nonneg hC hA) hW
  have hCW : 0 ≤ C * W := mul_nonneg hC hW
  have hBW : 0 ≤ Bi * W := mul_nonneg hBi hW
  have hP1 := norm_phaseQuat_sub_one_le (hn x) (k x)
  have h0 : 0 ≤ (10 + 20 * C + 6 * Bi + 4 * (C * A)) * W := by linarith
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩,
    (pi_norm_le_iff_of_nonneg h0).2 fun i => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · simp only [phaseGauge, Prod.fst_sub, ← mul_sub_one]
    rw [norm_mul, hh1, mul_comm]
    refine (mul_le_mul_of_nonneg_right hP1 (norm_nonneg _)).trans (hkf.trans ?_)
    linarith
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    simp only [phaseGauge, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left,
      Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_two]
    linarith [hdk1 j]
  · dsimp only
    rw [frameDeriv_phaseGauge hv hh hk x i, Prod.fst_sub]
    dsimp only
    rw [add_sub_assoc, add_sub_right_comm, ← mul_sub_one]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    simp only [norm_smul, norm_mul, norm_phaseQuat (hn x), hN, mul_one, Real.norm_eq_abs, hh1]
    have a2 : ‖(frameDeriv e i h x).1‖ * ‖phaseQuat (direction he v x) (k x) - 1‖ ≤ W * 1 :=
      mul_le_mul ((norm_fst_le _).trans (hdh i)) (hP1.trans (hks.trans hθ1)) (norm_nonneg _) hW
    linarith [hdkf i, hsin i (k x) hkf]
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    dsimp only
    rw [frameDeriv_phaseGauge hv hh hk x i]
    simp only [Prod.snd_sub, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_two]
    linarith [hddk i j]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Beyond a depth the difference of a cut conjugate from the second configuration is bounded by
the jets. -/
private theorem exists_bound_cut (hend : IsCylindricalEnd he u τ)
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I N)) ∧ ∀ x, v x ≠ 0)
    {R₁ b s L : ℝ} (hs : s ≠ 0) (hL : R₁ < L) (hL0 : 0 < L)
    (htail : ∀ x, R₁ < τ x →
      c x = ((s : ℍ[ℝ]), 0) ∧ R x = ((s : ℍ[ℝ]), 0) ∧ direction he u x = direction he v x)
    (hb : ∀ x, R₁ < τ x → ∀ i, ‖frameDeriv e i (direction he u) x‖ ≤ b)
    {f h : N → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hh : ContMDiff I 𝓘(ℝ, C₇) ∞ h)
    {d D : Configuration he}
    (hd : ∀ᵐ x ∂frameVolume e,
      d.1 x = (f x - c x, fun i => frameDeriv e i f x - frameDeriv e i c x))
    (hD : ∀ᵐ x ∂frameVolume e,
      D.1 x = (h x - R x, fun i => frameDeriv e i h x - frameDeriv e i R x))
    {Γ : N → ℍ[ℝ]}
    (hgf : ∀ x, h x = ((f x).1 * Γ x, (f x).2 + conjugationForm he u Γ x))
    {θ : N → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hθΓ : ∀ x, L < τ x → Γ x = phaseQuat (direction he v x) (θ x) ∧
      |θ x| ≤ 2 * ‖Γ x - 1‖ ∧ |θ x| ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ᵐ x ∂frameVolume e, L + 1 + n ≤ τ x →
      ‖((phaseGauge he v (fun y => -Real.smoothTransition (τ y - (L + 1 + n)) * θ y) h x - h x,
        fun i => frameDeriv e i (phaseGauge he v
          (fun y => -Real.smoothTransition (τ y - (L + 1 + n)) * θ y) h) x -
            frameDeriv e i h x) : C₇ × (Fin 3 → C₇))‖ ≤ K * (‖d.1 x‖ + ‖D.1 x‖) := by
  have hτc := hend.contMDiff.continuous
  have hvd := contMDiff_direction he v hv.1 hv.2
  have hn : ∀ x, direction he v x ⬝ᵥ direction he v x = 1 := fun x =>
    dotProduct_direction_self he v (hv.2 x)
  obtain ⟨C, hC0, hC⟩ := exists_bound_smoothTransition
  refine ⟨10 + 20 * C + 6 * (‖imQCLM‖ * |b|) + 4 * (C * (2 / |s|)), by positivity, fun n => ?_⟩
  filter_upwards [hd, hD] with x hdx hDx hxa
  have hxL : L < τ x := by linarith [n.cast_nonneg (α := ℝ)]
  have hR₁ : R₁ < τ x := hL.trans hxL
  obtain ⟨hΓx, hθ2, hθ1⟩ := hθΓ x hxL
  obtain ⟨hc, hR, -⟩ := htail x hR₁
  have hopen : IsOpen {y | R₁ < τ y} := isOpen_lt continuous_const hτc
  have hWf : ‖f x - ((s : ℍ[ℝ]), 0)‖ ≤ ‖d.1 x‖ := by
    rw [hdx, ← hc]
    exact norm_fst_le ((f x - c x, _) : C₇ × (Fin 3 → C₇))
  have hWh : ‖h x - ((s : ℍ[ℝ]), 0)‖ ≤ ‖D.1 x‖ := by
    rw [hDx, ← hR]
    exact norm_fst_le ((h x - R x, _) : C₇ × (Fin 3 → C₇))
  have hdf : ∀ i, ‖frameDeriv e i f x‖ ≤ ‖d.1 x‖ := fun i => by
    rw [hdx]
    refine le_trans (le_of_eq_of_le ?_ (norm_le_pi_norm _ i)) (norm_snd_le _)
    simp [frameDeriv_eq_zero_of_eqOn hopen (fun y hy => (htail y hy).1) hR₁ i]
  have hdh : ∀ i, ‖frameDeriv e i h x‖ ≤ ‖D.1 x‖ := fun i => by
    rw [hDx]
    refine le_trans (le_of_eq_of_le ?_ (norm_le_pi_norm _ i)) (norm_snd_le _)
    simp [frameDeriv_eq_zero_of_eqOn hopen (fun y hy => (htail y hy).2.1) hR₁ i]
  have hd0 : 0 ≤ ‖d.1 x‖ := norm_nonneg _
  have hD0 : 0 ≤ ‖D.1 x‖ := norm_nonneg _
  have hnorm : ‖Γ x‖ = 1 := by rw [hΓx]; exact norm_phaseQuat (hn x) _
  have hsθ : |s| * |θ x| ≤ 2 * (‖d.1 x‖ + ‖D.1 x‖) := by
    have e1 : s • (Γ x - 1) =
        (h x - ((s : ℍ[ℝ]), 0)).1 - (f x - ((s : ℍ[ℝ]), 0)).1 * Γ x := by
      rw [Prod.fst_sub, Prod.fst_sub, sub_mul, Quaternion.coe_mul_eq_smul, hgf x, smul_sub,
        show (s : ℍ[ℝ]) = s • 1 by simp [Algebra.smul_def]]
      abel
    have e2 : |s| * ‖Γ x - 1‖ ≤ ‖d.1 x‖ + ‖D.1 x‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul, e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hnorm, mul_one]
      linarith [(norm_fst_le (h x - ((s : ℍ[ℝ]), 0))).trans hWh,
        (norm_fst_le (f x - ((s : ℍ[ℝ]), 0))).trans hWf]
    linarith [mul_le_mul_of_nonneg_left hθ2 (abs_nonneg s)]
  refine norm_jet_phaseGauge_sub_le hv hf hh hθ
    (η := fun y => -Real.smoothTransition (τ y - (L + 1 + n)))
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).neg.comp_contMDiff
      hend.contMDiff) ?_ (by positivity) hC0 (by positivity) (by positivity) ?_ (fun i j => ?_)
    hθ1 ?_ ?_ (fun j => ?_) (fun i => (hdf i).trans (by linarith))
    (fun i => (hdh i).trans (by linarith)) fun i => ?_
  · filter_upwards [(isOpen_lt continuous_const hτc).mem_nhds hxL] with y hy
    have hΓev : Γ =ᶠ[𝓝 y] fun z => phaseQuat (direction he v z) (θ z) := by
      filter_upwards [(isOpen_lt continuous_const hτc).mem_nhds hy] with z hz
      exact (hθΓ z hz).1
    rw [hgf y, conjugationForm_congr hΓev,
      conjugationForm_congr_direction (u' := v) (htail y (hL.trans hy)).2.2,
      conjugationForm_phaseQuat hvd hn (hθ.mdifferentiableAt (by simp)), (hθΓ y hy).1]
    simp [phaseGauge, Pi.smul_def]
  · rw [abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · refine abs_frameDeriv_comp_exhaustion_le hend
      (φ := fun t => -Real.smoothTransition (t - (L + 1 + n)))
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).neg
      (fun t => ?_) (hL0.trans hxL) i j
    have e1 : deriv (fun t => -Real.smoothTransition (t - (L + 1 + n))) =
        fun t => -deriv Real.smoothTransition (t - (L + 1 + n)) := funext fun t => by
      rw [deriv.fun_neg, deriv_comp_sub_const]
    rw [e1, deriv.fun_neg, deriv_comp_sub_const, abs_neg, abs_neg]
    exact hC _
  · rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 hs)]
    linarith
  · have e1 : ‖(f x).1‖ ≤ ‖d.1 x‖ + |s| := by
      refine le_trans (le_of_eq_of_le (congrArg _ (sub_add_cancel _ ((s : ℍ[ℝ]))).symm)
        (norm_add_le _ _)) (add_le_add ((norm_fst_le (f x - ((s : ℍ[ℝ]), 0))).trans hWf)
          (le_of_eq ?_))
      simp [Quaternion.norm_coe]
    linarith [mul_le_mul_of_nonneg_left e1 (abs_nonneg (θ x)),
      mul_le_mul_of_nonneg_right hθ1 hd0]
  · have e2 : ‖(h x - ((s : ℍ[ℝ]), 0)).2 j‖ ≤ ‖D.1 x‖ :=
      ((norm_le_pi_norm _ j).trans (norm_snd_le _)).trans hWh
    have e3 : ‖(f x - ((s : ℍ[ℝ]), 0)).2 j‖ ≤ ‖d.1 x‖ :=
      ((norm_le_pi_norm _ j).trans (norm_snd_le _)).trans hWf
    simp only [Prod.snd_sub, sub_zero, Real.norm_eq_abs] at e2 e3
    rw [abs_le] at e2 e3 ⊢
    constructor <;> linarith [e2.1, e2.2, e3.1, e3.2]
  · have e1 : frameDeriv e i (direction he v) x = frameDeriv e i (direction he u) x :=
      frameDeriv_congr_germ i (eventually_of_mem (hopen.mem_nhds hR₁)
        fun y hy => (htail y hy).2.2.symm)
    rw [e1, ← imQCLM_apply]
    exact (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hb x hR₁ i).trans (le_abs_self b)) (norm_nonneg _))

/-- **Conjugations made trivial along an end.**  A conjugation which tends to one can be taken
back beyond any depth; the conjugates of the first configuration then tend to the second. -/
theorem exists_cut_conjugations (hend : IsCylindricalEnd he u τ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I N)) ∧ ∀ x, v x ≠ 0)
    {R₁ b s : ℝ} (hs : s ≠ 0)
    (htail : ∀ x, R₁ < τ x →
      c x = ((s : ℍ[ℝ]), 0) ∧ R x = ((s : ℍ[ℝ]), 0) ∧ direction he u x = direction he v x)
    (hb : ∀ x, R₁ < τ x → ∀ i, ‖frameDeriv e i (direction he u) x‖ ≤ b)
    {f h : N → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hh : ContMDiff I 𝓘(ℝ, C₇) ∞ h)
    {d D : Configuration he}
    (hd : ∀ᵐ x ∂frameVolume e,
      d.1 x = (f x - c x, fun i => frameDeriv e i f x - frameDeriv e i c x))
    (hD : ∀ᵐ x ∂frameVolume e,
      D.1 x = (h x - R x, fun i => frameDeriv e i h x - frameDeriv e i R x))
    {Γ : N → ℍ[ℝ]} (hΓ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Γ) (hΓ1 : ∀ x, normSq (Γ x) = 1)
    (hgc : ∀ x, imQ (direction he v x) = star (Γ x) * imQ (direction he u x) * Γ x)
    (hgf : ∀ x, h x = ((f x).1 * Γ x, (f x).2 + conjugationForm he u Γ x))
    (hlim : Tendsto Γ (comap τ atTop) (𝓝 1)) :
    ∃ (G : ℕ → N → ℍ[ℝ]) (J : ℕ → Configuration he),
      (∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (G n) ∧ (∀ x, normSq (G n x) = 1) ∧
        (∀ x, imQ (direction he v x) = star (G n x) * imQ (direction he u x) * G n x) ∧
        (∃ m, ∀ x, m < τ x → G n x = 1) ∧
        ∀ᵐ x ∂frameVolume e, (J n).1 x =
          conjugationJet he u (G n) x (f x, fun i => frameDeriv e i f x) -
            (h x, fun i => frameDeriv e i h x)) ∧
      Tendsto (fun n => ‖J n‖) atTop (𝓝 0) := by
  have hτc := hend.contMDiff.continuous
  have hvd := contMDiff_direction he v hv.1 hv.2
  have hn : ∀ x, direction he v x ⬝ᵥ direction he v x = 1 := fun x =>
    dotProduct_direction_self he v (hv.2 x)
  obtain ⟨L, θ, hL, hL0, hθ, hθΓ⟩ :=
    exists_angle hend.contMDiff hv (fun x hx => (htail x hx).2.2) hΓ hΓ1 hgc hlim
  obtain ⟨K, hK, hbound⟩ :=
    exists_bound_cut hend hv hs hL hL0 htail hb hf hh hd hD hgf hθ hθΓ
  -- the cut conjugations
  set k : ℕ → N → ℝ := fun n x => -Real.smoothTransition (τ x - (L + 1 + n)) * θ x
  have hk : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (k n) := fun n =>
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).neg.comp_contMDiff
      hend.contMDiff).mul hθ
  set G : ℕ → N → ℍ[ℝ] := fun n x => Γ x * phaseQuat (direction he v x) (k n x)
  have hP : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => phaseQuat (direction he v x) (k n x) :=
    fun n => contMDiff_phaseQuat hvd (hk n)
  have hG : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (G n) := fun n =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hΓ (hP n)
  have hhn : ∀ n, (fun x => ((f x).1 * G n x, (f x).2 + conjugationForm he u (G n) x)) =
      phaseGauge he v (k n) h := fun n => funext fun x => by
    simp only [G, phaseGauge, hgf x, mul_assoc]
    rw [conjugationForm_mul (hΓ.mdifferentiableAt (by simp)) ((hP n).mdifferentiableAt (by simp))
      (normSq_phaseQuat (hn x) _) (hgc x),
      conjugationForm_phaseQuat hvd hn ((hk n).mdifferentiableAt (by simp)), ← add_assoc]
    exact Prod.ext rfl (funext fun i => by simp)
  set F : ℕ → N → C₇ × (Fin 3 → C₇) := fun n x => (phaseGauge he v (k n) h x - h x,
    fun i => frameDeriv e i (phaseGauge he v (k n) h) x - frameDeriv e i h x)
  set W : N → ℝ := fun x => ‖d.1 x‖ + ‖D.1 x‖
  have hWm : MemLp W 2 (frameVolume e) := (Lp.memLp d.1).norm.add (Lp.memLp D.1).norm
  have hle : ∀ n : ℕ, ∀ᵐ x ∂frameVolume e,
      ‖F n x‖ ≤ {y : N | L + 1 + n ≤ τ y}.indicator (fun y => K * W y) x := fun n => by
    filter_upwards [hbound n] with x hx
    by_cases hxa : L + 1 + n ≤ τ x
    · rw [indicator_of_mem (show x ∈ {y : N | L + 1 + n ≤ τ y} from hxa)]
      exact hx hxa
    rw [indicator_of_notMem (show x ∉ {y : N | L + 1 + n ≤ τ y} from hxa)]
    have h0 : ∀ z, τ z < L + 1 + n → k n z = 0 := fun z hz => by
      simp only [k]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), neg_zero, zero_mul]
    have hev : phaseGauge he v (k n) h =ᶠ[𝓝 x] h := by
      filter_upwards [(isOpen_Iio.preimage hτc).mem_nhds (not_le.1 hxa)] with y hy
      have hd0 : ∀ i, frameDeriv e i (k n) y = 0 := fun i =>
        frameDeriv_eq_zero_of_eqOn (isOpen_Iio.preimage hτc) h0 hy i
      simp [phaseGauge, h0 y hy, hd0, ← Pi.zero_def]
    have h2 : ∀ i, frameDeriv e i (phaseGauge he v (k n) h) x = frameDeriv e i h x :=
      fun i => frameDeriv_congr_germ i hev
    simp [F, hev.eq_of_nhds, h2, ← Pi.zero_def]
  -- the jets
  have hS : ∀ n : ℕ, MeasurableSet {y : N | L + 1 + n ≤ τ y} := fun n =>
    (isClosed_le continuous_const hτc).measurableSet
  have hsm : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => phaseGauge he v (k n) h x - h x := fun n =>
    (contMDiff_phaseGauge hv hh (hk n)).sub hh
  have hdF : ∀ n i, frameDeriv e i (fun y => phaseGauge he v (k n) h y - h y) =
      fun x => (F n x).2 i := fun n i => funext fun x => by
    refine eq_sub_of_add_eq ?_
    rw [← frameDeriv_fun_add e i ((hsm n).mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))]
    simp only [sub_add_cancel]
  have hFm : ∀ n, MemLp (F n) 2 (frameVolume e) := fun n => by
    refine ((hWm.const_mul K).indicator (hS n)).mono' ?_ (hle n)
    refine ((hsm n).continuous.prodMk (continuous_pi fun i => ?_)).aestronglyMeasurable
    rw [← hdF n i]
    exact (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hsm n)).continuous
  have hweak : ∀ n i, IsWeakFrameDeriv he i (fun x => (F n x).1) fun x => (F n x).2 i :=
    fun n i => by
      rw [← hdF n i]
      exact isWeakFrameDeriv_frameDeriv he i ((hsm n).of_le (by simp))
  refine ⟨G, fun n => sobolevJetOf he (F n) (hFm n) (hweak n), fun n => ⟨hG n, fun x => ?_,
    fun x => ?_, ⟨L + 2 + n, fun x hx => ?_⟩, ?_⟩, ?_⟩
  · rw [map_mul, hΓ1, normSq_phaseQuat (hn x), one_mul]
  · calc imQ (direction he v x)
        = star (phaseQuat (direction he v x) (k n x)) * imQ (direction he v x) *
            phaseQuat (direction he v x) (k n x) := (star_phaseQuat_mul_imQ_mul (hn x) _).symm
      _ = _ := by simp only [G, star_mul, hgc x, mul_assoc]
  · have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [G, k]
    rw [Real.smoothTransition.one_of_one_le (by linarith), (hθΓ x (by linarith)).1,
      ← phaseQuat_add (hn x), neg_one_mul, add_neg_cancel, phaseQuat_zero]
  · filter_upwards [sobolevJetOf_ae he (F n) (hFm n) (hweak n)] with x hx
    rw [hx, ← frameDeriv_conjugated hdir (hG n) hf x]
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact congrArg (· - h x) (congrFun (hhn n) x).symm
    · show _ = frameDeriv e i (fun y => ((f y).1 * G n y,
        (f y).2 + conjugationForm he u (G n) y)) x - frameDeriv e i h x
      rw [hhn n]
  -- the norms
  have hint : Integrable (fun x => (K * W x) ^ 2) (frameVolume e) :=
    (hWm.const_mul K).integrable_sq
  have hI := tendsto_setIntegral_of_antitone (μ := frameVolume e) (f := fun x => (K * W x) ^ 2)
    (s := fun n : ℕ => {y : N | L + 1 + n ≤ τ y}) hS
    (fun m n hmn x (hx : L + 1 + n ≤ τ x) => show L + 1 + m ≤ τ x by
      linarith [(Nat.cast_le (α := ℝ)).2 hmn]) ⟨0, hint.integrableOn⟩
  have hI0 : (⋂ n : ℕ, {y : N | L + 1 + n ≤ τ y}) = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨n, hn'⟩ := exists_nat_gt (τ x - L - 1)
    linarith [show L + 1 + n ≤ τ x from mem_iInter.1 hx n]
  rw [hI0, setIntegral_empty] at hI
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hI
  rw [Real.sqrt_zero] at hsqrt
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsqrt
  refine Real.le_sqrt_of_sq_le ?_
  dsimp only
  rw [configuration_norm_sq, ← integral_indicator (hS n)]
  refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (hint.indicator (hS n)) ?_
  filter_upwards [sobolevJetOf_ae he (F n) (hFm n) (hweak n), hle n] with x hx hle
  rw [hx]
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (le_of_eq ?_)
  by_cases hxs : x ∈ {y : N | L + 1 + n ≤ τ y}
  · rw [indicator_of_mem hxs, indicator_of_mem hxs]
  · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, zero_pow two_ne_zero]

end Cylinder

end SeibergWitten

end

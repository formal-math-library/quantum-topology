/-
Sections with zeros along closed orbits from spinors with zeros near them.
-/
import Canon.Lemmas.EulerStructure.Locus.WindingLog
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.SeibergWitten.VortexLine.FromManifold
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexLine.VortexNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Sections from spinors

A spinor `α` with `v α = α n` whose zeros lie in tubes about closed orbits can be changed in the
tubes to a section that vanishes at the orbits only. The multiplicities are the numbers of turns of
`α` about the orbits.

## Main results

* `SeibergWitten.VortexSurface.exists_log_shell`: periodic functions without zeros on a shell.
* `SeibergWitten.VortexSurface.exists_isOrbitSection_of_hasTurns`: the section.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

/-- **Logarithms on a shell** about a closed orbit: a periodic function without zeros that turns `m`
times about the orbit is `z ^ m`, up to a phase that turns along the orbit and an exponential. -/
theorem exists_log_shell {w : ℝ × ℂ → ℂ} {l r r' : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hw : ContDiffOn ℝ ∞ w {p | ‖p.2‖ < r'})
    (hwl : ∀ t z, ‖z‖ < r' → w (t + l, z) = w (t, z))
    (h0 : ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → ‖p.2‖ < r' → w p ≠ 0) {s : ℝ} (hs : s ∈ Ioo r r') {m : ℕ}
    (hm : SmoothEulerStructure.HasTurns (fun t : ℝ => w (0, s * exp (2 * Real.pi * t * I))) m) :
    ∃ (k : ℤ) (F : ℝ × ℂ → ℂ), ContDiffOn ℝ ∞ F {p | r < ‖p.2‖ ∧ ‖p.2‖ < s} ∧
      (∀ t z, F (t + l, z) = F (t, z)) ∧ ∀ p : ℝ × ℂ, r < ‖p.2‖ → ‖p.2‖ < s →
        w p = exp (2 * Real.pi * I * k * p.1 / l) * p.2 ^ m * exp (F p) := by
  have hs0 : 0 < s := hr.trans hs.1
  have hπ := Real.pi_pos
  set c : ℂ → ℂ := fun z => (max r (min s ‖z‖) / ‖z‖ : ℝ) * z
  have hc {z : ℂ} (hz : z ≠ 0) : ‖c z‖ = max r (min s ‖z‖) := by
    rw [norm_mul, norm_real, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz),
      Real.norm_of_nonneg (hr.le.trans (le_max_left _ _))]
  have hc1 {z : ℂ} (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ s) : c z = z := by
    have : ‖z‖ ≠ 0 := (hr.trans_le hz).ne'
    simp only [c, min_eq_right hz', max_eq_right hz, div_self this, ofReal_one, one_mul]
  have hcs (z : ℂ) : ‖c z‖ < r' := by
    by_cases hz : z = 0
    · simpa [c, hz] using hs0.trans hs.2
    · rw [hc hz]
      exact max_lt (hs.1.trans hs.2) ((min_le_left _ _).trans_lt hs.2)
  obtain ⟨k, d, Φ, hΦ, hΦp, h1⟩ := SmoothEulerStructure.Locus.exists_log_punctured
    (h := fun p => w (p.1 * l / (2 * Real.pi), c p.2)) hs0 (by
      refine hw.continuousOn.comp (ContinuousOn.prodMk (by fun_prop) ?_) fun p hp => hcs p.2
      refine ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_) continuous_snd.continuousOn
      exact (continuous_const.max (continuous_const.min continuous_snd.norm)).continuousOn.div
        continuous_snd.norm.continuousOn fun p hp => norm_ne_zero_iff.2 hp.1)
    (fun p hp hp' => h0 _ ((hc hp).symm ▸ le_max_left _ _) (hcs p.2)) fun t z => by
      have h2 : (t + 2 * Real.pi) * l / (2 * Real.pi) = t * l / (2 * Real.pi) + l := by
        field_simp
      simp only [h2, hwl _ _ (hcs z)]
  set F : ℝ × ℂ → ℂ := fun p => Φ (p.1 * (2 * Real.pi) / l, p.2)
  have h2 (p : ℝ × ℂ) (hp : r ≤ ‖p.2‖) (hp' : ‖p.2‖ ≤ s) :
      w p = exp (2 * Real.pi * I * k * p.1 / l) * p.2 ^ d * exp (F p) := by
    have h3 := h1 (p.1 * (2 * Real.pi) / l, p.2) (norm_pos_iff.1 (hr.trans_le hp)) hp'
    have h4 : p.1 * (2 * Real.pi) / l * l / (2 * Real.pi) = p.1 := by field_simp
    simp only [h4, hc1 hp hp'] at h3
    rw [h3]
    congr 3
    push_cast
    ring
  obtain rfl : d = m := by
    refine SmoothEulerStructure.HasTurns.unique ?_ hm
    have hz (t : ℝ) : ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ = s := by
      have h3 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
      rw [norm_mul, h3, mul_one, norm_real, Real.norm_of_nonneg hs0.le]
    refine ⟨fun t => d * (Real.log s + 2 * Real.pi * t * I) +
      Φ (0, s * exp (2 * Real.pi * t * I)), ?_, fun t => ?_, fun t => ?_⟩
    · exact Continuous.add (by fun_prop) (hΦ.comp_continuous (by fun_prop) fun t =>
        ⟨norm_pos_iff.1 (hs0.trans_eq (hz t).symm), (hz t).le⟩)
    · have h3 := h2 (0, s * exp (2 * Real.pi * t * I)) (hs.1.le.trans_eq (hz t).symm) (hz t).le
      dsimp only
      rw [h3, exp_add, exp_int_mul, exp_add, ← ofReal_exp, Real.exp_log hs0]
      simp [F]
    · have h3 : exp (2 * Real.pi * (t + 1 : ℝ) * I) = exp (2 * Real.pi * t * I) := by
        rw [← exp_periodic (2 * Real.pi * t * I)]
        push_cast
        ring_nf
      simp only [h3]
      push_cast
      ring
  simp only [zpow_natCast] at h2
  refine ⟨k, F, fun p hp => ?_, fun t z => ?_, fun p hp hp' => h2 p hp.le hp'.le⟩
  · have h3 {p : ℝ × ℂ} (hp : r < ‖p.2‖ ∧ ‖p.2‖ < s) : ∀ᶠ p in 𝓝 p, r < ‖p.2‖ ∧ ‖p.2‖ < s :=
      ((isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds hp
    have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (hr.trans hp.1)
    refine (Lasagna.contDiffAt_of_exp_eq (f := fun p => w p *
      (exp (2 * Real.pi * I * k * p.1 / l) * p.2 ^ m)⁻¹) ?_ ?_ ?_).contDiffWithinAt
    · refine ContinuousAt.comp (f := fun p : ℝ × ℂ => (p.1 * (2 * Real.pi) / l, p.2))
        (hΦ.continuousAt ?_) (by fun_prop)
      filter_upwards [h3 (p := (_, p.2)) hp] with q hq
      exact ⟨norm_pos_iff.1 (hr.trans hq.1), hq.2.le⟩
    · refine (hw.contDiffAt ?_).mul (ContDiffAt.inv ?_ ?_)
      · filter_upwards [h3 hp] with q hq using hq.2.trans hs.2
      · exact (((contDiff_phase k l).comp contDiff_fst).mul (contDiff_snd.pow m)).contDiffAt
      · exact mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ hp0)
    · filter_upwards [h3 hp] with q hq
      rw [h2 q hq.1.le hq.2.le, mul_comm, inv_mul_cancel_left₀]
      exact mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (norm_pos_iff.1 (hr.trans hq.1)))
  · have h3 : (t + l) * (2 * Real.pi) / l = t * (2 * Real.pi) / l + 2 * Real.pi := by field_simp
    simp only [F, h3, hΦp]

/-- A periodic function that turns `m` times about a closed orbit near it, changed to a phase times
`z ^ m` at the orbit. -/
theorem exists_eq_pow {w : ℝ × ℂ → ℂ} {l r r' : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hw : ContDiffOn ℝ ∞ w {p | ‖p.2‖ < r'})
    (hwl : ∀ t z, ‖z‖ < r' → w (t + l, z) = w (t, z))
    (h0 : ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → ‖p.2‖ < r' → w p ≠ 0) {s : ℝ} (hs : s ∈ Ioo r r') {m : ℕ}
    (hm : SmoothEulerStructure.HasTurns (fun t : ℝ => w (0, s * exp (2 * Real.pi * t * I))) m) :
    ∃ (k : ℤ) (d : ℝ) (w' : ℝ × ℂ → ℂ), r < d ∧ d < s ∧ ContDiffOn ℝ ∞ w' {p | ‖p.2‖ < s} ∧
      (∀ t z, w' (t + l, z) = w' (t, z)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → w' p = exp (2 * Real.pi * I * k * p.1 / l) * p.2 ^ m) ∧
      (∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → ‖p.2‖ < s → w' p = w p) ∧ ∀ p, w' p = 0 → p.2 = 0 ∧ m ≠ 0 := by
  obtain ⟨k, F, hF, hFl, h⟩ := exists_log_shell hl hr hw hwl h0 hs hm
  obtain ⟨a, ha, ha'⟩ := exists_between hs.1
  obtain ⟨d, hd, hd'⟩ := exists_between ha'
  have ha0 : 0 < a := hr.trans ha
  have hda : 0 < d ^ 2 - a ^ 2 := by nlinarith
  set χ : ℂ → ℝ := fun z => Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / (d ^ 2 - a ^ 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ0 {z : ℂ} (hz : ‖z‖ ≤ a) : χ z = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hda.le)
  have hχ1 {z : ℂ} (hz : d ≤ ‖z‖) : χ z = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hda).2 (by nlinarith))
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (χ p.2 : ℂ) * F p) {p | ‖p.2‖ < s} := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge r ‖p.2‖ with h1 | h1
    · exact ((ofRealCLM.contDiff.comp hχ).comp contDiff_snd).contDiffAt.mul (hF.contDiffAt
        (((isOpen_lt continuous_const continuous_snd.norm).inter
          (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds ⟨h1, hp⟩))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖p.2‖ < a from h1.trans_lt ha)] with q hq
      rw [hχ0 (show ‖q.2‖ < a from hq).le, ofReal_zero, zero_mul]
  refine ⟨k, d, fun p => exp (2 * Real.pi * I * k * p.1 / l) * p.2 ^ m * exp (χ p.2 * F p),
    ha.trans hd, hd', ?_, fun t z => ?_, fun p hp => ?_, fun p hp hp' => ?_, fun p hp => ?_⟩
  · exact (((contDiff_phase k l).comp contDiff_fst).mul (contDiff_snd.pow m)).contDiffOn.mul hG.cexp
  · simp only [phase_add k t hl.ne', hFl]
  · simp only [hχ0 (hp.trans ha.le), ofReal_zero, zero_mul, exp_zero, mul_one]
  · simp only [hχ1 hp, ofReal_one, one_mul]
    exact (h p (by linarith) hp').symm
  · simpa [exp_ne_zero] using hp

/-- The spinor of a section is a smooth function of its value. -/
theorem contDiff_orbitSpinor : ContDiff ℝ ∞ orbitSpinor := by
  have h (w : ℂ) : (orbitSpinor w).re = 0 ∧ (orbitSpinor w).imI = 0 ∧ (orbitSpinor w).imJ = w.re ∧
      (orbitSpinor w).imK = -w.im := ⟨rfl, rfl, rfl, rfl⟩
  have h1 : orbitSpinor = fun z => z.re • orbitSpinor 1 + z.im • orbitSpinor I := by
    funext z
    ext <;> simp [h]
  rw [h1]
  exact (reCLM.contDiff.smul contDiff_const).add (imCLM.contDiff.smul contDiff_const)

/-- In a tube the sections are complex functions. -/
theorem orbitSpinor_firstValue {q : ℍ[ℝ]} (h : imQ ![1, 0, 0] * q = q * imQ ![-1, 0, 0]) :
    orbitSpinor (firstValue q) = q := by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 h2
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [orbitSpinor, firstValue_apply] <;> linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **A section with zeros on the cores** from a spinor with zeros only in the tubes. -/
theorem exists_isOrbitSection_of_hasTurns [T2Space Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
    {T : ι → LinearTube e}
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hv : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → v (T i p) = ![1, 0, 0])
    (hu : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → direction he u (T i p) = ![-1, 0, 0])
    {α : Y → ℍ[ℝ]} (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α)
    (hαv : ∀ y, imQ (v y) * α y = α y * imQ (direction he u y)) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i ∧ r i < (T i).radius)
    (hα0 : ∀ y, α y = 0 → ∃ i, y ∈ (T i).image (r i)) {m : ι → ℕ}
    {w : ι → ℝ → ℂ} (hw : ∀ i, SmoothEulerStructure.HasTurns (w i) (m i))
    (hαw : ∀ i, ∃ s, r i < s ∧ s < (T i).radius ∧
      ∀ t : ℝ, α (T i (0, s * exp (2 * Real.pi * t * I))) = orbitSpinor (w i t)) :
    ∃ σ, IsOrbitSection he u v T m σ ∧
      ∀ y, (∀ i, y ∉ (T i).image (T i).radius) → σ y = α y := by
  have hR (i : ι) := (T i).radius_pos
  have hαT (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      orbitSpinor (firstValue (α (T i p))) = α (T i p) :=
    orbitSpinor_firstValue (by rw [← hv i p hp, ← hu i p hp, hαv])
  -- the sections in the tubes
  choose s hs hs' hαs using hαw
  have key (i : ι) := exists_eq_pow (w := fun p => firstValue (α (T i p))) (T i).period_pos (hr i).1
    (r' := (T i).radius) (firstValue.contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 (hα.comp_contMDiffOn (T i).contMDiffOn)))
    (fun t z hz => by
      have h1 := (T i).apply_add_int_mul (p := (t, z)) 1 hz
      rw [Int.cast_one, one_mul] at h1
      rw [h1])
    (fun p hp hp' h1 => by
      have h2 := hαT i p hp'
      rw [h1] at h2
      obtain ⟨j, hj⟩ := hα0 _ (h2.symm.trans (norm_eq_zero.1 (by rw [norm_orbitSpinor, norm_zero])))
      exact notMem_image hd hp' (fun j => (hr j).2.le) hp j hj)
    ⟨hs i, hs' i⟩ ((hw i).congr fun t => by
      rw [hαs]
      exact Complex.ext rfl (neg_neg _).symm)
  choose k d f hrd hds hf hfl hfr hfd hf0 using key
  set F : ι → ℝ × ℂ → ℍ[ℝ] := fun i p =>
    if ‖p.2‖ < s i then orbitSpinor (f i p) - α (T i p) else 0
  have hF0 (i : ι) (p : ℝ × ℂ) (hp : d i ≤ ‖p.2‖) : F i p = 0 := by
    by_cases hp' : ‖p.2‖ < s i
    · simp only [F, if_pos hp', hfd i p hp hp', hαT i p (hp'.trans (hs' i)), sub_self]
    · exact if_neg hp'
  have hF (i : ι) : ContDiff ℝ ∞ (F i) := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    rcases lt_or_ge ‖p.2‖ (s i) with hp | hp
    · have h1 := (isOpen_lt (continuous_snd (X := ℝ) (Y := ℂ)).norm continuous_const).mem_nhds hp
      have h2 : ContDiffAt ℝ ∞ (fun p => α (T i p)) p := contMDiffAt_iff_contDiffAt.1
        (hα.contMDiffAt.comp p (LinearTube.contMDiffAt (hp.trans (hs' i))))
      refine ((contDiff_orbitSpinor.contDiffAt.comp p ((hf i).contDiffAt h1)).sub
        h2).congr_of_eventuallyEq ?_
      filter_upwards [h1] with q hq using if_pos hq
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        ((hds i).trans_le hp)] with q hq using hF0 i q (le_of_lt hq)
  have hFl (i : ι) (t : ℝ) (z : ℂ) : F i (t + (T i).period, z) = F i (t, z) := by
    by_cases hz : ‖z‖ < s i
    · have h1 := (T i).apply_add_int_mul (p := (t, z)) 1 (hz.trans (hs' i))
      rw [Int.cast_one, one_mul] at h1
      simp only [F, if_pos hz, hfl, h1]
    · simp only [F, if_neg hz]
  cases nonempty_fintype ι
  set σ : Y → ℍ[ℝ] := fun y => α y + ∑ i, (T i).extend (F i) y
  have hσ (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : σ (T i p) = α (T i p) + F i p := by
    simp only [σ]
    rw [Finset.sum_eq_single i (fun j _ hij => (T j).extend_eq_zero fun h =>
      disjoint_left.1 (hd hij) h ⟨p, hp, rfl⟩) (by simp), (T i).extend_apply (hFl i) hp]
  have hσ1 (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < s i) : σ (T i p) = orbitSpinor (f i p) := by
    rw [hσ i p (hp.trans (hs' i))]
    simp only [F, if_pos hp, add_sub_cancel]
  have hσ2 (y : Y) (hy : ∀ i, y ∉ (T i).image (s i)) : σ y = α y := by
    by_cases h : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hσ i p hp, hF0 i p ((hds i).le.trans (not_lt.1 fun h => hy i ⟨p, h, rfl⟩)), add_zero]
    · simp only [not_exists] at h
      simp only [σ, (T _).extend_eq_zero (h _), Finset.sum_const_zero, add_zero]
  refine ⟨σ, ⟨?_, fun y => ?_, fun y hy => ?_, fun i => ⟨r i, k i, (hr i).1, fun p hp => by
    rw [hσ1 i p (hp.trans (hs i)), hfr i p hp.le]⟩⟩, fun y hy => hσ2 y fun i ⟨p, hp, h⟩ =>
      hy i ⟨p, lt_trans hp (hs' i), h⟩⟩
  · exact hα.add (.sum fun i _ => (T i).contMDiff_extend he (hF i) (hFl i) ((hds i).trans (hs' i))
      (hF0 i))
  · by_cases h : ∃ i, y ∈ (T i).image (s i)
    · obtain ⟨i, p, hp, rfl⟩ := h
      have hp' := lt_trans hp (hs' i)
      rw [hσ1 i p hp, hv i p hp', hu i p hp', imQ_mul_orbitSpinor]
    · rw [hσ2 y (not_exists.1 h), hαv]
  · by_cases h : ∃ i, y ∈ (T i).image (s i)
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hσ1 i p hp, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at hy
      obtain ⟨h1, h2⟩ := hf0 i p hy
      exact ⟨i, p.1, h2, congrArg (T i) (Prod.ext rfl h1)⟩
    · rw [hσ2 y (not_exists.1 h)] at hy
      obtain ⟨i, p, hp, h1⟩ := hα0 y hy
      exact absurd ⟨i, p, lt_trans hp (hs i), h1⟩ h

end SeibergWitten.VortexSurface

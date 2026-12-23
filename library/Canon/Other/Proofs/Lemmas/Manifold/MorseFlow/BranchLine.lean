import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# The branches out of a saddle as one line, and their ends at a sink

The two branches out of a linear zero with one rate `1` and the zero itself are the image of one
smooth injective immersion of the line which turns dilations into the flow. An orbit tending to a
linear sink ends on a straight ray of the linear chart there.

## Main results

* `IsLinearChart.exists_branchLine`: the immersed line;
* `IsLinearChart.exists_sinkRay`: the ray.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n i : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {q : M}
  {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The time after which the point `s` of the line is read in the chart. -/
private def readTime (ε s : ℝ) : ℝ := log (1 + (s / ε) ^ 2)

private theorem readTime_nonneg (ε s : ℝ) : 0 ≤ readTime ε s :=
  log_nonneg (by linarith [sq_nonneg (s / ε)])

private theorem contDiff_readTime (ε : ℝ) : ContDiff ℝ ∞ (readTime ε) :=
  (contDiff_const.add ((contDiff_id.div_const ε).pow 2)).log
    fun s => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (s / ε))).ne'

private theorem abs_exp_readTime_mul_le {ε : ℝ} (hε : 0 < ε) {T s : ℝ} (hT : readTime ε s ≤ T) :
    |exp (-T) * s| ≤ ε := by
  have hpos : 0 < 1 + (|s| / ε) ^ 2 := by positivity
  have h1 : exp (-readTime ε s) * |s| ≤ ε := by
    rw [readTime, exp_neg, exp_log (by positivity),
      show (s / ε) ^ 2 = (|s| / ε) ^ 2 by rw [div_pow, div_pow, sq_abs], inv_mul_le_iff₀ hpos]
    have : |s| / ε ≤ 1 + (|s| / ε) ^ 2 := by nlinarith [sq_nonneg (|s| / ε - 1 / 2)]
    rw [div_le_iff₀ hε] at this
    linarith
  rw [abs_mul, abs_exp]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (abs_nonneg _)).trans h1

namespace IsLinearChart

/-- The branches out of a zero with one rate `1`, with the zero, are one immersed line on which
the flow is the dilation. -/
theorem exists_branchLine [T2Space M] (hc : IsLinearChart X q i χ) (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {l₀ : Fin n} (hl₀ : morseSign i l₀ = 1) (hl : ∀ l, l ≠ l₀ → morseSign i l = -1) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ c ∧ Injective c ∧
      (∀ s, differential 𝓘(ℝ) (𝓡 n) c s 1 ≠ 0) ∧ c 0 = q ∧
      (∀ t s, φ t (c s) = c (exp t * s)) ∧
      range c = {x | Tendsto (fun t => φ t x) atBot (𝓝 q)} := by
  obtain ⟨ε, hε, hbox⟩ := exists_coordBox_subset (χ.open_target.mem_nhds
    (hc.map_center ▸ χ.map_source hc.mem_source))
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single l₀ 1
  have hmem : ∀ {u : ℝ}, |u| ≤ ε → u • e ∈ coordBox ε := fun {u} hu l => by
    by_cases h : l = l₀ <;> simp [e, h, hu, hε.le]
  have hlin : ∀ t u : ℝ, linFlow i t (u • e) = (exp t * u) • e := fun t u => by
    ext l
    by_cases h : l = l₀
    · subst h; simp [e, hl₀]
    · simp [e, h]
  have hφd : ∀ t, ContMDiff (𝓡 n) (𝓡 n) ∞ (φ t) := fun t =>
    hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  set c : ℝ → M := fun s => φ (readTime ε s) (χ.symm ((exp (-readTime ε s) * s) • e))
  -- the reading time is immaterial once it is large enough
  have key : ∀ s T, |exp (-T) * s| ≤ ε → c s = φ T (χ.symm ((exp (-T) * s) • e)) := by
    intro s T hT
    have e1 : exp (T - readTime ε s) * (exp (-T) * s) = exp (-readTime ε s) * s := by
      rw [← mul_assoc, ← exp_add]; ring_nf
    have h := hc.flow_symm hF hX (t := T - readTime ε s) hbox (hmem hT)
      (by rw [hlin, e1]; exact hmem (abs_exp_readTime_mul_le hε le_rfl))
    rw [hlin, e1] at h
    show φ _ (χ.symm _) = _
    rw [← h, ← hF.map_add]
    ring_nf
  have hsmooth : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ c := fun s => by
    have h1 : ContDiff ℝ ∞ fun s => (exp (-readTime ε s) * s) • e :=
      (((contDiff_readTime ε).neg.exp).mul contDiff_id).smul contDiff_const
    have h2 := ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
      (χ.open_target.mem_nhds (hbox (hmem (abs_exp_readTime_mul_le hε (le_refl (readTime ε s)))))))
    exact hF.contMDiff.contMDiffAt.comp s
      ((contDiff_readTime ε).contMDiff.contMDiffAt.prodMk (h2.comp s h1.contMDiff.contMDiffAt))
  have hc0 : c 0 = q := by
    rw [key 0 0 (by simp [hε.le]), hF.map_zero, mul_zero, zero_smul, ← hc.map_center,
      χ.left_inv hc.mem_source]
  have hflow : ∀ t s, φ t (c s) = c (exp t * s) := fun t s => by
    have e1 : exp (-(t + readTime ε s)) * (exp t * s) = exp (-readTime ε s) * s := by
      rw [← mul_assoc, ← exp_add]; ring_nf
    rw [key (exp t * s) (t + readTime ε s) (by rw [e1]; exact abs_exp_readTime_mul_le hε le_rfl),
      e1, hF.map_add]
  have hinj : Injective c := fun s s' h => by
    set T := readTime ε s + readTime ε s'
    have hs := abs_exp_readTime_mul_le hε
      (show readTime ε s ≤ T from le_add_of_nonneg_right (readTime_nonneg ε s'))
    have hs' := abs_exp_readTime_mul_le hε
      (show readTime ε s' ≤ T from le_add_of_nonneg_left (readTime_nonneg ε s))
    rw [key s T hs, key s' T hs'] at h
    have h' := congrArg (φ (-T)) h
    rw [hF.neg_apply, hF.neg_apply] at h'
    have h'' := congrArg (fun y => y l₀) (χ.symm.injOn (hbox (hmem hs)) (hbox (hmem hs')) h')
    simpa [e] using h''
  refine ⟨c, hsmooth, hinj, fun s => ?_, hc0, hflow, Subset.antisymm ?_ fun x hx => ?_⟩
  · set T := readTime ε s + 1
    have hlt : |exp (-T) * s| < ε := by
      have h1 : exp (-T) = exp (-1) * exp (-readTime ε s) := by
        rw [← exp_add]; congr 1; simp only [T]; ring
      rw [h1, mul_assoc, abs_mul, abs_exp]
      exact (mul_le_mul_of_nonneg_left (abs_exp_readTime_mul_le hε le_rfl) (exp_pos _).le).trans_lt
        (mul_lt_of_lt_one_left hε (exp_lt_one_iff.2 (by norm_num)))
    have heq : c =ᶠ[𝓝 s] φ T ∘ χ.symm ∘ fun u => (exp (-T) * u) • e :=
      ((continuous_const.mul continuous_id).abs.continuousAt.eventually
        (eventually_lt_nhds hlt)).mono fun u hu => key u T hu.le
    have hy : (exp (-T) * s) • e ∈ χ.target := hbox (hmem hlt.le)
    have hline : HasMFDerivAt 𝓘(ℝ) (𝓡 n) (fun u : ℝ => (exp (-T) * u) • e) s
        (ContinuousLinearMap.toSpanSingleton ℝ (exp (-T) • e)) :=
      (((hasDerivAt_id s).const_mul (exp (-T))).smul_const e).congr_deriv (by simp)
        |>.hasFDerivAt.hasMFDerivAt
    have h := ((hφd T _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hc.mdifferentiable.mdifferentiableAt_symm hy).hasMFDerivAt.comp s hline)
    unfold differential
    rw [heq.mfderiv_eq, h.mfderiv]
    change differential (𝓡 n) (𝓡 n) (φ T) _ (differential (𝓡 n) (𝓡 n) χ.symm _
      (ContinuousLinearMap.toSpanSingleton ℝ (exp (-T) • e) (1 : ℝ))) ≠ 0
    have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
    refine (map_ne_zero_iff _ (bijective_differential_of_leftInverse
      ((hφd T _).mdifferentiableAt (by simp)) ((hφd (-T) _).mdifferentiableAt (by simp))
      (hF.neg_apply T)).1).2 ?_
    refine (map_ne_zero_iff _ (bijective_differential (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      hc.mem_atlas hy) (by simp)).1).2 ?_
    simp [e, exp_ne_zero]
  · rintro _ ⟨s, rfl⟩
    show Tendsto (fun t => φ t (c s)) atBot (𝓝 q)
    simp only [hflow, ← hc0]
    exact (hsmooth.continuous.tendsto 0).comp (by simpa using tendsto_exp_atBot.mul_const s)
  · obtain ⟨t, hs, hb, hz⟩ := (hc.tendsto_atBot_iff hF hX hε hbox).1 hx
    have hy : χ (φ t x) = (χ (φ t x) l₀) • e := by
      ext l
      by_cases h : l = l₀
      · subst h; simp [e]
      · simp [e, h, hz l (hl l h)]
    refine ⟨exp (-t) * χ (φ t x) l₀, ?_⟩
    rw [← hflow, key (χ (φ t x) l₀) 0 (by simpa using hb l₀), hF.map_zero, neg_zero, exp_zero,
      one_mul, ← hy, χ.left_inv hs, hF.neg_apply]

/-- An orbit tending to a linear sink is, from some time on, a straight ray of the chart there. -/
theorem exists_sinkRay [T2Space M] (hc : IsLinearChart X q n χ) (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {x : M} (hx : x ≠ q) (hlim : Tendsto (fun t => φ t x) atTop (𝓝 q)) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (a T : ℝ), ‖v‖ = 1 ∧ 0 < a ∧
      ∀ t, T ≤ t → φ t x = χ.symm ((a * exp (-t)) • v) := by
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (χ.open_target.mem_nhds
    (hc.map_center ▸ χ.map_source hc.mem_source))
  obtain ⟨T, hs, hb, -⟩ := (hc.tendsto_atTop_iff hF hX hr0 hr).1 hlim
  set w := χ (φ T x)
  have hw : w ≠ 0 := fun h => hx <| by
    have h1 := congrArg (φ (-T)) (χ.injOn hs hc.mem_source (h.trans hc.map_center.symm))
    rwa [hF.neg_apply, hc.flow_center hF hX] at h1
  refine ⟨‖w‖⁻¹ • w, exp T * ‖w‖, T, norm_smul_inv_norm hw,
    mul_pos (exp_pos T) (norm_pos_iff.2 hw), fun t ht => ?_⟩
  have hlin : linFlow n (t - T) w = exp (-(t - T)) • w := by
    ext l; simp [morseSign, l.isLt]
  have hmem : linFlow n (t - T) w ∈ coordBox r := fun l => by
    rw [hlin, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_exp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (by linarith))).trans (hb l)
  have h := hc.flow_eq hF hX hr hs hb hmem
  rw [← hF.map_add, sub_add_cancel, hlin] at h
  have e1 : (exp T * ‖w‖ * exp (-t)) • (‖w‖⁻¹ • w) = exp (-(t - T)) • w := by
    rw [smul_smul, neg_sub, exp_sub, exp_neg]
    congr 1
    field_simp [norm_ne_zero_iff.2 hw]
  rw [h, e1]

end IsLinearChart

end Canon

/-
Functions that cut off a zero of a field with flat coordinates along a ray.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleChart
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse

/-!
# Functions that cut off a zero

In flat coordinates along a ray that begins at a zero of a field there is a function that is one
near the zero and has compact support. Near the ray it falls slowly.

## Main result

* `SeibergWitten.HeegaardPlug.exists_rayCutoff`
-/

open Complex Filter Function Manifold Metric MonopoleFloer Set SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The box is bounded by its closed inequalities. -/
theorem closure_rayBox_subset {σ μ r r' δ : ℝ} : closure (rayBox σ μ r r' δ) ⊆
    {p : ℝ × ℂ | σ * p.1 ∈ Icc (μ * r) (μ * r') ∧ ‖p.2‖ ≤ μ * δ} :=
  closure_minimal (fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.le⟩)
    ((isClosed_Icc.preimage (f := fun p : ℝ × ℂ => σ * p.1) (by fun_prop)).inter
      (isClosed_le (f := fun p : ℝ × ℂ => ‖p.2‖) (by fun_prop) continuous_const))

/-- A function on the line that is one on an interval and falls slowly behind it. -/
theorem exists_slowFall {r l η : ℝ} (hη : 0 < η) (hl : r + 4 / η + 1 / 4 ≤ l) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc (-5 / 32) (r + 1 / 16), χ t = 1) ∧
      (∀ t ∉ Icc (-7 / 32) (l - 1 / 16), χ t = 0) ∧ ∀ t > 0, |deriv χ t| ≤ η / 2 := by
  have hη' : 0 < 4 / η := by positivity
  set L := l - 1 / 16 - (r + 1 / 16) with hL
  have hL0 : 4 / η ≤ L := by linarith
  have hLp : 0 < L := hη'.trans_le hL0
  set f : ℝ → ℝ := fun t => Real.smoothTransition ((l - 1 / 16 - t) / L)
  set g : ℝ → ℝ := fun t => Real.smoothTransition (16 * t + 7 / 2)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf0 (t : ℝ) (ht : l - 1 / 16 ≤ t) : f t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hLp.le)
  have hf1 (t : ℝ) (ht : t ≤ r + 1 / 16) : f t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hLp).2 (by linarith))
  have hg0 (t : ℝ) (ht : t ≤ -7 / 32) : g t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hg1 (t : ℝ) (ht : -5 / 32 ≤ t) : g t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun t => f t * g t, hf.mul hg, fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩,
    fun t ht => by simp only [hf1 t ht.2, hg1 t ht.1, one_mul], fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t (-7 / 32) with h | h
    · simp only [hg0 t h.le, mul_zero]
    · simp only [hf0 t (not_le.1 fun h' => ht ⟨h, h'⟩).le, zero_mul]
  · have h1 : (fun t => f t * g t) =ᶠ[𝓝 t] f := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hg1 s (by linarith [mem_Ioi.1 hs]), mul_one]
    set x := (l - 1 / 16 - t) / L
    have h2 : HasDerivAt (fun s => (l - 1 / 16 - s) / L) (-1 / L) t :=
      ((hasDerivAt_id t).const_sub (l - 1 / 16)).div_const L
    have h3 : HasDerivAt f (deriv Real.smoothTransition x * (-1 / L)) t :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) t
        (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) x).hasDerivAt h2
    rw [h1.deriv_eq, h3.deriv, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hLp,
      abs_of_nonneg (Real.deriv_smoothTransition_nonneg x), mul_one_div]
    refine (div_le_div_of_nonneg_right (Real.deriv_smoothTransition_le_two x) hLp.le).trans ?_
    rw [div_le_iff₀ hLp]
    rw [div_le_iff₀ hη] at hL0
    linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Functions that cut off a zero** and fall slowly along the ray. -/
theorem exists_rayCutoff {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F) {σ μ r l η : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hZ : Z.region = rayBox σ μ (-1 / 4) l (1 / 8))
    (hη : 0 < η) (hl : r + 4 / η + 1 / 4 ≤ l) :
    ∃ b : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b ∧ (∀ y, b y ∈ Icc 0 1) ∧
      tsupport b ⊆ Z.toFun '' Z.region ∧
      (∀ p ∈ closure (rayBox σ μ (-1 / 8) r (1 / 10)), ∀ᶠ y in 𝓝 (Z.toFun p), b y = 1) ∧
      ∀ p ∈ Z.region, ‖p.2‖ < μ / 10 → 0 < σ * p.1 →
        ∀ i, |frameDeriv e i b (Z.toFun p)| ≤ η / (2 * μ) := by
  classical
  have hη4 : 0 < 4 / η := by positivity
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨χ, hχ, hχI, hχ1, hχ0, hχd⟩ := exists_slowFall hη hl
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition ((1 / 70 - t) * 315)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ1 (t : ℝ) (ht : t ≤ 1 / 90) : ψ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hψ0 (t : ℝ) (ht : 1 / 70 ≤ t) : ψ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  -- the function of the coordinates
  set β : ℝ × ℂ → ℝ := fun p => χ (σ * p.1 / μ) * ψ (‖p.2‖ ^ 2 / μ ^ 2)
  have hβ : ContDiff ℝ ∞ β := (hχ.comp (by fun_prop)).mul
    (hψ.comp ((contDiff_snd.norm_sq ℝ).div_const _))
  set K : Set (ℝ × ℂ) :=
    {p | σ * p.1 / μ ∈ Icc (-7 / 32) (l - 1 / 16) ∧ ‖p.2‖ ^ 2 / μ ^ 2 ≤ 1 / 70} with hK
  have hf := Z.isFlatLine.isFlatRegion
  have hrs : Z.region ⊆ Z.source := subset_closure.trans Z.closure_subset
  have hlt {a c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) : a ^ 2 / μ ^ 2 < c ^ 2 ↔ a < μ * c := by
    rw [← div_pow, pow_lt_pow_iff_left₀ (by positivity) hc.le two_ne_zero, div_lt_iff₀' hμ]
  have hKr : K ⊆ Z.region := fun p hp => by
    rw [hZ]
    refine ⟨⟨?_, ?_⟩, (hlt (by norm_num) (norm_nonneg _)).1 (hp.2.trans_lt (by norm_num))⟩
    · exact (lt_div_iff₀' hμ).1 (lt_of_lt_of_le (by norm_num) hp.1.1)
    · exact (div_lt_iff₀' hμ).1 (hp.1.2.trans_lt (by linarith))
  have hKc : IsCompact K := by
    refine Z.isCompact_closure.of_isClosed_subset ?_ (hKr.trans subset_closure)
    exact (isClosed_Icc.preimage (f := fun p : ℝ × ℂ => σ * p.1 / μ) (by fun_prop)).inter
      (isClosed_le (f := fun p : ℝ × ℂ => ‖p.2‖ ^ 2 / μ ^ 2) (by fun_prop) continuous_const)
  have hβK (p : ℝ × ℂ) (hp : p ∉ K) : β p = 0 := by
    by_cases h : σ * p.1 / μ ∈ Icc (-7 / 32) (l - 1 / 16)
    · exact mul_eq_zero_of_right _ (hψ0 _ (not_le.1 fun h' => hp ⟨h, h'⟩).le)
    · exact mul_eq_zero_of_left (hχ0 _ h) _
  set b : Y → ℝ := fun y =>
    if y ∈ Z.toFun '' Z.source then β (invFunOn Z.toFun Z.source y) else 0 with hb
  have hbZ (p : ℝ × ℂ) (hp : p ∈ Z.source) : b (Z.toFun p) = β p := by
    rw [hb]
    simp only [if_pos (mem_image_of_mem _ hp), Z.isFlatLine.injOn.leftInvOn_invFunOn hp]
  have hbK (y : Y) (hy : y ∉ Z.toFun '' K) : b y = 0 := by
    by_cases h : y ∈ Z.toFun '' Z.source
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hbZ p hp, hβK p fun h => hy ⟨p, h, rfl⟩]
    · exact if_neg h
  have hcl : IsClosed (Z.toFun '' K) :=
    (hKc.image_of_continuousOn (hf.contMDiffOn.continuousOn.mono (hKr.trans hrs))).isClosed
  have hsupp : tsupport b ⊆ Z.toFun '' K :=
    closure_minimal (fun y hy => by_contra fun h => hy (hbK y h)) hcl
  have hopen {A : Set (ℝ × ℂ)} (hA : IsOpen A) (hAZ : A ⊆ Z.source) : IsOpen (Z.toFun '' A) :=
    hf.isOpen_image he hA hAZ
  have hbs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b := contMDiff_of_tsupport fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hsupp hy
    have hps := hrs (hKr hp)
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => β (invFunOn Z.toFun Z.source y))
      (hβ.contMDiff.contMDiffAt.comp _ (hf.contMDiffAt_invFunOn he Z.isFlatLine.injOn hps)) ?_
    filter_upwards [(hopen hf.isOpen subset_rfl).mem_nhds ⟨p, hps, rfl⟩] with y hy using if_pos hy
  refine ⟨b, hbs, fun y => ?_, hsupp.trans (image_mono hKr),
    fun p hp => ?_, fun p hp hp2 hp1 i => ?_⟩
  · by_cases h : y ∈ Z.toFun '' Z.source
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hbZ p hp]
      exact ⟨mul_nonneg (hχI _).1 (Real.smoothTransition.nonneg _), mul_le_one₀ (hχI _).2
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
    · rw [hb]
      simp only [if_neg h]
      exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨h1, h2⟩ := closure_rayBox_subset hp
    have h3 : σ * p.1 / μ ∈ Icc (-1 / 8) r := ⟨(le_div_iff₀' hμ).2 h1.1, (div_le_iff₀' hμ).2 h1.2⟩
    have h4 : ‖p.2‖ ^ 2 / μ ^ 2 < 1 / 90 := by
      have h5 := (hlt (c := 1 / 9.6) (by norm_num) (norm_nonneg p.2)).2
        (h2.trans_lt (by gcongr; norm_num))
      exact h5.trans_le (by norm_num)
    have h5 : IsOpen {q : ℝ × ℂ | σ * q.1 / μ ∈ Ioo (-5 / 32) (r + 1 / 16) ∧
        ‖q.2‖ ^ 2 / μ ^ 2 < 1 / 90} :=
      (isOpen_Ioo.preimage (f := fun q : ℝ × ℂ => σ * q.1 / μ) (by fun_prop)).inter
        (isOpen_lt (f := fun q : ℝ × ℂ => ‖q.2‖ ^ 2 / μ ^ 2) (by fun_prop) continuous_const)
    have hpK : p ∈ K := ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by linarith⟩
    filter_upwards [(hopen (h5.inter hf.isOpen) inter_subset_right).mem_nhds
      ⟨p, ⟨⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, h4⟩, hrs (hKr hpK)⟩, rfl⟩] with y hy
    obtain ⟨q, ⟨hq, hqs⟩, rfl⟩ := hy
    rw [hbZ q hqs]
    change χ _ * ψ _ = 1
    rw [hχ1 _ (Ioo_subset_Icc_self hq.1), hψ1 _ hq.2.le, one_mul]
  · have h1 : (fun q => b (Z.toFun q)) =ᶠ[𝓝 p] fun q => χ (σ * q.1 / μ) := by
      filter_upwards [hf.isOpen.mem_nhds (hrs hp), (isOpen_lt (f := fun q : ℝ × ℂ => ‖q.2‖)
        (by fun_prop) continuous_const).mem_nhds hp2] with q hq hq2
      have h2 := (hlt (c := 1 / 10) (by norm_num) (norm_nonneg q.2)).2
        (by rw [mul_one_div]; exact hq2)
      rw [hbZ q hq]
      change χ _ * ψ _ = _
      rw [hψ1 _ (h2.le.trans (by norm_num)), mul_one]
    have h2 : HasFDerivAt (fun q : ℝ × ℂ => χ (σ * q.1 / μ))
        (deriv χ (σ * p.1 / μ) • (σ / μ) • ContinuousLinearMap.fst ℝ ℝ ℂ) p := by
      have h3 : HasFDerivAt (fun q : ℝ × ℂ => σ * q.1 / μ)
          ((σ / μ) • ContinuousLinearMap.fst ℝ ℝ ℂ) p := by
        have := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt (x := p)).const_mul (σ / μ)
        refine this.congr_of_eventuallyEq (.of_forall fun q => ?_)
        simp only [ContinuousLinearMap.coe_fst']
        ring
      exact ((hχ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p h3)
    rw [hf.frameDeriv_apply (hrs hp) (hbs.mdifferentiableAt (by simp)), h1.fderiv_eq, h2.fderiv]
    have h3 : |Z.line i| ≤ 1 := by
      have h4 := hf.dotProduct_line
      rw [← sq_le_one_iff_abs_le_one, ← h4, dotProduct, sq]
      exact Finset.single_le_sum (f := fun i => Z.line i * Z.line i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h4 := hχd (σ * p.1 / μ) (div_pos hp1 hμ)
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    rw [abs_mul, abs_mul, abs_div, hσ1, abs_of_pos hμ]
    calc |deriv χ (σ * p.1 / μ)| * (1 / μ * |Z.line i|) ≤ η / 2 * (1 / μ * 1) := by gcongr
      _ = η / (2 * μ) := by field_simp

end SeibergWitten.HeegaardPlug

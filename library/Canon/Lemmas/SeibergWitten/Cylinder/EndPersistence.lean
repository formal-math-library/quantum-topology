/-
The monopole equations on a manifold with a cylindrical end depend continuously on the data.
-/
import Canon.Lemmas.Analysis.LongNeck.PersistentWindows
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.Cylinder.EndFredholm
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Finite

/-!
# Persistence of non-degenerate zeros on a manifold with an end

On a manifold with a cylindrical end, not compact, operators with uniformly converging
coefficients converge in norm from `L²_1` to `L²`, and the quadratic part of a bounded field is
bounded by the field when `L²_1` embeds in `L⁴`.  So at a zero with invertible derivative every
nearby equation has exactly one small zero, with invertible derivative, and the windows along a
path of operators to it are windows along the nearby paths, so the sign does not change.

## Main results

* `SeibergWitten.Cylinder.tendsto_boundedLinearization`: the operators converge in norm.
* `SeibergWitten.Cylinder.tendsto_eLpNorm_sub_of_uniform`: the right-hand sides converge.
* `SeibergWitten.Cylinder.norm_endBilin_le`: the bound of the quadratic part.
* `SeibergWitten.Cylinder.exists_forall_norm_le_boundedLinearization`: one bound along a path.
* `SeibergWitten.Cylinder.exists_endZero_persists`: the zero persists and stays non-degenerate.
* `SeibergWitten.Cylinder.eventually_forall_hasWindow_boundedLinearization`: the windows persist.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Fields

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The operators of two fields differ at most as much as the fields. -/
theorem norm_fieldMulL_sub_le {A A' : X → V →L[ℝ] W} (hA : MemLp A ∞ μ) (hA' : MemLp A' ∞ μ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ᵐ x ∂μ, ‖A x - A' x‖ ≤ ε) :
    ‖fieldMulL μ A hA - fieldMulL μ A' hA'‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun v => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (fieldMulL μ A hA v) (fieldMulL μ A' hA' v), coeFn_fieldMulL hA v,
    coeFn_fieldMulL hA' v, h] with x h1 h2 h3 h4
  rw [sub_apply, h1, Pi.sub_apply, h2, h3, ← sub_apply]
  exact (A x - A' x).le_of_opNorm_le h4 _

/-- **Uniformly converging fields give converging operators.** -/
theorem tendsto_fieldMulL {α : Type*} {l : Filter α} {A : α → X → V →L[ℝ] W} {A₀ : X → V →L[ℝ] W}
    (hA : ∀ n, MemLp (A n) ∞ μ) (hA₀ : MemLp A₀ ∞ μ)
    (h : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖A n x - A₀ x‖ ≤ ε) :
    Tendsto (fun n => fieldMulL μ (A n) (hA n)) l (𝓝 (fieldMulL μ A₀ hA₀)) :=
  Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun n hn => by
    rw [dist_eq_norm]
    exact (norm_fieldMulL_sub_le (hA n) hA₀ (half_pos hε).le hn).trans_lt (half_lt_self hε)

omit [NormedSpace ℝ W] in
/-- Right-hand sides which converge uniformly and live in one set of finite measure converge in
square mean. -/
theorem tendsto_eLpNorm_sub_of_uniform {α : Type*} {l : Filter α} {f : α → X → W} {f₀ : X → W}
    {K : Set X} (hμ : μ K ≠ ⊤)
    (hsupp : ∀ᶠ n in l, ∀ x ∉ K, f n x = f₀ x)
    (h : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ‖f n x - f₀ x‖ ≤ ε) :
    Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) l (𝓝 0) := by
  set b : ℝ≥0∞ := μ K ^ (1 / (2 : ℝ≥0∞).toReal)
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε * b ≤ δ := by
    have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * b) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
        (Or.inr hb)
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((h0.eventually (ge_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  filter_upwards [hsupp, h ε hε] with n hn hle
  refine le_trans ?_ hεδ
  calc eLpNorm (f n - f₀) 2 μ ≤ eLpNorm (K.indicator fun _ => ε) 2 μ :=
        eLpNorm_mono fun x => by
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hε.le]
            exact hle x
          · simp [indicator_of_notMem hx, hn x hx]
    _ ≤ ‖ε‖ₑ * μ K ^ (1 / (2 : ℝ≥0∞).toReal) := eLpNorm_indicator_const_le ε 2
    _ = ENNReal.ofReal ε * b := by rw [Real.enorm_eq_ofReal hε.le]

end Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The parts of order zero of two configurations differ at most by a constant times their
difference. -/
theorem exists_norm_linearizationField_sub (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (c c' : M → C₇) (x : M),
      ‖linearizationField he u c x - linearizationField he u c' x‖ ≤ P * ‖c x - c' x‖ := by
  obtain ⟨P, hP0, hP⟩ := exists_norm_potentialAt_le
  refine ⟨P, hP0, fun c c' x => ?_⟩
  have h0 : linearizationField he u c x - linearizationField he u c' x =
      potentialAt (direction he u x) (c x - c' x) := by
    simp only [linearizationField, map_sub, add_sub_add_left_eq_sub]
  rw [h0]
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hP0 (norm_nonneg _)) fun v =>
    hP _ (norm_direction_le_one he u x) _ v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- The operators of two configurations differ at most as much as the configurations. -/
theorem exists_norm_boundedLinearization_sub_le (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (c c' : M → C₇) (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
      (hc' : MemLp (linearizationField he u c') ∞ (frameVolume e)) (ε : ℝ), 0 ≤ ε →
        (∀ᵐ x ∂frameVolume e, ‖c x - c' x‖ ≤ ε) →
          ‖boundedLinearization he u c hc - boundedLinearization he u c' hc'‖ ≤ P * ε := by
  obtain ⟨P, hP0, hP⟩ := exists_norm_linearizationField_sub he u
  refine ⟨P * ‖jetValue he V₈‖, by positivity, fun c c' hc hc' ε hε h => ?_⟩
  have hsub : boundedLinearization he u c hc - boundedLinearization he u c' hc' =
      (fieldMulL (frameVolume e) (linearizationField he u c) hc -
        fieldMulL (frameVolume e) (linearizationField he u c') hc') ∘L jetValue he V₈ := by
    rw [ContinuousLinearMap.sub_comp]
    exact add_sub_add_left_eq_sub _ _ _
  rw [hsub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ P * ε * ‖jetValue he V₈‖ := mul_le_mul_of_nonneg_right
        (norm_fieldMulL_sub_le hc hc' (mul_nonneg hP0 hε) (by
          filter_upwards [h] with x hx
          exact (hP c c' x).trans (mul_le_mul_of_nonneg_left hx hP0)))
        (ContinuousLinearMap.opNorm_nonneg _)
    _ = P * ‖jetValue he V₈‖ * ε := by ring

variable {α : Type*} {l : Filter α}

/-- **The operators converge in norm** when the configurations converge uniformly. -/
theorem tendsto_boundedLinearization {c : α → M → C₇} {c₀ : M → C₇}
    (hc : ∀ n, MemLp (linearizationField he u (c n)) ∞ (frameVolume e))
    (hc₀ : MemLp (linearizationField he u c₀) ∞ (frameVolume e))
    (h : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e, ‖c n x - c₀ x‖ ≤ ε) :
    Tendsto (fun n => boundedLinearization he u (c n) (hc n)) l
      (𝓝 (boundedLinearization he u c₀ hc₀)) := by
  obtain ⟨P, hP0, hP⟩ := exists_norm_boundedLinearization_sub_le he u
  refine Metric.tendsto_nhds.2 fun ε hε => (h (ε / (P + 1)) (by positivity)).mono fun n hn => ?_
  rw [dist_eq_norm]
  refine (hP _ _ _ _ _ (by positivity) hn).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **The bound of the quadratic part**, one for all fields with the same bound. -/
theorem norm_endBilin_le {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {q : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace} {b : ℝ≥0} (hb : ∀ x v w, ‖q x v w‖ ≤ b * ‖v‖ * ‖w‖)
    {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => q x (J.1 x).1 (K.1 x).1) :
    ‖Q‖ ≤ b * S * S := by
  refine Q.opNorm_le_bound₂ (by positivity) fun J K => ?_
  have hval : ∀ J : ↥(frameSobolevJets V₈ he),
      AEStronglyMeasurable (fun x => (J.1 x).1) (frameVolume e) := fun J =>
    continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J.1)
  have hle := (eLpNorm_bilin_coeff_le (C := (b : ℝ)) (fun x => (q x).opNorm_le_bound₂ b.coe_nonneg
    (hb x)) (hval J) (hval K)).trans (mul_le_mul' (mul_le_mul' le_rfl (hsob J)) (hsob K))
  rw [Lp.norm_def, eLpNorm_congr_ae (hQ J K)]
  refine (ENNReal.toReal_mono ?_ hle).trans (le_of_eq ?_)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  · simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.toNNReal_coe]
    ring

variable [T2Space M] [SigmaCompactSpace M] {τ : M → ℝ} {s : ℝ}

/-- **One bound along a path**: configurations which depend continuously, in the uniform norm, on
a parameter in a compact set and tend along the end to a constant spinor `s ≠ 0` have operators
which, with the inclusion, bound the norm of `L²_1` by one constant. -/
theorem exists_forall_norm_le_boundedLinearization (h : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    {σ : Type*} [TopologicalSpace σ] {p : Set σ} (hp : IsCompact p) {c : σ → M → C₇}
    (hc : ∀ t, MemLp (linearizationField he u (c t)) ∞ (frameVolume e))
    (hlim : ∀ t ∈ p, Tendsto (c t) (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcont : ∀ t ∈ p, ∀ ε > 0, ∀ᶠ t' in 𝓝[p] t, ∀ᵐ x ∂frameVolume e, ‖c t' x - c t x‖ ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ p, ∀ J : ↥(frameSobolevJets V₈ he),
      ‖J‖ ≤ C * (‖boundedLinearization he u (c t) (hc t) J‖ + ‖tripleIncl he J‖) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  refine LongNeck.exists_forall_norm_le hp (T := fun t => boundedLinearization he u (c t) (hc t))
    (fun t ht => tendsto_boundedLinearization (c := c) hc (hc t) (hcont t ht)) fun t ht => ?_
  obtain ⟨hk, hr⟩ := semiFredholm_boundedLinearization h hs (hc t) (hlim t ht)
  refine LongNeck.exists_norm_le_of_closed_range hk hr fun J _ hJ => ?_
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  have h0 := coeFn_tripleIncl he J
  rw [hJ] at h0
  filter_upwards [h0, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
  rw [h2] at h1
  exact tripleEquiv.map_eq_zero_iff.1 h1.symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- **A non-degenerate zero persists and stays non-degenerate**: if the residuals tend to zero,
the configurations converge uniformly, the fields of bilinear maps are bounded and the operator
of the limit is invertible, then there is eventually exactly one small zero, it tends to zero,
and the derivative at it is bijective. -/
theorem exists_endZero_persists {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {a : α → Lp TripleSpace 2 (frameVolume e)} (ha : Tendsto a l (𝓝 0))
    {c : α → M → C₇} {c₀ : M → C₇}
    (hc : ∀ n, MemLp (linearizationField he u (c n)) ∞ (frameVolume e))
    (hc₀ : MemLp (linearizationField he u c₀) ∞ (frameVolume e))
    (hclose : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂frameVolume e, ‖c n x - c₀ x‖ ≤ ε)
    (hbij : Function.Bijective (boundedLinearization he u c₀ hc₀))
    {q : α → M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hq : ∀ n, AEStronglyMeasurable (q n) (frameVolume e)) {b : ℝ≥0}
    (hb : ∀ n x v w, ‖q n x v w‖ ≤ b * ‖v‖ * ‖w‖) :
    ∃ (B : α → ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e)) (r : ℝ),
      (∀ n J K, B n J K =ᵐ[frameVolume e] fun x => q n x (J.1 x).1 (K.1 x).1) ∧ 0 < r ∧
      ∀ r' > 0, r' ≤ r → ∀ᶠ n in l, ∃ y, ‖y‖ ≤ r' ∧
        a n + boundedLinearization he u (c n) (hc n) y + B n y y = 0 ∧
        Function.Bijective
          (boundedLinearization he u (c n) (hc n) + B n y + (B n).flip y :
            ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)) ∧
        ∀ z, ‖z‖ ≤ r → a n + boundedLinearization he u (c n) (hc n) z + B n z z = 0 → z = y := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  choose B hB using fun n => exists_endBilin (hq n) (hb n) hsob
  obtain ⟨r, hr, hzero⟩ := LongNeck.eventually_exists_unique_nondegenerate_zero ha
    (tendsto_boundedLinearization hc hc₀ hclose) hbij
    (Eventually.of_forall fun n => norm_endBilin_le hsob (hb n) (hB n))
  exact ⟨B, r, hB, hr, hzero⟩

/-- **The windows persist along nearby paths**, with the same spaces, so the changes of their
dimensions, the sign of the piece, are the same. -/
theorem eventually_forall_hasWindow_boundedLinearization (h : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    {σ : Type*} [TopologicalSpace σ] {p : Set σ} (hp : IsCompact p) {c : σ → M → C₇}
    (hc : ∀ t, MemLp (linearizationField he u (c t)) ∞ (frameVolume e))
    (hlim : ∀ t ∈ p, Tendsto (c t) (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcont : ∀ t ∈ p, ∀ ε > 0, ∀ᶠ t' in 𝓝[p] t, ∀ᵐ x ∂frameVolume e, ‖c t' x - c t x‖ ≤ ε)
    {T : α → σ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ ε > 0, ∀ᶠ n in l, ∀ t ∈ p, ‖T n t - boundedLinearization he u (c t) (hc t)‖ ≤ ε)
    {m r : σ → ℝ} {η η' D : ℝ} (hD : ∀ t ∈ p, |r t| + |m t| ≤ D) (hη : η' < η)
    {W : σ → Submodule ℝ ↥(frameSobolevJets V₈ he)}
    (hW : ∀ t ∈ p, SpectralFlow.HasWindow
      (tripleIncl he : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (boundedLinearization he u (c t) (hc t) : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (m t) (r t) η (W t)) :
    ∀ᶠ n in l, ∀ t ∈ p, SpectralFlow.HasWindow
      (tripleIncl he : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (T n t : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)) (m t) (r t) η' (W t) := by
  obtain ⟨C, -, hC⟩ := exists_forall_norm_le_boundedLinearization h hs hp hc hlim hcont
  exact LongNeck.eventually_forall_hasWindow hW hD hη hT hC

end SeibergWitten.Cylinder

end

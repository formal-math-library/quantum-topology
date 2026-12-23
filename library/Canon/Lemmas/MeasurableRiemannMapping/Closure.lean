/-
Composition, inverses and limits of normalised quasiconformal homeomorphisms of the plane.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Jacobian
import Canon.Lemmas.MeasurableRiemannMapping.ParameterSolution
import Canon.Lemmas.MeasurableRiemannMapping.Uniqueness

/-!
# Closure properties of normalised quasiconformal homeomorphisms

A homeomorphism fixing `0` and `1` is `k`-quasiconformal if it is a weak solution of a Beltrami
equation with coefficient of length at most `k`.  Such a map is, uniformly on discs together with
its inverse, a limit of smooth normalised maps with smoothed coefficients.  So composition,
inverse and limits are read off from the smooth maps and the closure of normalised maps under
limits: no chain rule for weak derivatives is needed.

## Main definitions

* `MeasurableRiemann.IsNormalisedQC k F`: `F` is normalised and `k`-quasiconformal.

## Main results

* `MeasurableRiemann.tendsto_of_coefficients`: solutions converge with their coefficients.
* `MeasurableRiemann.IsNormalisedQC.exists_isNormalised_near`: the approximation.
* `MeasurableRiemann.IsNormalisedQC.trans`, `IsNormalisedQC.symm`: composition and inverse.
* `MeasurableRiemann.IsNormalisedQC.of_tendsto`: closure under limits.
* `MeasurableRiemann.IsNormalisedQC.exists_subseq`: compactness.
* `MeasurableRiemann.isNormalisedQC_symm_trans`: `G ∘ F⁻¹` from the two coefficients.
* `MeasurableRiemann.eq_of_coefficient`: a coefficient has at most one normalised solution.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k k₁ k₂ : ℝ} {F G : ℂ ≃ₜ ℂ} {μ ν : ℂ → ℂ}

/-- A homeomorphism of the plane fixing `0` and `1` is normalised `k`-quasiconformal if it is a
weak solution of a Beltrami equation with coefficient of length at most `k`. -/
structure IsNormalisedQC (k : ℝ) (F : ℂ ≃ₜ ℂ) : Prop where
  map_zero : F 0 = 0
  map_one : F 1 = 1
  exists_coefficient : ∃ μ p : ℂ → ℂ, AEStronglyMeasurable μ volume ∧ (∀ᵐ z, ‖μ z‖ ≤ k) ∧
    HasWeakWirtinger F p fun z => μ z * p z

/-- A larger bound holds too. -/
theorem IsNormalisedQC.mono (h : IsNormalisedQC k₁ F) (hk : k₁ ≤ k₂) : IsNormalisedQC k₂ F := by
  obtain ⟨μ, p, hμ, hb, hp⟩ := h.exists_coefficient
  exact ⟨h.map_zero, h.map_one, μ, p, hμ, hb.mono fun z hz => hz.trans hk, hp⟩

/-- A smooth coefficient of compact support has a smooth normalised solution. -/
theorem exists_smooth_normalised (h₁ : k < 1) (hμ : ContDiff ℝ ∞ μ) (hc : HasCompactSupport μ)
    (hb : ∀ z, ‖μ z‖ ≤ k) :
    ∃ e : ℂ ≃ₜ ℂ, IsNormalised k e ∧ ContDiff ℝ ∞ e ∧
      ∀ z, wirtingerBar e z = μ z * wirtinger e z := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨F, hF, hbij, hbel, -⟩ := exists_smooth_principal_solution hμ hb h₁ (R := R)
    fun z hz => image_eq_zero_of_notMem_tsupport fun h => (hR z h).not_gt hz
  obtain ⟨e, he, heN, heB⟩ := exists_isNormalised (hF.of_le (by simp)) hbij (fun z => (hbel z).2)
    (fun z => (hbel z).1) hb
  exact ⟨e, heN, by rw [show ⇑e = _ from funext he]; exact (hF.sub contDiff_const).div_const _, heB⟩

/-- A subsequence of normalised solutions for coefficients converging almost everywhere converges
with the inverses, uniformly on discs, to any normalised solution of the limit coefficient. -/
theorem exists_subseq_tendsto_of_coefficients (h₀ : 0 ≤ k) (h₁ : k < 1)
    {νn : ℕ → ℂ → ℂ} (hν : ∀ n, Continuous (νn n)) (hνk : ∀ n z, ‖νn n z‖ ≤ k)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hlim : ∀ᵐ z, Tendsto (fun n => νn n z) atTop (𝓝 (μ z))) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) (hs : ∀ n, ContDiff ℝ ∞ (e n))
    (hbel : ∀ n z, wirtingerBar (e n) z = νn n z * wirtinger (e n) z)
    (h0 : F 0 = 0) (h1 : F 1 = 1) {p q : ℂ → ℂ} (hF : HasWeakWirtinger F p q)
    (hq : ∀ᵐ z, q z = μ z * p z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ R,
      TendstoUniformlyOn (fun n => ⇑(e (σ n))) F atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n => ⇑(e (σ n)).symm) F.symm atTop (closedBall 0 R) := by
  obtain ⟨H, -, σ, hσ, -, -, hu, -⟩ := exists_hasWeakWirtinger_limit h₀ h₁ he
    (fun n => (hν n).aestronglyMeasurable) (fun n => ae_of_all _ (hνk n))
    (fun n => ae_of_all _ (hbel n)) hlim
  have hFH : F = H := eq_of_tendsto_symm h₀ h₁ hμm (fun n => hν (σ n)) (fun n => hνk (σ n)) hμb
    (hlim.mono fun z hz => hz.comp hσ.tendsto_atTop) (e := fun n => e (σ n)) (fun n => he _)
    (fun n => hs _) (fun n => hbel _)
    (fun w => (hu ‖w‖).2.tendsto_at (mem_closedBall_zero_iff.2 le_rfl)) h0 h1 hF hq
  subst hFH
  exact ⟨σ, hσ, hu⟩

/-- **Solutions converge with their coefficients.** -/
theorem tendsto_of_coefficients (h₀ : 0 ≤ k) (h₁ : k < 1)
    {νn : ℕ → ℂ → ℂ} (hν : ∀ n, Continuous (νn n)) (hνk : ∀ n z, ‖νn n z‖ ≤ k)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hlim : ∀ᵐ z, Tendsto (fun n => νn n z) atTop (𝓝 (μ z))) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) (hs : ∀ n, ContDiff ℝ ∞ (e n))
    (hbel : ∀ n z, wirtingerBar (e n) z = νn n z * wirtinger (e n) z)
    (h0 : F 0 = 0) (h1 : F 1 = 1) {p q : ℂ → ℂ} (hF : HasWeakWirtinger F p q)
    (hq : ∀ᵐ z, q z = μ z * p z) (z : ℂ) :
    Tendsto (fun n => e n z) atTop (𝓝 (F z)) ∧
      Tendsto (fun n => (e n).symm z) atTop (𝓝 (F.symm z)) := by
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ φ : ℕ → ℕ,
      Tendsto (fun n => e (ns (φ n)) z) atTop (𝓝 (F z)) ∧
        Tendsto (fun n => (e (ns (φ n))).symm z) atTop (𝓝 (F.symm z)) := fun ns hns => by
    obtain ⟨σ, -, hu⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁ (fun n => hν (ns n))
      (fun n => hνk (ns n)) hμm hμb (hlim.mono fun z hz => hz.comp hns) (e := fun n => e (ns n))
      (fun n => he _) (fun n => hs _) (fun n => hbel _) h0 h1 hF hq
    exact ⟨σ, (hu ‖z‖).1.tendsto_at (mem_closedBall_zero_iff.2 le_rfl),
      (hu ‖z‖).2.tendsto_at (mem_closedBall_zero_iff.2 le_rfl)⟩
  exact ⟨tendsto_of_subseq_tendsto fun ns hns => (key ns hns).imp fun φ h => h.1,
    tendsto_of_subseq_tendsto fun ns hns => (key ns hns).imp fun φ h => h.2⟩

namespace IsNormalisedQC

/-- **Approximation** by smooth normalised maps, with the inverses, on a disc. -/
theorem exists_isNormalised_near (h : IsNormalisedQC k F) (h₀ : 0 ≤ k) (h₁ : k < 1) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℂ ≃ₜ ℂ, IsNormalised k e ∧ ∀ z, ‖z‖ ≤ R →
      ‖e z - F z‖ ≤ ε ∧ ‖e.symm z - F.symm z‖ ≤ ε := by
  obtain ⟨μ, p, hμm, hμb, hp⟩ := h.exists_coefficient
  have hloc := locallyIntegrable_of_ae_bound hμm hμb
  choose e he hs hbel using fun n => exists_smooth_normalised h₁ (contDiff_mollifyCutoff hloc n)
    (hasCompactSupport_mollifyCutoff (g := μ) n) (norm_mollifyCutoff_le hμb n)
  obtain ⟨σ, -, hu⟩ := exists_subseq_tendsto_of_coefficients h₀ h₁
    (fun n => (contDiff_mollifyCutoff hloc n).continuous) (norm_mollifyCutoff_le hμb) hμm hμb
    (ae_tendsto_mollifyCutoff hloc) he hs hbel h.map_zero h.map_one hp (ae_of_all _ fun z => rfl)
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hu R).1 ε hε).and
    (Metric.tendstoUniformlyOn_iff.1 (hu R).2 ε hε)).exists
  refine ⟨e (σ n), he _, fun z hz => ⟨?_, ?_⟩⟩
  · simpa [dist_eq_norm, norm_sub_rev] using (hn z (mem_closedBall_zero_iff.2 hz)).le
  · simpa [dist_eq_norm, norm_sub_rev] using (hn' z (mem_closedBall_zero_iff.2 hz)).le

/-- A sequence of quasiconformal maps has smooth normalised companions which differ from it,
with the inverses, by a null sequence at each point. -/
theorem exists_companions (h₀ : 0 ≤ k) (h₁ : k < 1) {H : ℕ → ℂ ≃ₜ ℂ}
    (hH : ∀ n, IsNormalisedQC k (H n)) :
    ∃ e : ℕ → ℂ ≃ₜ ℂ, (∀ n, IsNormalised k (e n)) ∧ ∀ z,
      Tendsto (fun n => e n z - H n z) atTop (𝓝 0) ∧
        Tendsto (fun n => (e n).symm z - (H n).symm z) atTop (𝓝 0) := by
  choose e he hne using fun n : ℕ =>
    (hH n).exists_isNormalised_near h₀ h₁ n (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨e, he, fun z => ⟨squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat,
    squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩ <;>
  filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  · exact (hne n z ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).1
  · exact (hne n z ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).2

/-- A pointwise limit of normalised maps which is a homeomorphism is quasiconformal. -/
theorem of_tendsto_isNormalised (h₀ : 0 ≤ k) (h₁ : k < 1) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) (hlim : ∀ z, Tendsto (fun n => e n z) atTop (𝓝 (F z))) :
    IsNormalisedQC k F := by
  obtain ⟨μ, p, hm, hb, hp⟩ := exists_coefficient_of_tendsto h₀ h₁ he F.continuous hlim
  exact ⟨tendsto_nhds_unique (hlim 0) (tendsto_const_nhds.congr fun n => (he n).map_zero.symm),
    tendsto_nhds_unique (hlim 1) (tendsto_const_nhds.congr fun n => (he n).map_one.symm),
    μ, p, hm, ae_of_all _ hb, hp⟩

/-- **Closure under limits.** -/
theorem of_tendsto (h₀ : 0 ≤ k) (h₁ : k < 1) {H : ℕ → ℂ ≃ₜ ℂ}
    (hH : ∀ n, IsNormalisedQC k (H n)) (hlim : ∀ z, Tendsto (fun n => H n z) atTop (𝓝 (F z))) :
    IsNormalisedQC k F := by
  obtain ⟨e, he, hd⟩ := exists_companions h₀ h₁ hH
  exact of_tendsto_isNormalised h₀ h₁ he fun z => by simpa using (hd z).1.add (hlim z)

/-- **The inverse.** -/
protected theorem symm (h : IsNormalisedQC k F) (h₀ : 0 ≤ k) (h₁ : k < 1) :
    IsNormalisedQC k F.symm := by
  obtain ⟨e, he, hd⟩ := exists_companions h₀ h₁ fun _ : ℕ => h
  refine of_tendsto_isNormalised h₀ h₁ (fun n => (he n).symm h₁) fun z => ?_
  simpa using (hd z).2.add (tendsto_const_nhds (x := F.symm z))

/-- **Compactness**: a sequence has a subsequence converging with its inverses. -/
theorem exists_subseq (h₀ : 0 ≤ k) (h₁ : k < 1) {H : ℕ → ℂ ≃ₜ ℂ}
    (hH : ∀ n, IsNormalisedQC k (H n)) :
    ∃ (F : ℂ ≃ₜ ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ IsNormalisedQC k F ∧ ∀ z,
      Tendsto (fun n => H (σ n) z) atTop (𝓝 (F z)) ∧
        Tendsto (fun n => (H (σ n)).symm z) atTop (𝓝 (F.symm z)) := by
  obtain ⟨e, he, hd⟩ := exists_companions h₀ h₁ hH
  obtain ⟨F, σ, hσ, -, -, hu⟩ := exists_subseq_tendsto_homeomorph h₀ h₁ he
  have h1 := fun z => (hu ‖z‖).1.tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
  have h2 := fun z => (hu ‖z‖).2.tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
  refine ⟨F, σ, hσ, of_tendsto_isNormalised h₀ h₁ (fun n => he (σ n)) h1, fun z => ⟨?_, ?_⟩⟩
  · simpa [comp_def] using (h1 z).sub ((hd z).1.comp hσ.tendsto_atTop)
  · simpa [comp_def] using (h2 z).sub ((hd z).2.comp hσ.tendsto_atTop)

end IsNormalisedQC

/-- The estimate for the dilatation of a composition. -/
theorem norm_add_le_mul_norm_one_add {u v : ℂ} (hu : ‖u‖ ≤ k₁) (h₁ : k₁ < 1) (hv : ‖v‖ ≤ k₂)
    (h₂ : k₂ < 1) : ‖u + v‖ ≤ (k₁ + k₂) / (1 + k₁ * k₂) * ‖1 + conj u * v‖ := by
  have ha := norm_nonneg u
  have hb := norm_nonneg v
  have hk₁ : 0 ≤ k₁ := ha.trans hu
  have hk₂ : 0 ≤ k₂ := hb.trans hv
  have hpos : 0 < 1 + k₁ * k₂ := by positivity
  have hid : ‖1 + conj u * v‖ ^ 2 - ‖u + v‖ ^ 2 = (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
      conj_im, one_re, one_im]
    ring
  have hX : ‖1 + conj u * v‖ ≤ 1 + k₁ * k₂ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]
    gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have h1 : ‖1 + conj u * v‖ ^ 2 * ((1 - k₁ ^ 2) * (1 - k₂ ^ 2)) ≤
      (1 + k₁ * k₂) ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hX 2) ?_ ?_ (by positivity)
    · exact mul_le_mul (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    · exact mul_nonneg (by nlinarith) (by nlinarith)
  nlinarith

/-- **Composition of normalised maps.** -/
theorem IsNormalised.trans {e d : ℂ ≃ₜ ℂ} (he : IsNormalised k₁ e) (hd : IsNormalised k₂ d)
    (h₁ : k₁ < 1) (h₂ : k₂ < 1) : IsNormalised ((k₁ + k₂) / (1 + k₁ * k₂)) (e.trans d) := by
  have key : ∀ z, ‖wirtingerBar (d ∘ e) z‖ ≤
        (k₁ + k₂) / (1 + k₁ * k₂) * ‖wirtinger (d ∘ e) z‖ ∧ wirtinger (d ∘ e) z ≠ 0 := fun z => by
    obtain ⟨c1, c2⟩ := wirtinger_comp (f := d) (g := e) (z := z)
      (hd.contDiff.differentiable one_ne_zero _) (he.contDiff.differentiable one_ne_zero _)
    set a := wirtinger e z with hadef
    set D := wirtinger d (e z) with hDdef
    have ha : a ≠ 0 := he.wirtinger_ne_zero z
    have hD : D ≠ 0 := hd.wirtinger_ne_zero _
    set u := wirtingerBar e z / a with hudef
    set v := wirtingerBar d (e z) * conj a / (D * a) with hvdef
    have hu : ‖u‖ ≤ k₁ := by
      rw [hudef, norm_div, div_le_iff₀ (norm_pos_iff.2 ha)]
      exact he.norm_wirtingerBar_le z
    have hv : ‖v‖ ≤ k₂ := by
      rw [hvdef, norm_div, norm_mul, norm_mul, RCLike.norm_conj,
        div_le_iff₀ (mul_pos (norm_pos_iff.2 hD) (norm_pos_iff.2 ha)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd.norm_wirtingerBar_le _) (norm_nonneg _)
    have hca : conj a ≠ 0 := (map_ne_zero _).2 ha
    have e1 : wirtinger (d ∘ e) z = D * a * (1 + conj u * v) := by
      rw [c1, hudef, hvdef, map_div₀]
      field_simp
    have e2 : wirtingerBar (d ∘ e) z = D * a * (u + v) := by
      rw [c2, hudef, hvdef]
      field_simp
    refine ⟨?_, ?_⟩
    · rw [e1, e2, norm_mul, norm_mul (D * a), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (norm_add_le_mul_norm_one_add hu h₁ hv h₂) (norm_nonneg _)
    · rw [e1]
      refine mul_ne_zero (mul_ne_zero hD ha) fun h => ?_
      have := norm_sub_norm_le (1 : ℂ) (-(conj u * v))
      rw [sub_neg_eq_add, h, norm_one, norm_neg, norm_mul, RCLike.norm_conj, norm_zero] at this
      nlinarith [norm_nonneg u, norm_nonneg v]
  exact ⟨hd.contDiff.comp he.contDiff, fun z => (key z).1, fun z => (key z).2,
    by simp [he.map_zero, hd.map_zero], by simp [he.map_one, hd.map_one]⟩

/-- The bound for a composition is less than one. -/
theorem composedBound_nonneg_lt_one (h₀ : 0 ≤ k₁) (h₁ : k₁ < 1) (h₀' : 0 ≤ k₂) (h₁' : k₂ < 1) :
    0 ≤ (k₁ + k₂) / (1 + k₁ * k₂) ∧ (k₁ + k₂) / (1 + k₁ * k₂) < 1 :=
  ⟨by positivity, by rw [div_lt_one (by positivity)]; nlinarith⟩

/-- **Composition of quasiconformal maps.** -/
theorem IsNormalisedQC.trans (hF : IsNormalisedQC k₁ F) (hG : IsNormalisedQC k₂ G)
    (h₀ : 0 ≤ k₁) (h₁ : k₁ < 1) (h₀' : 0 ≤ k₂) (h₁' : k₂ < 1) :
    IsNormalisedQC ((k₁ + k₂) / (1 + k₁ * k₂)) (F.trans G) := by
  obtain ⟨e, he, hde⟩ := exists_companions h₀ h₁ fun _ : ℕ => hF
  obtain ⟨d, hd, hdd⟩ := exists_companions h₀' h₁' fun _ : ℕ => hG
  obtain ⟨hK₀, hK₁⟩ := composedBound_nonneg_lt_one h₀ h₁ h₀' h₁'
  refine of_tendsto_isNormalised hK₀ hK₁ (fun n => (he n).trans (hd n) h₁ h₁') fun z => ?_
  have h1 : Tendsto (fun n => e n z) atTop (𝓝 (F z)) := by
    simpa using (hde z).1.add (tendsto_const_nhds (x := F z))
  have h2 : Tendsto (fun n => d n (F z)) atTop (𝓝 (G (F z))) := by
    simpa using (hdd (F z)).1.add (tendsto_const_nhds (x := G (F z)))
  have h3 : Tendsto (fun n => d n (e n z) - d n (F z)) atTop (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδe⟩ := exists_forall_norm_sub_le h₀' h₁' ‖F z‖ (half_pos hε)
    filter_upwards [(Metric.tendsto_nhds.1 h1 δ hδ)] with n hn
    rw [norm_sub_rev]
    rw [dist_eq_norm, norm_sub_rev] at hn
    linarith [hδe _ (hd n) (F z) (e n z) le_rfl hn.le]
  simpa using h3.add h2

/-- The coefficient with given distance from another, in the pseudo-hyperbolic metric. -/
theorem moebius_coefficient_eq {m t : ℂ} (hm : ‖m‖ < 1) (ht : ‖t‖ < 1) :
    (m + (t - m) / (1 - conj m * t)) / (1 + conj m * ((t - m) / (1 - conj m * t))) = t := by
  have h1 : (1 : ℂ) - conj m * t ≠ 0 := fun h => by
    have := norm_sub_norm_le (1 : ℂ) (conj m * t)
    rw [h, norm_one, norm_mul, RCLike.norm_conj, norm_zero] at this
    nlinarith [norm_nonneg m, norm_nonneg t]
  have h2 : (1 : ℂ) - conj m * m ≠ 0 := fun h => by
    have := norm_sub_norm_le (1 : ℂ) (conj m * m)
    rw [h, norm_one, norm_mul, RCLike.norm_conj, norm_zero] at this
    nlinarith [norm_nonneg m]
  rw [add_div' _ _ _ h1, mul_div_assoc', add_div' _ _ _ h1, div_div_div_cancel_right₀ h1,
    div_eq_iff (by ring_nf; ring_nf at h2; exact h2)]
  ring

/-- **The map between two solutions**: if the pseudo-hyperbolic distance of the coefficients of
`F` and `G` is at most `d` then `G ∘ F⁻¹` is `d`-quasiconformal. -/
theorem isNormalisedQC_symm_trans {d : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) (hd₀ : 0 ≤ d) (hd₁ : d < 1)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ z, ‖ν z‖ ≤ k)
    (hdist : ∀ᵐ z, ‖ν z - μ z‖ ≤ d * ‖1 - conj (μ z) * ν z‖)
    (F0 : F 0 = 0) (F1 : F 1 = 1) {p : ℂ → ℂ} (hF : HasWeakWirtinger F p fun z => μ z * p z)
    (G0 : G 0 = 0) (G1 : G 1 = 1) {r : ℂ → ℂ} (hG : HasWeakWirtinger G r fun z => ν z * r z) :
    IsNormalisedQC d (F.symm.trans G) := by
  set τ : ℂ → ℂ := fun z => (ν z - μ z) / (1 - conj (μ z) * ν z)
  have hτm : AEStronglyMeasurable τ volume := ((hνm.aemeasurable.sub hμm.aemeasurable).div
    (((continuous_conj.measurable.comp_aemeasurable hμm.aemeasurable).mul
      hνm.aemeasurable).const_sub 1)).aestronglyMeasurable
  have hτb : ∀ᵐ z, ‖τ z‖ ≤ d := hdist.mono fun z hz => by
    rw [norm_div]
    rcases eq_or_ne ‖1 - conj (μ z) * ν z‖ 0 with h | h
    · simpa [h] using hd₀
    · rwa [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
  have hlμ := locallyIntegrable_of_ae_bound hμm hμb
  have hlτ := locallyIntegrable_of_ae_bound hτm hτb
  obtain ⟨hK₀, hK₁⟩ := composedBound_nonneg_lt_one h₀ h₁ hd₀ hd₁
  set m := fun n => mollifyCutoff n μ
  set t := fun n => mollifyCutoff n τ
  have hm1 : ∀ n z, ‖m n z‖ ≤ k := norm_mollifyCutoff_le hμb
  have ht1 : ∀ n z, ‖t n z‖ ≤ d := norm_mollifyCutoff_le hτb
  set c := fun n z => (m n z + t n z) / (1 + conj (m n z) * t n z) with hc
  have hne : ∀ n z, (1 : ℂ) + conj (m n z) * t n z ≠ 0 := fun n z h => by
    have := norm_sub_norm_le (1 : ℂ) (-(conj (m n z) * t n z))
    rw [sub_neg_eq_add, h, norm_one, norm_neg, norm_mul, RCLike.norm_conj, norm_zero] at this
    nlinarith [norm_nonneg (m n z), norm_nonneg (t n z), hm1 n z, ht1 n z]
  have hcb : ∀ n z, ‖c n z‖ ≤ (k + d) / (1 + k * d) := fun n z => by
    rw [hc, norm_div, div_le_iff₀ (norm_pos_iff.2 (hne n z))]
    exact norm_add_le_mul_norm_one_add (hm1 n z) h₁ (ht1 n z) hd₁
  have hms := contDiff_mollifyCutoff hlμ
  have hcs : ∀ n, ContDiff ℝ ∞ (c n) := fun n => by
    simp only [hc, div_eq_mul_inv]
    exact (((hms n).add (contDiff_mollifyCutoff hlτ n)).mul ((contDiff_const.add
      ((conjCLE.contDiff.comp (hms n)).mul (contDiff_mollifyCutoff hlτ n))).inv (hne n)))
  have hcc : ∀ n, HasCompactSupport (c n) := fun n => by
    refine ((hasCompactSupport_mollifyCutoff (g := μ) n).add
      (hasCompactSupport_mollifyCutoff (g := τ) n)).mono fun z hz h => hz ?_
    simp only [Pi.add_apply] at h
    simp [hc, m, t, h]
  choose e he hes heb using fun n => exists_smooth_normalised h₁ (hms n)
    (hasCompactSupport_mollifyCutoff (g := μ) n) (hm1 n)
  choose g hg hgs hgb using fun n => exists_smooth_normalised hK₁ (hcs n) (hcc n) (hcb n)
  have hclim : ∀ᵐ z, Tendsto (fun n => c n z) atTop (𝓝 (ν z)) := by
    filter_upwards [ae_tendsto_mollifyCutoff hlμ, ae_tendsto_mollifyCutoff hlτ, hμb, hνb, hτb]
      with z hzm hzt hk hk' hz
    have h1 : (1 : ℂ) + conj (μ z) * τ z ≠ 0 := fun h => by
      have := norm_sub_norm_le (1 : ℂ) (-(conj (μ z) * τ z))
      rw [sub_neg_eq_add, h, norm_one, norm_neg, norm_mul, RCLike.norm_conj, norm_zero] at this
      nlinarith [norm_nonneg (μ z), norm_nonneg (τ z)]
    have := (hzm.add hzt).div (tendsto_const_nhds.add
      (((continuous_conj.tendsto _).comp hzm).mul hzt)) h1
    rwa [moebius_coefficient_eq (hk.trans_lt h₁) (hk'.trans_lt h₁)] at this
  have hνb' : ∀ᵐ z, ‖ν z‖ ≤ (k + d) / (1 + k * d) := hνb.mono fun z hz => hz.trans <| by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd₀ (show (0 : ℝ) ≤ 1 - k * k by nlinarith)]
  have hlimF := tendsto_of_coefficients h₀ h₁ (fun n => (hms n).continuous) hm1 hμm hμb
    (ae_tendsto_mollifyCutoff hlμ) he hes heb F0 F1 hF (ae_of_all _ fun z => rfl)
  have hlimG := tendsto_of_coefficients hK₀ hK₁ (fun n => (hcs n).continuous) hcb hνm hνb' hclim
    hg hgs hgb G0 G1 hG (ae_of_all _ fun z => rfl)
  have hcomp : ∀ n, IsNormalised d ((e n).symm.trans (g n)) := fun n => by
    set w₀ := (e n).symm
    have hw₀ : IsNormalised k w₀ := (he n).symm h₁
    have hC : ContDiff ℝ 1 ((g n : ℂ → ℂ) ∘ w₀) := (hg n).contDiff.comp hw₀.contDiff
    have key : ∀ w, ‖wirtingerBar ((g n : ℂ → ℂ) ∘ w₀) w‖ ≤
        d * ‖wirtinger ((g n : ℂ → ℂ) ∘ w₀) w‖ ∧ wirtinger ((g n : ℂ → ℂ) ∘ w₀) w ≠ 0 := by
      intro w
      set z := w₀ w
      have hz : (e n) z = w := (e n).apply_symm_apply w
      have hid : ((g n : ℂ → ℂ) ∘ w₀) ∘ (e n) = g n := funext fun x => by
        show g n ((e n).symm (e n x)) = g n x
        rw [(e n).symm_apply_apply]
      obtain ⟨c1, c2⟩ := wirtinger_comp (f := (g n : ℂ → ℂ) ∘ w₀) (g := e n) (z := z)
        (hC.differentiable one_ne_zero _) ((he n).contDiff.differentiable one_ne_zero _)
      rw [hid, hz] at c1 c2
      set A := wirtinger ((g n : ℂ → ℂ) ∘ w₀) w
      set B := wirtingerBar ((g n : ℂ → ℂ) ∘ w₀) w
      rw [heb n z] at c1 c2
      rw [hgb n z, c1] at c2
      set a := wirtinger (e n) z
      have ha : a ≠ 0 := (he n).wirtinger_ne_zero z
      rw [map_mul] at c1 c2
      have hrel : B * conj a * (1 - c n z * conj (m n z)) = A * a * (c n z - m n z) := by
        linear_combination -c2
      have hsub : c n z - m n z = t n z * (1 - c n z * conj (m n z)) := by
        have hcz : c n z * (1 + conj (m n z) * t n z) = m n z + t n z :=
          div_mul_cancel₀ _ (hne n z)
        linear_combination hcz
      have hne' : (1 : ℂ) - c n z * conj (m n z) ≠ 0 := fun h => by
        have := norm_sub_norm_le (1 : ℂ) (c n z * conj (m n z))
        rw [h, norm_one, norm_mul, RCLike.norm_conj, norm_zero] at this
        nlinarith [norm_nonneg (m n z), norm_nonneg (c n z), hcb n z, hm1 n z]
      rw [hsub, ← mul_assoc] at hrel
      have hB := congrArg norm (mul_right_cancel₀ hne' hrel)
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
        mul_comm ‖B‖, mul_comm ‖A‖, mul_assoc, mul_right_inj' (norm_ne_zero_iff.2 ha)] at hB
      refine ⟨hB.trans_le ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_right (ht1 n z) (norm_nonneg _))), fun hA => ?_⟩
      rw [hA, norm_zero, zero_mul, norm_eq_zero] at hB
      exact (hg n).wirtinger_ne_zero z (by rw [c1, hA, hB]; simp)
    exact ⟨hC, fun w => (key w).1, fun w => (key w).2, by simp [hw₀.map_zero, (hg n).map_zero],
      by simp [hw₀.map_one, (hg n).map_one]⟩
  refine IsNormalisedQC.of_tendsto_isNormalised hd₀ hd₁ hcomp fun w => ?_
  have h3 : Tendsto (fun n => g n ((e n).symm w) - g n (F.symm w)) atTop (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδe⟩ := exists_forall_norm_sub_le hK₀ hK₁ ‖F.symm w‖ (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.1 (hlimF w).2 δ hδ] with n hn
    rw [norm_sub_rev]
    rw [dist_eq_norm, norm_sub_rev] at hn
    linarith [hδe _ (hg n) (F.symm w) ((e n).symm w) le_rfl hn.le]
  simpa using h3.add (hlimG (F.symm w)).1

/-- The identity is normalised. -/
theorem isNormalised_refl (h₀ : 0 ≤ k) : IsNormalised k (Homeomorph.refl ℂ) where
  contDiff := contDiff_id
  norm_wirtingerBar_le z := by
    show ‖wirtingerBar id z‖ ≤ _
    rw [(wirtinger_of_differentiableAt differentiableAt_id).2, norm_zero]
    positivity
  wirtinger_ne_zero z := by
    show wirtinger id z ≠ 0
    rw [(wirtinger_of_differentiableAt differentiableAt_id).1]
    simp
  map_zero := rfl
  map_one := rfl

/-- A normalised `0`-quasiconformal map is the identity. -/
theorem IsNormalisedQC.eq_refl (h : IsNormalisedQC 0 F) : F = Homeomorph.refl ℂ := by
  obtain ⟨μ, p, hm, hb, hp⟩ := h.exists_coefficient
  refine eq_of_tendsto_symm le_rfl one_pos hm (μn := fun _ _ => 0) (fun _ => continuous_const)
    (fun _ _ => by simp) hb (hb.mono fun z hz => by simp [norm_le_zero_iff.1 hz])
    (e := fun _ => Homeomorph.refl ℂ) (fun _ => isNormalised_refl le_rfl) (fun _ => contDiff_id)
    (fun n z => ?_) (fun w => tendsto_const_nhds) h.map_zero h.map_one hp (ae_of_all _ fun z => rfl)
  show wirtingerBar id z = _
  rw [(wirtinger_of_differentiableAt differentiableAt_id).2, zero_mul]

/-- A coefficient bounded by `k < 1` has at most one normalised homeomorphic weak solution. -/
theorem eq_of_coefficient (h₀ : 0 ≤ k) (h₁ : k < 1) (hμ : AEStronglyMeasurable μ volume)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ k) {q q' r r' : ℂ → ℂ}
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F q r) (hr : ∀ᵐ z, r z = μ z * q z)
    (G0 : G 0 = 0) (G1 : G 1 = 1) (hG : HasWeakWirtinger G q' r')
    (hr' : ∀ᵐ z, r' z = μ z * q' z) : F = G := by
  have h := (isNormalisedQC_symm_trans h₀ h₁ le_rfl zero_lt_one hμ hb hμ hb
    (ae_of_all _ fun z => by simp) F0 F1 (hF.congr (ae_eq_refl _) hr) G0 G1
    (hG.congr (ae_eq_refl _) hr')).eq_refl
  ext z
  simpa using (DFunLike.congr_fun h (F z)).symm

end MeasurableRiemann

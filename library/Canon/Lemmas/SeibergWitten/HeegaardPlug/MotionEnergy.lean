/-
The motion of the fields of rigid surfaces has a small energy.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsFlatBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidSurface

/-!
# The energy of the motion

The field of a rigid surface moves slowly at early and late times, and it moves in the strips behind
the pages only. The strips of fine fields are as thin as we like, so the motion has a small energy.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_lintegral_norm_sq_deriv_le`
-/

open Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (integrable_exp_neg_abs_time)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]

namespace AlignedField

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {d : ℝ}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- **Guided fields move in a closed set** of small volume, if their strips lie in thin ones. -/
theorem IsGuided.exists_isClosed_frameVolume_le (h : N.IsGuided K κ ℓ η q G ξ V) (hw : 0 < w)
    (hμ : 0 < μ) (hneck : ∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B) {r : ℝ} (hr : r ∈ Ioc 0 δ)
    (hηr : ∀ j (p : ℂ × ℝ), p.2 ∈ Ioo 0 (N.delay j) → |p.1.im| ≤ η * N.height j p.2 →
      p ∈ lineDomain r μ (-r) (N.delay j)) :
    ∃ D : Set M, IsClosed D ∧ (∀ x ∉ D, ∀ s, (G s).field x = N.field x) ∧
      frameVolume N.frame D ≤ 2 * g * ENNReal.ofReal (4 * w * r ^ 2 + 8 * w * r * μ) := by
  set C : Fin g ⊕ Fin g → Set (ℂ × ℝ) := fun j =>
    {p | p.2 ∈ Icc (μ / 16) (N.delay j - μ) ∧ |p.1.im| ≤ η * N.height j p.2}
  have hC (j) : C j ⊆ lineDomain r μ (-r) (N.delay j) := fun p hp =>
    hηr j p ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2
  have hrδ (j) : lineDomain r μ (-r) (N.delay j) ⊆ lineDomain δ μ (-δ) (N.delay j) :=
    fun p hp => ⟨⟨by linarith [hp.1.1, hr.2], hp.1.2⟩,
      hp.2.trans_le (mul_le_mul_of_nonneg_right hr.2 (Real.exp_pos _).le)⟩
  have hline (j) := (N.isLineStrip j).mono (isOpen_lineDomain ..) (hrδ j)
  have hD : IsClosed (⋃ j, N.line j '' C j) :=
    isClosed_iUnion_of_finite fun j => ((hline j).isCompact_image hw.ne'
      (continuous_const.mul (contDiff_neckHeight H.contDiff_stretch).continuous) (hC j)).isClosed
  refine ⟨_, hD, fun x hx s => ?_, ?_⟩
  · refine ExactField.field_eq_of_eventually (G := N.toExactField) ?_ fun k => by rw [h.frame_eq s]
    filter_upwards [hD.isOpen_compl.mem_nhds hx] with y hy
    exact h.form_eq s y fun j p hp hp' hpy =>
      hy (mem_iUnion.2 ⟨j, p, ⟨Ioo_subset_Icc_self hp', hp.2.le⟩, hpy⟩)
  · refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      (measure_mono (image_mono (hC j))).trans ((hline j).frameVolume_image_le
        (by cases j <;> simp [zeroSign]) hw hr.1 hμ fun p hp =>
          N.isLineMap_turn hμ (hr.1.trans_le hr.2) hneck (hrδ j hp))).trans ?_)
    simp [two_mul]

end AlignedField

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  [CompactSpace M]

/-- **The motion of fine fields** has a small energy. -/
theorem IsAligning.holds_lintegral_norm_sq_deriv_le (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w)
    {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {e : ℝ≥0∞} (he : e ≠ 0) :
    HoldsForFineFields F w A P ν ε δ fun η N =>
      ∀ (K : ℝ) (q : ℂ → SymmetricProductSpace S g) (u : (y : M) → TangentSpace (𝓡 3) y)
        (G₁ G₂ : ExactField o) (x : SymmetricProductSpace S g) (k m i : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ) (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m i δ₁ η₁ σ₀),
        ∫⁻ p : ℝ × M, ‖deriv (fun t => (R.field t).field p.2) p.1‖ₑ ^ 2
          ∂(volume.prod (frameVolume N.frame)) ≤ e := by
  obtain ⟨d₀, hspeed⟩ := AlignedField.exists_norm_deriv_field_le (T := T) (L := L) (o := o) (ι := ι)
    (c := c) hw hA.pos (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hκ hℓ C
  refine .of_isFlat ⟨0, d₀, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  obtain ⟨K, hK⟩ := hspeed d hd H
  -- the thickness of the strips
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ t : ℝ, ‖K * Real.exp (-κ * |t|)‖ₑ ^ 2 := ⟨_, rfl⟩
  have hJ0 : J ≠ ⊤ := by
    have h1 := ((integrable_exp_neg_abs_time (δ := 2 * κ) (by positivity)).const_mul (K ^ 2)).2.ne
    rw [hJ]
    convert h1 using 3 with t
    rw [← enorm_pow, mul_pow, ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring
  filter_upwards [hA.eventually_le] with n hn
  have hδ := hA.pos_right n
  obtain ⟨r, hr, hre⟩ : ∃ r ∈ Ioc 0 (δ n),
      J * (2 * g * ENNReal.ofReal (4 * w * r ^ 2 + 8 * w * r * r)) ≤ e := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (4 * w * r ^ 2 + 8 * w * r * r)) (𝓝[>] 0)
        (𝓝 0) := ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.const_mul (a := J) (ENNReal.Tendsto.const_mul
      (a := 2 * (g : ℝ≥0∞)) h1 (.inr (by finiteness))) (.inr hJ0)
    rw [mul_zero, mul_zero] at h2
    obtain ⟨r, h3, h4⟩ := ((h2.eventually_le_const (pos_iff_ne_zero.2 he)).and
      (Ioc_mem_nhdsGT hδ)).exists
    exact ⟨r, h4, h3⟩
  refine .of_forall fun α H' hH' _ => ?_
  obtain ⟨B₀, hB₀, -, hneck⟩ := H'.exists_neckPoint_mem_ball hw.le (d + 1) (H.radius (d + 1) + 1)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  obtain ⟨η₁, hη₁, h1⟩ := hK H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
    ⟨hδ, hn⟩ (hB₀.le.trans hB)
  obtain ⟨η₀, hη₀, h2⟩ := AlignedField.exists_forall_mem_strip (F := F n) (A := A n) (ε := ε n)
    (H := H') (B := B) hw hδ (fun j => (hA.isSqueeze j).mono hn)
    (hH'.radius_eq ▸ hB₀.le.trans hB)
  have hηr : 0 < η₀ * r / (2 * δ n) := div_pos (mul_pos hη₀ hr.1) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT (lt_min hη₁ hηr)] with η hη
  filter_upwards [h1 η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩, Ioc_mem_nhdsGT hr.1] with μ h1 hμ N _
    K' q u G₁ G₂ x k m i δ₁ η₁ σ₀ R
  have hG : N.IsGuided K' κ ℓ η q R.field R.curve
      fun j => curlField (N.edgeForm η j (R.edge j)) := by
    have := R.isGuided
    rwa [funext R.guide_eq] at this
  obtain ⟨D, hD, hDN, hDr⟩ := hG.exists_isClosed_frameVolume_le hw hμ.1
    (fun t ht z hz => ball_subset_ball hB (hneck t ht z hz.le)) hr fun j p hp hp' => by
      have h3 : 0 < N.height j p.2 := neckHeight_pos H'.stretch_pos hμ.1.ne' _
      have h4 : |p.1.im| * (δ n / r) < η₀ * N.height j p.2 := by
        have h5 := mul_le_mul_of_nonneg_right (hη.2.trans (min_le_right _ _)) h3.le
        have h6 := mul_le_mul_of_nonneg_right (hp'.trans h5) (div_pos hδ hr.1).le
        have h7 : η₀ * r / (2 * δ n) * N.height j p.2 * (δ n / r) = η₀ * N.height j p.2 / 2 := by
          have := hr.1.ne'
          field_simp
        linarith [mul_pos hη₀ h3]
      have h5 := (h2 μ hμ.1 N j (⟨p.1.re, p.1.im * (δ n / r)⟩, p.2) ⟨hp, by
        simpa [abs_mul, abs_of_pos (div_pos hδ hr.1)] using h4⟩).1.2
      refine ⟨⟨by linarith [hp.1, hr.1], hp.2⟩, ?_⟩
      have h6 : |p.1.im| * (δ n / r) < δ n * Real.exp (-2 * max p.2 0 / μ) := by
        simpa [abs_mul, abs_of_pos (div_pos hδ hr.1)] using h5
      have h7 := mul_lt_mul_of_pos_right h6 (div_pos hr.1 hδ)
      have h8 : |p.1.im| * (δ n / r) * (r / δ n) = |p.1.im| := by
        have := hr.1.ne'
        field_simp
      have h9 : δ n * Real.exp (-2 * max p.2 0 / μ) * (r / δ n) =
          r * Real.exp (-2 * max p.2 0 / μ) := by
        field_simp
      rwa [h8, h9] at h7
  have := isFiniteMeasure_frameVolume N.isFrame
  calc ∫⁻ p : ℝ × M, ‖deriv (fun t => (R.field t).field p.2) p.1‖ₑ ^ 2
        ∂(volume.prod (frameVolume N.frame))
      ≤ ∫⁻ p : ℝ × M, ‖K * Real.exp (-κ * |p.1|)‖ₑ ^ 2 * D.indicator 1 p.2
        ∂(volume.prod (frameVolume N.frame)) := lintegral_mono fun p => by
          by_cases hp : p.2 ∈ D
          · have h3 := h1 N R.edge R.isEdge K' q R.field R.curve hG p.1 p.2
            simp only [indicator_of_mem hp, Pi.one_apply, mul_one]
            gcongr
            exact enorm_le_iff_norm_le.2 (h3.trans (Real.le_norm_self _))
          · simp [hDN p.2 hp]
    _ = J * frameVolume N.frame D := by
          rw [hJ, ← lintegral_indicator_one hD.measurableSet]
          exact lintegral_prod_mul (f := fun t : ℝ => ‖K * Real.exp (-κ * |t|)‖ₑ ^ 2) (by fun_prop)
            (measurable_one.indicator hD.measurableSet).aemeasurable
    _ ≤ e := by
          refine (mul_le_mul_right (hDr.trans ?_) J).trans hre
          gcongr
          exacts [by have := hr.1; positivity, hμ.2]

end SeibergWitten.HeegaardPlug

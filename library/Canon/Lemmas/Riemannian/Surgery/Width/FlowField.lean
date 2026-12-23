/-
The ambient metrics of a Ricci flow as a family of fields of forms.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Target
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.RicciFlow.Derivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The ambient metrics of a Ricci flow

The ambient metrics of a Ricci flow are smooth in the time and the point together.  On a compact
set and a compact interval of times this bounds their time derivative and the error of the
expansion to first order by multiples of the metrics themselves.

## Main definitions

* `Riemannian.Width.fieldRate`: the time derivative of a family of fields of forms.

## Main results

* `Riemannian.Width.contDiffOn_ambientFamily`: joint smoothness.
* `Riemannian.Width.fieldRate_ambientMetric`: along a Ricci flow the rate is `-2 χ r^* Ric`.
* `Riemannian.Width.exists_family_bounds`: the bounds.
-/

open Filter Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ} {I : Set ℝ}

/-- The derivative in time of a family of fields of forms, within an interval of times. -/
def fieldRate (G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (I : Set ℝ) (t : ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  derivWithin (fun s => G s x) I t

variable (hI : UniqueDiffOn ℝ I)
  (hG : ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.1 p.2) (I ×ˢ univ))
include hI hG

omit hI in
/-- The family has its rate as derivative in time. -/
theorem hasDerivWithinAt_fieldRate {t : ℝ} (ht : t ∈ I) (x : E) :
    HasDerivWithinAt (fun s => G s x) (fieldRate G I t x) I t :=
  have h : ContDiffOn ℝ ∞ (fun s => G s x) I :=
    hG.comp (contDiffOn_id.prodMk (contDiffOn_const (c := x))) fun _ hs => mk_mem_prod hs (mem_univ x)
  ((h.differentiableOn (by simp)) t ht).hasDerivWithinAt

/-- The rate is smooth in the time and the point together. -/
theorem contDiffOn_fieldRate :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => fieldRate G I p.1 p.2) (I ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (I ×ˢ (univ : Set E)) := hI.prod uniqueDiffOn_univ
  refine ((hG.fderivWithin hU (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × E)))).congr fun p hp => ?_
  have h := ((hG.differentiableOn (by simp)) p hp).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun s : ℝ => (s, p.2)) ((1, 0) : ℝ × E) I p.1 :=
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
  exact (h.comp_hasDerivWithinAt (x := p.1) hc fun s hs => mk_mem_prod hs (mem_univ p.2)).derivWithin
    (hI p.1 hp.1)

/-- The rate at a time is continuous in the point. -/
theorem continuous_fieldRate {t : ℝ} (ht : t ∈ I) : Continuous (fieldRate G I t) :=
  (contDiffOn_fieldRate hI hG).continuousOn.comp_continuous (Continuous.prodMk_right t)
    fun x => ⟨ht, mem_univ x⟩

/-- **The bounds of a family of fields of inner products.**  On a compact set and a compact
interval of times the rate, and the error of the expansion to first order, are bounded by
multiples of the field, and the fields at two times are comparable. -/
theorem exists_family_bounds [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {t₀ t₁ : ℝ}
    (hsub : Icc t₀ t₁ ⊆ I) (hpos : ∀ t x v, v ≠ 0 → 0 < G t x v v) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc t₀ t₁, ∀ x ∈ K, ∀ v,
      |fieldRate G I t x v v| ≤ C * G t x v v ∧ ∀ s ∈ Icc t₀ t,
        G t x v v ≤ G s x v v + (t - s) * fieldRate G I t x v v + C * (t - s) ^ 2 * G t x v v ∧
        G t x v v ≤ (1 + C * (t - s)) * G s x v v := by
  have hJK : IsCompact (Icc t₀ t₁ ×ˢ K) := isCompact_Icc.prod hK
  have hsub' : Icc t₀ t₁ ×ˢ K ⊆ I ×ˢ univ := prod_mono hsub (subset_univ K)
  have hR := contDiffOn_fieldRate hI hG
  obtain ⟨C₁, hC₁⟩ := hJK.exists_bound_of_continuousOn (hR.continuousOn.mono hsub')
  obtain ⟨C₂, hC₂⟩ :=
    hJK.exists_bound_of_continuousOn ((contDiffOn_fieldRate hI hR).continuousOn.mono hsub')
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Icc t₀ t₁ ×ˢ K, ∀ v,
      c * ‖v‖ ^ 2 ≤ G p.1 p.2 v v := by
    rcases (Icc t₀ t₁ ×ˢ K ×ˢ Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun p hp v => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hm : (p.1, (p.2, ‖v‖⁻¹ • v)) ∈ Icc t₀ t₁ ×ˢ K ×ˢ Metric.sphere (0 : E) 1 :=
          ⟨hp.1, hp.2, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
        simp [he] at hm
    · obtain ⟨q, hq, hmin⟩ := (isCompact_Icc.prod (hK.prod (isCompact_sphere (0 : E) 1))
        ).exists_isMinOn hne (f := fun q : ℝ × E × E => G q.1 q.2.1 q.2.2 q.2.2) (by
          refine ((ContinuousOn.clm_apply (hG.continuousOn.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
              fun q hq => ⟨hsub hq.1, mem_univ _⟩) ?_).clm_apply ?_) <;>
            exact (continuous_snd.comp continuous_snd).continuousOn)
      have hq0 : q.2.2 ≠ 0 := fun h => by simpa [h] using hq.2.2
      refine ⟨_, hpos q.1 q.2.1 q.2.2 hq0, fun p hp v => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hm : (p.1, (p.2, ‖v‖⁻¹ • v)) ∈ Icc t₀ t₁ ×ˢ K ×ˢ Metric.sphere (0 : E) 1 :=
          ⟨hp.1, hp.2, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
        have h := mul_le_mul_of_nonneg_right (hmin hm) (sq_nonneg ‖v‖)
        refine h.trans_eq ?_
        simp only [map_smul, smul_apply, smul_eq_mul]
        field_simp
  set B := max C₁ (max C₂ 0) with hB
  have hB0 : 0 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  set C := B / c with hC
  have hC0 : 0 ≤ C := div_nonneg hB0 hc0.le
  have hform : ∀ (W : E →L[ℝ] E →L[ℝ] ℝ) (v : E), |W v v| ≤ ‖W‖ * ‖v‖ ^ 2 := fun W v => by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact (W v).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (W.le_opNorm v) (norm_nonneg v))
  have hrel : ∀ (W : E →L[ℝ] E →L[ℝ] ℝ) (m : ℝ), 0 ≤ m → ‖W‖ ≤ B * m → ∀ p ∈ Icc t₀ t₁ ×ˢ K,
      ∀ v, |W v v| ≤ C * m * G p.1 p.2 v v := fun W m hm hW p hp v => by
    refine ((hform W v).trans (mul_le_mul_of_nonneg_right hW (sq_nonneg _))).trans ?_
    rw [show C * m * G p.1 p.2 v v = B * m * (G p.1 p.2 v v / c) by rw [hC]; ring]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hc0).2 (hc p hp v)) (mul_nonneg hB0 hm)
  refine ⟨C, hC0, fun t ht x hx v => ⟨?_, fun s hs => ?_⟩⟩
  · refine (hrel _ 1 zero_le_one ?_ (t, x) ⟨ht, hx⟩ v).trans_eq (by rw [mul_one])
    rw [mul_one]
    exact (hC₁ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
  have hsI : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
  have hst : Icc s t ⊆ Icc t₀ t₁ := Icc_subset_Icc hs.1 ht.2
  have hd : ∀ τ ∈ Icc s t, HasDerivWithinAt (fun τ => G τ x) (fieldRate G I τ x) (Icc s t) τ :=
    fun τ hτ => (hasDerivWithinAt_fieldRate hG (hsub (hst hτ)) x).mono (hst.trans hsub)
  have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
  have hlip : ∀ τ ∈ Icc s t, ‖fieldRate G I τ x - fieldRate G I t x‖ ≤ B * (t - s) := by
    intro τ hτ
    refine ((convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B)
      (f := fun τ => fieldRate G I τ x) (fun σ hσ =>
        (hasDerivWithinAt_fieldRate hR (hsub (hst hσ)) x).mono (hst.trans hsub))
      (fun σ hσ => (hC₂ (σ, x) ⟨hst hσ, hx⟩).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (right_mem_Icc.2 hs.2) hτ).trans ?_
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hτ.2)]
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hB0
  have htay : ‖G t x - G s x - (t - s) • fieldRate G I t x‖ ≤ B * (t - s) ^ 2 := by
    have := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => G τ x - (τ - s) • fieldRate G I t x)
      (fun τ hτ => (hd τ hτ).sub
        (((hasDerivWithinAt_id τ (Icc s t)).sub_const s).smul_const (fieldRate G I t x)))
      (fun τ hτ => by simpa using hlip τ hτ) (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2)
    simp only [sub_self, zero_smul, sub_zero] at this
    rw [Real.norm_eq_abs, abs_of_nonneg hts] at this
    refine (le_of_eq ?_).trans (this.trans_eq (by ring))
    congr 1
    abel
  refine ⟨?_, ?_⟩
  · have h := hrel _ ((t - s) ^ 2) (sq_nonneg _) htay (t, x) ⟨ht, hx⟩ v
    simp only [sub_apply, smul_apply, smul_eq_mul] at h
    linarith [(abs_le.1 h).2]
  · have h1 : ‖G t x - G s x‖ ≤ B * (t - s) := by
      refine ((convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B) hd
        (fun τ hτ => (hC₁ (τ, x) ⟨hst hτ, hx⟩).trans (le_max_left _ _))
        (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2)).trans_eq ?_
      rw [Real.norm_eq_abs, abs_of_nonneg hts]
    have h := hrel _ (t - s) hts h1 (s, x) ⟨hsI, hx⟩ v
    simp only [sub_apply] at h
    linarith [(abs_le.1 h).2]

end Abstract

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The coefficients of a Ricci flow in a chart, composed with a map into the chart. -/
theorem contDiffWithinAt_chartFamily (hg : IsRicciFlowOn g I)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : EuclideanSpace ℝ (Fin N)}
    (hrx : r x ∈ e.source) (hR : ContDiffAt ℝ ∞ (e ∘ r) x) (hrc : ContinuousAt r x) {t : ℝ}
    (ht : t ∈ I) :
    ContDiffWithinAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
      chartMetric (g p.1).inner e ((e ∘ r) p.2)) (I ×ˢ univ) (t, x) := by
  have hsnd : ContDiffWithinAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) => p.2) (I ×ˢ univ)
      (t, x) := contDiffWithinAt_snd
  have hf : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) => (p.1, (e ∘ r) p.2)) (I ×ˢ univ) (t, x) :=
    contDiffWithinAt_fst.prodMk (ContDiffAt.comp_contDiffWithinAt (g := e ∘ r) (t, x) hR hsnd)
  have hq : ContDiffWithinAt ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g q.1).inner e q.2) (I ×ˢ e.target)
      (t, (e ∘ r) x) :=
    hg.contDiffOn_chartMetric e he (t, (e ∘ r) x) ⟨ht, e.map_source hrx⟩
  have hpre : (fun p : ℝ × EuclideanSpace ℝ (Fin N) => (p.1, (e ∘ r) p.2)) ⁻¹' (I ×ˢ e.target) ∈
      𝓝[I ×ˢ univ] (t, x) := by
    filter_upwards [eventually_mem_nhdsWithin,
      ((continuous_snd.tendsto (t, x)).eventually
        (hrc.preimage_mem_nhds (e.open_source.mem_nhds hrx))).filter_mono nhdsWithin_le_nhds]
      with p hp hps
    exact ⟨hp.1, e.map_source hps⟩
  have key := ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin
    (g := fun q : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g q.1).inner e q.2)
    (f := fun p : ℝ × EuclideanSpace ℝ (Fin N) => (p.1, (e ∘ r) p.2)) (t, x) hq hf hpre
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) rfl

/-- **The ambient metrics of a Ricci flow are smooth in time and space.** -/
theorem contDiffOn_ambientFamily (hT : IsTube (n := n) ι r χ U) (hg : IsRicciFlowOn g I) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) => ambientMetric (g p.1) ι r χ p.2)
      (I ×ˢ univ) := by
  refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
  simp only [ambientMetric_apply]
  rintro ⟨t, x⟩ ⟨ht, -⟩
  by_cases hx : x ∈ tsupport χ
  · have hxU := hT.tsupport_subset hx
    set e := chartAt (EuclideanSpace ℝ (Fin n)) (r x)
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
    have hrx : r x ∈ e.source := mem_chart_source _ _
    obtain ⟨hR, hφ, -⟩ := hT.chart_read (g := g t) he hxU hrx
    have hrc : ContinuousAt r x :=
      (hT.contMDiffOn_retraction.contMDiffAt (hT.isOpen.mem_nhds hxU)).continuousAt
    have hsnd : ContDiffWithinAt ℝ ∞ (Prod.snd : ℝ × EuclideanSpace ℝ (Fin N) → _) (I ×ˢ univ)
        (t, x) := contDiffWithinAt_snd
    have hd : ∀ c, ContDiffWithinAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (e ∘ r) p.2 c) (I ×ˢ univ) (t, x) := fun c =>
      ContDiffAt.comp_contDiffWithinAt (g := fun z => fderiv ℝ (e ∘ r) z c) (t, x)
        ((hR.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) hsnd
    have hd' : ∀ c, ContDiffWithinAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (ι ∘ e.symm) ((e ∘ r) p.2) (fderiv ℝ (e ∘ r) p.2 c)) (I ×ˢ univ) (t, x) :=
      fun c => (ContDiffAt.comp_contDiffWithinAt
        (g := fun z => fderiv ℝ (ι ∘ e.symm) ((e ∘ r) z)) (t, x)
        (ContDiffAt.comp (g := fderiv ℝ (ι ∘ e.symm)) x (hφ.fderiv_right (m := ∞) (by simp)) hR)
        hsnd).clm_apply (hd c)
    have hh := contDiffWithinAt_chartFamily hg he hrx hR hrc ht
    have hχ : ContDiffWithinAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin N) => χ p.2) (I ×ˢ univ)
        (t, x) := hT.contDiff_cutoff.contDiffAt.comp_contDiffWithinAt (t, x) hsnd
    have hs := (hχ.mul (((hh.clm_apply (hd a)).clm_apply (hd b)).add
      (((contDiffWithinAt_const (c := a)).sub (hd' a)).inner ℝ
        ((contDiffWithinAt_const (c := b)).sub (hd' b))))).add
      (((contDiffWithinAt_const (c := (1 : ℝ))).sub hχ).mul
        (contDiffWithinAt_const (c := (⟪a, b⟫ : ℝ))))
    have hev : ∀ᶠ p in 𝓝 (t, x), p.2 ∈ U ∧ r p.2 ∈ e.source :=
      ((continuous_snd.tendsto (t, x)).eventually (hT.isOpen.mem_nhds hxU)).and
        ((continuous_snd.tendsto (t, x)).eventually
          (hrc.preimage_mem_nhds (e.open_source.mem_nhds hrx)))
    refine hs.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds |>.mono fun p hp => ?_) ?_
    · obtain ⟨-, -, h⟩ := hT.chart_read (g := g p.1) he hp.1 hp.2
      simp only [(h a b).1, (h a b).2, (h b a).2, Function.comp_apply]
    · obtain ⟨-, -, h⟩ := hT.chart_read (g := g t) he hxU hrx
      simp only [(h a b).1, (h a b).2, (h b a).2, Function.comp_apply]
  · refine (contDiffWithinAt_const (c := (⟪a, b⟫ : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [((continuous_snd.tendsto (t, x)).eventually
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)).filter_mono nhdsWithin_le_nhds] with p hp
      simp [image_eq_zero_of_notMem_tsupport hp]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Along a Ricci flow the rate of the ambient metric is `-2 χ` times the pullback of the Ricci
tensor. -/
theorem fieldRate_ambientMetric (hT : IsTube (n := n) ι r χ U) (hg : IsRicciFlowOn g I) {t : ℝ}
    (ht : t ∈ I) (x a b : EuclideanSpace ℝ (Fin N)) :
    fieldRate (fun s => ambientMetric (g s) ι r χ) I t x a b =
      χ x * (-2 * ricciTensor (g t) (r x) (mfderiv (𝓡 N) (𝓡 n) r x a)
        (mfderiv (𝓡 N) (𝓡 n) r x b)) := by
  have hI : UniqueDiffWithinAt ℝ I t := by
    obtain ⟨c, hc, d, hd, hcd⟩ := hg.nontrivial.exists_lt
    exact uniqueDiffWithinAt_convex hg.ordConnected.convex
      ((nonempty_Ioo.2 hcd).mono (interior_maximal
        (Ioo_subset_Icc_self.trans (hg.ordConnected.out hc hd)) isOpen_Ioo)) (subset_closure ht)
  have h0 := hasDerivWithinAt_fieldRate
    (contDiffOn_ambientFamily hT hg) ht x (G := fun s => ambientMetric (g s) ι r χ)
  have h1 := (h0.clm_apply (hasDerivWithinAt_const t I a)).clm_apply (hasDerivWithinAt_const t I b)
  simp only [map_zero, add_zero] at h1
  have h2 : HasDerivWithinAt (fun s => ambientMetric (g s) ι r χ x a b)
      (χ x * (-2 * ricciTensor (g t) (r x) (mfderiv (𝓡 N) (𝓡 n) r x a)
        (mfderiv (𝓡 N) (𝓡 n) r x b))) I t := by
    simp only [ambientMetric_apply]
    exact (((hg.hasDerivWithinAt_inner t ht (r x) _ _).add_const _).const_mul (χ x)).add_const _
  exact (h1.derivWithin hI).symm.trans (h2.derivWithin hI)

end Riemannian.Width

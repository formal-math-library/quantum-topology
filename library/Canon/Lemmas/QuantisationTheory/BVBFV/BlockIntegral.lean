/-
Integrals over configurations of two blocks of points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Configurations of two blocks of points

On a closed manifold of positive dimension the configurations in which a point of one block meets
a point of another are null, so the integral of a form that factors over two blocks of points is
the product of the two integrals.

## Main results

* `QuantisationTheory.BVBFV.volume_meet_eq_zero`: two given points meet on a null set.
* `QuantisationTheory.BVBFV.configurationIntegral_block`: the integral of a product.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n a b m : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

omit [IsManifold (𝓡 n) ∞ N] in
/-- The coordinates at which two given points of a configuration are one point of the manifold
form a null set. -/
theorem volume_meet_eq_zero (hn : 1 ≤ n) (c : Fin m → N) {p q : Fin m} (hpq : p ≠ q) :
    volume {y : Fin m → EuclideanSpace ℝ (Fin n) | y p ∈ (extChartAt (𝓡 n) (c p)).target ∧
      y q ∈ (extChartAt (𝓡 n) (c q)).target ∧
      (extChartAt (𝓡 n) (c p)).symm (y p) = (extChartAt (𝓡 n) (c q)).symm (y q)} = 0 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  cases m with
  | zero => exact p.elim0
  | succ m =>
    set P := extChartAt (𝓡 n) (c p)
    set Q := extChartAt (𝓡 n) (c q)
    set S : Set (EuclideanSpace ℝ (Fin n)) := Q.target ∩ Q.symm ⁻¹' P.source
    have hS : IsOpen S := (continuousOn_extChartAt_symm (c q)).isOpen_inter_preimage
      (isOpen_extChartAt_target _) (isOpen_extChartAt_source _)
    set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      S.piecewise (fun z => P (Q.symm z)) 0
    have hg : Measurable g :=
      ContinuousOn.measurable_piecewise ((continuousOn_extChartAt (c p)).comp
        ((continuousOn_extChartAt_symm (c q)).mono inter_subset_left) fun z hz => hz.2)
        continuous_zero.continuousOn hS.measurableSet
    obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hpq.symm
    refine measure_mono_null (t := {y | y p = g (y (p.succAbove q'))}) ?_ ?_
    · rintro y ⟨hp, hq, h⟩
      have hy : y (p.succAbove q') ∈ S := ⟨hq, by rw [mem_preimage, ← h]; exact P.map_target hp⟩
      show y p = g (y (p.succAbove q'))
      rw [show g (y (p.succAbove q')) = _ from piecewise_eq_of_mem _ _ _ hy, ← h, P.right_inv hp]
    · have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin n) ×
          (Fin m → EuclideanSpace ℝ (Fin n)) | z.1 = g (z.2 q')} :=
        measurableSet_eq_fun measurable_fst
          (hg.comp ((measurable_pi_apply q').comp measurable_snd))
      rw [show {y : Fin (m + 1) → EuclideanSpace ℝ (Fin n) | y p = g (y (p.succAbove q'))} =
          MeasurableEquiv.piFinSuccAbove (fun _ => EuclideanSpace ℝ (Fin n)) p ⁻¹'
            {z | z.1 = g (z.2 q')} from rfl,
        (volume_preserving_piFinSuccAbove (fun _ => EuclideanSpace ℝ (Fin n)) p).measure_preimage
          hset.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hset]
      exact (lintegral_congr fun r : Fin m → EuclideanSpace ℝ (Fin n) =>
        measure_singleton (g (r q'))).trans lintegral_zero

/-- The coordinates of a configuration without bulk points are those of the points. -/
theorem measurePreserving_snd_configurationVector :
    MeasurePreserving (Prod.snd : ConfigurationVector n 0 m → _) volume volume := by
  refine ⟨measurable_snd, ?_⟩
  rw [Measure.volume_eq_prod, Measure.map_snd_prod]
  simp [volume_pi]

/-- The projection to the coordinates of the points is an embedding when there are no bulk
points. -/
theorem measurableEmbedding_snd_configurationVector :
    MeasurableEmbedding (Prod.snd : ConfigurationVector n 0 m → _) :=
  (MeasurableEquiv.mk (Equiv.uniqueProd (Fin m → EuclideanSpace ℝ (Fin n))
    (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) measurable_snd
      (measurable_const.prodMk measurable_id)).measurableEmbedding

omit [IsManifold (𝓡 n) ∞ N] in
theorem configurationTarget_eq_preimage_snd (c : Fin 0 → Empty) (e : Fin m → N) :
    configurationTarget c e = Prod.snd ⁻¹' {z : Fin m → EuclideanSpace ℝ (Fin n) |
      (∀ v, z v ∈ (extChartAt (𝓡 n) (e v)).target) ∧
        Injective fun v => (extChartAt (𝓡 n) (e v)).symm (z v)} :=
  Set.ext fun _ => ⟨fun h => ⟨h.2.1, h.2.2.2⟩,
    fun h => ⟨fun v => v.elim0, h.1, injective_of_subsingleton _, h.2⟩⟩

omit [IsManifold (𝓡 n) ∞ N] in
/-- An integral over the coordinates of configurations with no bulk points is one over the
coordinates of the points. -/
theorem setIntegral_configurationTarget (c : Fin 0 → Empty) (e : Fin m → N)
    (G : ConfigurationVector n 0 m → ℂ) :
    ∫ u in configurationTarget c e, G u =
      ∫ z in {z : Fin m → EuclideanSpace ℝ (Fin n) |
          (∀ v, z v ∈ (extChartAt (𝓡 n) (e v)).target) ∧
            Injective fun v => (extChartAt (𝓡 n) (e v)).symm (z v)}, G (0, z) := by
  rw [configurationTarget_eq_preimage_snd,
    ← measurePreserving_snd_configurationVector.setIntegral_preimage_emb
      measurableEmbedding_snd_configurationVector]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
    congrArg G (Prod.ext (Subsingleton.elim _ _) rfl))

omit [IsManifold (𝓡 n) ∞ N] in
/-- Integrability over the coordinates of configurations with no bulk points is that over the
coordinates of the points. -/
theorem integrableOn_configurationTarget_iff (c : Fin 0 → Empty) (e : Fin m → N)
    {G : ConfigurationVector n 0 m → ℂ} :
    IntegrableOn G (configurationTarget c e) ↔
      IntegrableOn (fun z => G (0, z)) {z : Fin m → EuclideanSpace ℝ (Fin n) |
        (∀ v, z v ∈ (extChartAt (𝓡 n) (e v)).target) ∧
          Injective fun v => (extChartAt (𝓡 n) (e v)).symm (z v)} := by
  rw [configurationTarget_eq_preimage_snd,
    ← measurePreserving_snd_configurationVector.integrableOn_comp_preimage
      measurableEmbedding_snd_configurationVector]
  exact integrable_congr (Filter.Eventually.of_forall fun u =>
    congrArg G (Prod.ext (Subsingleton.elim _ _) rfl))

/-- If a product of functions of two variables is integrable, the first factor is, unless the second
one vanishes almost everywhere. -/
theorem integrable_of_mul_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X → ℂ} {g : Y → ℂ}
    (h : Integrable (fun z : X × Y => f z.1 * g z.2) (μ.prod ν)) (hg : ¬g =ᵐ[ν] 0) :
    Integrable f μ := by
  obtain ⟨y, hy, hfy⟩ := ((Filter.not_eventually.1 hg).and_eventually h.prod_left_ae).exists
  exact (integrable_mul_const_iff (Ne.isUnit hy) f).1 hfy

variable [T2Space N] [CompactSpace N]

/-- **The integral of a form which factors over two blocks of points** is the product of the
integrals over the blocks. -/
theorem configurationIntegral_block (hn : 1 ≤ n) (oN : Manifold.Orientation (𝓡 n) N)
    (σ : Fin a ⊕ Fin b ≃ Fin m) (s : ℂ)
    {F : (Fin 0 → Empty) → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    {F₁ : (Fin 0 → Empty) → (Fin a → N) →
      (Fin (0 * (n + 1) + a * n) → ConfigurationVector n 0 a) → ℂ}
    {F₂ : (Fin 0 → Empty) → (Fin b → N) →
      (Fin (0 * (n + 1) + b * n) → ConfigurationVector n 0 b) → ℂ}
    (hF : IsTopForm F) (hF₁ : IsTopForm F₁) (hF₂ : IsTopForm F₂)
    (h : ∀ (c x : Fin 0 → Empty) (e y : Fin m → N),
      F x y (configurationFrame (n := n) c x e y) = s *
        (F₁ x (fun v => y (σ (Sum.inl v)))
            (configurationFrame (n := n) c x (fun v => e (σ (Sum.inl v))) fun v => y (σ (Sum.inl v))) *
          F₂ x (fun v => y (σ (Sum.inr v)))
            (configurationFrame (n := n) c x (fun v => e (σ (Sum.inr v))) fun v => y (σ (Sum.inr v))))) :
    configurationIntegral (emptyOrientation n) oN F =
      s * (configurationIntegral (emptyOrientation n) oN F₁ *
        configurationIntegral (emptyOrientation n) oN F₂) := by
  classical
  have hfin : {y : N | ((Manifold.chartPartition (𝓡 n) N).1 y : N → ℝ).support.Nonempty}.Finite :=
    (Manifold.chartPartition (𝓡 n) N).1.locallyFinite.finite_nonempty_of_compact
  -- the coordinates of distinct points, the coefficient and the integral in a product of charts
  let T : ∀ {k : ℕ}, (Fin k → N) → Set (Fin k → EuclideanSpace ℝ (Fin n)) := fun e =>
    {z | (∀ v, z v ∈ (extChartAt (𝓡 n) (e v)).target) ∧
      Injective fun v => (extChartAt (𝓡 n) (e v)).symm (z v)}
  let f : ∀ {k : ℕ}, ((Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ) → (Fin k → N) →
        (Fin k → EuclideanSpace ℝ (Fin n)) → ℂ := fun G e z =>
    configurationIntegrand (emptyOrientation n) oN G Fin.elim0 e (0, z)
  let I : ∀ {k : ℕ}, ((Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ) → ℂ := fun {k} G =>
    ∑ e ∈ Fintype.piFinset fun _ : Fin k => hfin.toFinset, ∫ z in T e, f G e z
  have hI : ∀ {k : ℕ} {G : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ},
      IsConfigurationIntegrable (emptyOrientation n) oN G →
        configurationIntegral (emptyOrientation n) oN G = I G := by
    intro k G hG
    rw [Supplements.configurationIntegral_eq_finsum hG,
      ← finsum_comp_equiv (Equiv.uniqueProd (Fin k → N) (Fin 0 → Empty)).symm]
    simp only [setIntegral_configurationTarget]
    refine finsum_eq_finsetSum_of_support_subset _ fun e he => ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro v
    rw [Set.Finite.mem_toFinset]
    by_contra hv
    refine he ?_
    have h0 : ∀ z, (Manifold.chartPartition (𝓡 n) N).1 (e v) z = 0 := fun z => by
      by_contra hz
      exact hv ⟨z, hz⟩
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
    simp only [configurationIntegrand, Equiv.uniqueProd_symm_apply]
    rw [Finset.prod_eq_zero (f := fun w => (Manifold.chartPartition (𝓡 n) N).1 (e w) _)
      (Finset.mem_univ v) (h0 _)]
    simp
  have hint : ∀ {k : ℕ} {G : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ}, IsTopForm G →
      (IsConfigurationIntegrable (emptyOrientation n) oN G ↔ ∀ e, IntegrableOn (f G e) (T e)) :=
    fun {k G} hG => ⟨fun h e => (integrableOn_configurationTarget_iff Fin.elim0 e).1 (h.2 _ _),
      fun h => ⟨hG.isConfigurationForm, fun c e => by
        rw [Subsingleton.elim c Fin.elim0]
        exact (integrableOn_configurationTarget_iff _ e).2 (h e)⟩⟩
  -- the coordinates of the blocks
  let el : (Fin m → N) → Fin a → N := fun e v => e (σ (Sum.inl v))
  let er : (Fin m → N) → Fin b → N := fun e v => e (σ (Sum.inr v))
  let Ψ : (Fin m → EuclideanSpace ℝ (Fin n)) ≃ᵐ
      (Fin a → EuclideanSpace ℝ (Fin n)) × (Fin b → EuclideanSpace ℝ (Fin n)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => EuclideanSpace ℝ (Fin n)) σ).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => EuclideanSpace ℝ (Fin n))
  have hΨ : MeasurePreserving Ψ volume volume :=
    ((volume_measurePreserving_piCongrLeft (fun _ => EuclideanSpace ℝ (Fin n)) σ).symm _).trans
      (volume_measurePreserving_sumPiEquivProdPi fun _ : Fin a ⊕ Fin b =>
        EuclideanSpace ℝ (Fin n))
  have hΨ_apply : ∀ z, Ψ z = (fun v => z (σ (Sum.inl v)), fun v => z (σ (Sum.inr v))) :=
    fun _ => rfl
  have hset : ∀ e, T e =ᵐ[volume] Ψ ⁻¹' (T (el e) ×ˢ T (er e)) := by
    refine fun e => ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (fun z hz => hz.2 ?_) measure_empty
      rw [mem_preimage, hΨ_apply]
      exact ⟨⟨fun v => hz.1.1 _, fun v w hvw =>
          Sum.inl_injective (σ.injective (hz.1.2 hvw))⟩,
        ⟨fun v => hz.1.1 _, fun v w hvw => Sum.inr_injective (σ.injective (hz.1.2 hvw))⟩⟩
    · refine measure_mono_null (t := ⋃ p : Fin a × Fin b,
        {z : Fin m → EuclideanSpace ℝ (Fin n) |
          z (σ (Sum.inl p.1)) ∈ (extChartAt (𝓡 n) (e (σ (Sum.inl p.1)))).target ∧
          z (σ (Sum.inr p.2)) ∈ (extChartAt (𝓡 n) (e (σ (Sum.inr p.2)))).target ∧
          (extChartAt (𝓡 n) (e (σ (Sum.inl p.1)))).symm (z (σ (Sum.inl p.1))) =
            (extChartAt (𝓡 n) (e (σ (Sum.inr p.2)))).symm (z (σ (Sum.inr p.2)))}) ?_
        (measure_iUnion_null fun p => volume_meet_eq_zero hn e (by simp))
      rintro z ⟨⟨⟨h1, i1⟩, h2, i2⟩, hnz⟩
      by_contra hne
      refine hnz ⟨fun v => ?_, fun v w hvw => ?_⟩
      · obtain ⟨v | v, rfl⟩ := σ.surjective v
        exacts [h1 v, h2 v]
      · obtain ⟨v | v, rfl⟩ := σ.surjective v <;> obtain ⟨w | w, rfl⟩ := σ.surjective w
        · exact congrArg (fun i => σ (Sum.inl i)) (i1 hvw)
        · exact (hne (mem_iUnion.2 ⟨(v, w), h1 v, h2 w, hvw⟩)).elim
        · exact (hne (mem_iUnion.2 ⟨(w, v), h1 w, h2 v, hvw.symm⟩)).elim
        · exact congrArg (fun i => σ (Sum.inr i)) (i2 hvw)
  have hfF : ∀ e, f F e = (fun z => s * (f F₁ (el e) z.1 * f F₂ (er e) z.2)) ∘ Ψ := fun e =>
    funext fun z => by
      show f F e z = s * (f F₁ (el e) (fun v => z (σ (Sum.inl v))) *
        f F₂ (er e) fun v => z (σ (Sum.inr v)))
      simp only [f, configurationIntegrand, configurationSign, h, el, er, ← σ.prod_comp,
        Fintype.prod_sum_type, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      push_cast
      ring
  have hprod : ∀ e, IntegrableOn (f F e) (T e) ↔ Integrable (fun z => s * (f F₁ (el e) z.1 *
      f F₂ (er e) z.2)) ((volume.restrict (T (el e))).prod (volume.restrict (T (er e)))) := by
    intro e
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, integrableOn_congr_set_ae (hset e), hfF]
    exact hΨ.integrableOn_comp_preimage Ψ.measurableEmbedding
  have hsum : I F = s * (I F₁ * I F₂) := by
    simp only [I]
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
    refine Finset.sum_equiv ((Equiv.arrowCongr σ.symm (Equiv.refl N)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)) (fun e => ?_) fun e _ => ?_
    · simp only [Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨fun he => ⟨fun v => he _, fun v => he _⟩, fun he v => ?_⟩
      obtain ⟨v | v, rfl⟩ := σ.surjective v
      exacts [he.1 v, he.2 v]
    · rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod, ← integral_const_mul,
        ← hΨ.setIntegral_preimage_emb Ψ.measurableEmbedding, setIntegral_congr_set (hset e), hfF]
      rfl
  -- if both factors are integrable, so is the product
  by_cases h₁₂ : IsConfigurationIntegrable (emptyOrientation n) oN F₁ ∧
    IsConfigurationIntegrable (emptyOrientation n) oN F₂
  · rw [hI h₁₂.1, hI h₁₂.2, hI ((hint hF).2 fun e => (hprod e).2 ((((hint hF₁).1 h₁₂.1
      (el e)).mul_prod ((hint hF₂).1 h₁₂.2 (er e))).const_mul s)), hsum]
  -- otherwise both sides are zero
  have hzero : configurationIntegral (emptyOrientation n) oN F₁ *
      configurationIntegral (emptyOrientation n) oN F₂ = 0 := by
    rcases not_and_or.1 h₁₂ with h' | h'
    · rw [configurationIntegral, if_neg h', zero_mul]
    · rw [configurationIntegral.eq_def (F := F₂), if_neg h', mul_zero]
  rw [hzero, mul_zero]
  by_cases hF' : IsConfigurationIntegrable (emptyOrientation n) oN F
  swap
  · exact if_neg hF'
  rw [hI hF', hsum]
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mul _
  have hfg : ∀ e₁ e₂, Integrable (fun z => f F₁ e₁ z.1 * f F₂ e₂ z.2)
      ((volume.restrict (T e₁)).prod (volume.restrict (T e₂))) := fun e₁ e₂ => by
    have h' := (integrable_const_mul_iff hs.isUnit _).1
      ((hprod (Sum.elim e₁ e₂ ∘ σ.symm)).1 ((hint hF).1 hF' _))
    simpa only [el, er, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr] using h'
  refine mul_eq_zero_of_right s ?_
  rcases not_and_or.1 h₁₂ with h' | h'
  · obtain ⟨e₁, he₁⟩ := not_forall.1 ((hint hF₁).not.1 h')
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e₂ _ => ?_)
    exact integral_eq_zero_of_ae (not_not.1 fun h0 => he₁ (integrable_of_mul_prod (hfg e₁ e₂) h0))
  · obtain ⟨e₂, he₂⟩ := not_forall.1 ((hint hF₂).not.1 h')
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun e₁ _ => ?_) _
    refine integral_eq_zero_of_ae (not_not.1 fun h0 => he₂ (integrable_of_mul_prod ?_ h0))
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, mul_comm] using (hfg e₁ e₂).swap

end QuantisationTheory.BVBFV

end

/-
Configuration integrals of products over two groups of points of one manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FirstPointIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitVector
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BulkCharts

/-!
# Two groups of points of one manifold

A form of top degree which at distinct interior points is a product of forms at two groups of points
has as integral the product of the integrals, up to the sign of the numbering: the configurations
where points of the two groups meet are negligible. Where the boundary has dimension zero its points
do meet, and the second group consists of bulk points alone.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.configurationIntegral_twoGroups`: **the product.**
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n K₁ K₂ K m₁ m₂ m : ℕ} {P : PolarisedManifold n}
  (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K) (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m)

/-- The differential of a product of charts on joined coordinates is that of the groups. -/
theorem chartTangent_splitVector {c₁ : Fin K₁ → P.M} {c₂ : Fin K₂ → P.M} {e₁ : Fin m₁ → P.N}
    {e₂ : Fin m₂ → P.N} (z q : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) :
    chartTangent (splitFamily σ c₁ c₂) (splitFamily ρ e₁ e₂) (splitVector n σ ρ z)
        (splitVector n σ ρ q) =
      splitVector n σ ρ (chartTangent c₁ e₁ z.1 q.1, chartTangent c₂ e₂ z.2 q.2) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · obtain ⟨j | j, rfl⟩ := σ.surjective v <;>
      simp [chartTangent, splitVector_apply, splitFamily, configurationBulkPoint]
  · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;>
      simp [chartTangent, splitVector_apply, splitFamily, configurationBoundaryPoint]

/-- The points with joined coordinates are the joined points. -/
theorem points_splitVector {c₁ : Fin K₁ → P.M} {c₂ : Fin K₂ → P.M} {e₁ : Fin m₁ → P.N}
    {e₂ : Fin m₂ → P.N} (z : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) :
    configurationBulkPoint (splitFamily σ c₁ c₂) (splitVector n σ ρ z) =
        splitFamily σ (configurationBulkPoint c₁ z.1) (configurationBulkPoint c₂ z.2) ∧
      configurationBoundaryPoint (splitFamily ρ e₁ e₂) (splitVector n σ ρ z) =
        splitFamily ρ (configurationBoundaryPoint e₁ z.1) (configurationBoundaryPoint e₂ z.2) := by
  constructor <;> funext v
  · obtain ⟨j | j, rfl⟩ := σ.surjective v <;>
      simp [configurationBulkPoint, splitVector_apply, splitFamily]
  · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;>
      simp [configurationBoundaryPoint, splitVector_apply, splitFamily]

variable {F : (Fin K → P.M) → (Fin m → P.N) →
    (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}
  {F₁ : (Fin K₁ → P.M) → (Fin m₁ → P.N) →
    (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) → ℂ}
  {F₂ : (Fin K₂ → P.M) → (Fin m₂ → P.N) →
    (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ}

/-- The weighted coefficient of a product on joined coordinates of distinct interior points. -/
theorem configurationIntegrand_splitVector (hF : IsTopForm F) (s : ℂ)
    (hfac : ∀ x₁ x₂ y₁ y₂, Injective (splitFamily σ x₁ x₂) → Injective y₁ →
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (splitFamily σ x₁ x₂ v)) → ∀ w₁ w₂,
        F (splitFamily σ x₁ x₂) (splitFamily ρ y₁ y₂)
            (splitVector n σ ρ ∘ pairedFrame n σ ρ w₁ w₂) =
          s * (F₁ x₁ y₁ w₁ * F₂ x₂ y₂ w₂))
    {c₁ : Fin K₁ → P.M} {c₂ : Fin K₂ → P.M} {e₁ : Fin m₁ → P.N} {e₂ : Fin m₂ → P.N}
    {z : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂}
    (hb : Injective (configurationBulkPoint (splitFamily σ c₁ c₂) (splitVector n σ ρ z)))
    (hd : Injective (configurationBoundaryPoint e₁ z.1))
    (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint
      (configurationBulkPoint (splitFamily σ c₁ c₂) (splitVector n σ ρ z) v)) :
    configurationIntegrand P.orientation P.boundaryOrientation F (splitFamily σ c₁ c₂)
        (splitFamily ρ e₁ e₂) (splitVector n σ ρ z) =
      (splitSign n σ ρ : ℂ) * s *
        (configurationIntegrand P.orientation P.boundaryOrientation F₁ c₁ e₁ z.1 *
          configurationIntegrand P.orientation P.boundaryOrientation F₂ c₂ e₂ z.2) := by
  obtain ⟨hpb, hpd⟩ := points_splitVector (e₁ := e₁) (e₂ := e₂) σ ρ (c₁ := c₁) (c₂ := c₂) z
  rw [hpb] at hb hint
  set c := splitFamily σ c₁ c₂
  set e := splitFamily ρ e₁ e₂
  set u := splitVector n σ ρ z
  set x₁ := configurationBulkPoint c₁ z.1
  set y₁ := configurationBoundaryPoint e₁ z.1
  set x₂ := configurationBulkPoint c₂ z.2
  set y₂ := configurationBoundaryPoint e₂ z.2
  have hframe : ∀ {k' m' : ℕ} (c' : Fin k' → P.M) (e' : Fin m' → P.N) u',
      configurationFrame (n := n) c' (configurationBulkPoint c' u') e'
          (configurationBoundaryPoint e' u') =
        ⇑(chartTangent c' e' u') ∘ ⇑(configurationBasis n k' m') := fun c' e' u' => funext fun i =>
    (configurationFrame_eq_chartTangent c' e' u' i).trans
      (congrArg (chartTangent c' e' u') (configurationBasis_apply i).symm)
  have hval : F (splitFamily σ x₁ x₂) (splitFamily ρ y₁ y₂)
      (⇑(chartTangent c e u) ∘ ⇑(configurationBasis n K m)) = (splitSign n σ ρ : ℂ) *
        (s * (F₁ x₁ y₁ (configurationFrame c₁ x₁ e₁ y₁) *
          F₂ x₂ y₂ (configurationFrame c₂ x₂ e₂ y₂))) := by
    obtain ⟨Ω, hΩ⟩ := hF (splitFamily σ x₁ x₂) (splitFamily ρ y₁ y₂)
    have halt := alternatingMap_configurationBasis_eq σ ρ
      (Ω.compLinearMap (chartTangent c e u).toLinearMap)
    simp only [AlternatingMap.compLinearMap_apply] at halt
    rw [hΩ, ← hfac x₁ x₂ y₁ y₂ hb hd hint, hΩ, hframe, hframe]
    refine halt.trans ((Complex.real_smul).trans (congrArg (_ * Ω ·) (funext fun i => ?_)))
    simp only [comp_apply, ContinuousLinearMap.coe_coe, c, e, u, chartTangent_splitVector]
    refine congrArg (splitVector n σ ρ) ?_
    obtain ⟨j, rfl⟩ := (finCongr (splitVector_dimension n σ ρ)).symm.surjective i
    induction j using Fin.addCases <;> simp [pairedFrame]
  have hweight : partitionWeight (n := n) (c, e) (splitFamily σ x₁ x₂) (splitFamily ρ y₁ y₂) =
      partitionWeight (n := n) (c₁, e₁) x₁ y₁ * partitionWeight (n := n) (c₂, e₂) x₂ y₂ := by
    simp only [partitionWeight]
    rw [← σ.prod_comp, ← ρ.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [c, e, splitFamily_inl, splitFamily_inr]
    ring
  have hsign : configurationSign P.orientation P.boundaryOrientation c (splitFamily σ x₁ x₂) e
        (splitFamily ρ y₁ y₂) =
      configurationSign P.orientation P.boundaryOrientation c₁ x₁ e₁ y₁ *
        configurationSign P.orientation P.boundaryOrientation c₂ x₂ e₂ y₂ := by
    let fM : P.M → P.M → ℝ := fun c' x' => Manifold.frameSign (P.orientation.toFun x') fun a =>
      tangentCoordChange (𝓡∂ (n + 1)) c' x' x'
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
    let fN : P.N → P.N → ℝ := fun e' y' =>
      Manifold.frameSign (P.boundaryOrientation.toFun y') fun a =>
        tangentCoordChange (𝓡 n) e' y' y'
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
    show (∏ v, fM (c v) (splitFamily σ x₁ x₂ v)) * (∏ v, fN (e v) (splitFamily ρ y₁ y₂ v)) =
      (∏ v, fM (c₁ v) (x₁ v)) * (∏ v, fN (e₁ v) (y₁ v)) *
        ((∏ v, fM (c₂ v) (x₂ v)) * ∏ v, fN (e₂ v) (y₂ v))
    rw [← σ.prod_comp, ← ρ.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [c, e, splitFamily_inl, splitFamily_inr]
    ring
  have hu : configurationIntegrand P.orientation P.boundaryOrientation F c e u =
      ((partitionWeight (n := n) (c, e) (configurationBulkPoint c u)
          (configurationBoundaryPoint e u) * configurationSign P.orientation P.boundaryOrientation c
            (configurationBulkPoint c u) e (configurationBoundaryPoint e u) : ℝ) : ℂ) *
        F (configurationBulkPoint c u) (configurationBoundaryPoint e u)
          (configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u)) :=
    rfl
  rw [hu, hframe, hpb, hpd, hweight, hsign, hval]
  show _ = _ * ((((partitionWeight (n := n) (c₁, e₁) x₁ y₁ *
      configurationSign P.orientation P.boundaryOrientation c₁ x₁ e₁ y₁ : ℝ) : ℂ) *
        F₁ x₁ y₁ (configurationFrame c₁ x₁ e₁ y₁)) *
      (((partitionWeight (n := n) (c₂, e₂) x₂ y₂ *
        configurationSign P.orientation P.boundaryOrientation c₂ x₂ e₂ y₂ : ℝ) : ℂ) *
        F₂ x₂ y₂ (configurationFrame c₂ x₂ e₂ y₂)))
  push_cast
  ring

/-- **The integral of a product over two groups of points**: the product of the integrals, with
the sign of the numbering. -/
theorem configurationIntegral_twoGroups (hm : n ≠ 0 ∨ IsEmpty (Fin m₂)) (hF : IsTopForm F) (s : ℂ)
    (hi₁ : IsConfigurationIntegrable P.orientation P.boundaryOrientation F₁)
    (hi₂ : IsConfigurationIntegrable P.orientation P.boundaryOrientation F₂)
    (hfac : ∀ x₁ x₂ y₁ y₂, Injective (splitFamily σ x₁ x₂) → Injective y₁ →
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (splitFamily σ x₁ x₂ v)) → ∀ w₁ w₂,
        F (splitFamily σ x₁ x₂) (splitFamily ρ y₁ y₂)
            (splitVector n σ ρ ∘ pairedFrame n σ ρ w₁ w₂) =
          s * (F₁ x₁ y₁ w₁ * F₂ x₂ y₂ w₂)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation F ∧
      configurationIntegral P.orientation P.boundaryOrientation F = (splitSign n σ ρ : ℂ) * s *
        (configurationIntegral P.orientation P.boundaryOrientation F₁ *
          configurationIntegral P.orientation P.boundaryOrientation F₂) := by
  classical
  have hσ : ∀ p q : ℕ, SigmaFinite (volume : Measure (ConfigurationVector n p q)) := fun p q =>
    have := isAddHaarMeasure_volume_configurationVector (n := n) (k := p) (m := q)
    inferInstance
  have := hσ K₁ m₁
  have := hσ K₂ m₂
  let charts : ((Fin K₁ → P.M) × (Fin m₁ → P.N)) × ((Fin K₂ → P.M) × (Fin m₂ → P.N)) ≃
      (Fin K → P.M) × (Fin m → P.N) :=
    { toFun := fun a => (splitFamily σ a.1.1 a.2.1, splitFamily ρ a.1.2 a.2.2)
      invFun := fun b => ((fun j => b.1 (σ (Sum.inl j)), fun j => b.2 (ρ (Sum.inl j))),
        (fun j => b.1 (σ (Sum.inr j)), fun j => b.2 (ρ (Sum.inr j))))
      left_inv := fun a => by simp [splitFamily]
      right_inv := fun b => Prod.ext
        (funext fun v => by obtain ⟨j | j, rfl⟩ := σ.surjective v <;> simp [splitFamily])
        (funext fun v => by obtain ⟨j | j, rfl⟩ := ρ.surjective v <;> simp [splitFamily]) }
  set I := configurationIntegrand P.orientation P.boundaryOrientation F
  set I₁ := configurationIntegrand P.orientation P.boundaryOrientation F₁
  set I₂ := configurationIntegrand P.orientation P.boundaryOrientation F₂
  have hmp := measurePreserving_splitVector (n := n) σ ρ
  have hme := measurableEmbedding_splitVector (n := n) σ ρ
  have hterm : ∀ a : ((Fin K₁ → P.M) × (Fin m₁ → P.N)) × ((Fin K₂ → P.M) × (Fin m₂ → P.N)),
      IntegrableOn (I (charts a).1 (charts a).2)
          (configurationTarget (charts a).1 (charts a).2) ∧
        ∫ u in configurationTarget (charts a).1 (charts a).2, I (charts a).1 (charts a).2 u =
          (splitSign n σ ρ : ℂ) * s * ((∫ u in configurationTarget a.1.1 a.1.2, I₁ a.1.1 a.1.2 u) *
            ∫ u in configurationTarget a.2.1 a.2.2, I₂ a.2.1 a.2.2 u) := by
    rintro ⟨⟨c₁, e₁⟩, ⟨c₂, e₂⟩⟩
    show IntegrableOn (I (splitFamily σ c₁ c₂) (splitFamily ρ e₁ e₂))
        (configurationTarget (splitFamily σ c₁ c₂) (splitFamily ρ e₁ e₂)) ∧
      ∫ u in configurationTarget (splitFamily σ c₁ c₂) (splitFamily ρ e₁ e₂),
        I (splitFamily σ c₁ c₂) (splitFamily ρ e₁ e₂) u = _
    set c := splitFamily σ c₁ c₂ with hc
    set e := splitFamily ρ e₁ e₂ with he
    set T := configurationTarget (n := n) c₁ e₁ ×ˢ configurationTarget (n := n) c₂ e₂
    have hTm : MeasurableSet T := measurableSet_target.prod measurableSet_target
    have hgen := hmp.quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Fin K → _)))
        (ν := (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n))))).ae (ae_injective_interior c))
    have hbox : ∀ z ∈ T, (splitVector n σ ρ z).1 ∈ bulkTarget c := fun z hz v _ => by
      obtain ⟨j | j, rfl⟩ := σ.surjective v <;>
        simp only [c, splitVector_apply, splitFamily_inl, splitFamily_inr]
      exacts [hz.1.1 j, hz.2.1 j]
    have hboxd : ∀ z ∈ T, ∀ v, (splitVector n σ ρ z).2 v ∈ (extChartAt (𝓡 n) (e v)).target :=
      fun z hz v => by
        obtain ⟨j | j, rfl⟩ := ρ.surjective v <;>
          simp only [e, splitVector_apply, splitFamily_inl, splitFamily_inr]
        exacts [hz.1.2.1 j, hz.2.2.1 j]
    have hgend : ∀ᵐ z ∂(volume.prod volume), z ∈ T →
        Injective (configurationBoundaryPoint e (splitVector n σ ρ z)) := by
      rcases hm with hn | _
      · filter_upwards [hmp.quasiMeasurePreserving.ae (ae_injective_boundaryPoint c e)] with z h hz
        exact h hn ⟨fun v => hbox z hz v trivial, hboxd z hz⟩
      · refine Eventually.of_forall fun z hz => ?_
        rw [(points_splitVector (e₁ := e₁) (e₂ := e₂) σ ρ (c₁ := c₁) (c₂ := c₂) z).2]
        intro v w hvw
        obtain ⟨i | i, rfl⟩ := ρ.surjective v
        · obtain ⟨j | j, rfl⟩ := ρ.surjective w
          · simp only [splitFamily_inl] at hvw
            rw [hz.1.2.2.2 hvw]
          · exact isEmptyElim j
        · exact isEmptyElim i
    have hset : splitVector n σ ρ ⁻¹' configurationTarget c e =ᵐ[volume.prod volume] T := by
      filter_upwards [hgen, hgend] with z hz hzd
      obtain ⟨hpb, hpd⟩ := points_splitVector (e₁ := e₁) (e₂ := e₂) σ ρ (c₁ := c₁) (c₂ := c₂) z
      refine propext ⟨fun h => ?_, fun h =>
        ⟨fun v => hbox z h v trivial, hboxd z h, (hz (hbox z h)).1, hzd h⟩⟩
      have hb : Injective (splitFamily σ (configurationBulkPoint c₁ z.1)
        (configurationBulkPoint c₂ z.2)) := hpb ▸ h.2.2.1
      have hd : Injective (splitFamily ρ (configurationBoundaryPoint e₁ z.1)
        (configurationBoundaryPoint e₂ z.2)) := hpd ▸ h.2.2.2
      refine ⟨⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, fun i j hij => ?_⟩,
        ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, fun i j hij => ?_⟩⟩
      · simpa [c, splitVector_apply, splitFamily] using h.1 (σ (Sum.inl j))
      · simpa [e, splitVector_apply, splitFamily] using h.2.1 (ρ (Sum.inl j))
      · exact Sum.inl_injective (σ.injective (hb (by simp only [splitFamily_inl]; exact hij)))
      · exact Sum.inl_injective (ρ.injective (hd (by simp only [splitFamily_inl]; exact hij)))
      · simpa [c, splitVector_apply, splitFamily] using h.1 (σ (Sum.inr j))
      · simpa [e, splitVector_apply, splitFamily] using h.2.1 (ρ (Sum.inr j))
      · exact Sum.inr_injective (σ.injective (hb (by simp only [splitFamily_inr]; exact hij)))
      · exact Sum.inr_injective (ρ.injective (hd (by simp only [splitFamily_inr]; exact hij)))
    have heq : (fun z => I c e (splitVector n σ ρ z)) =ᵐ[(volume.prod volume).restrict T]
        fun z => (splitSign n σ ρ : ℂ) * s * (I₁ c₁ e₁ z.1 * I₂ c₂ e₂ z.2) := by
      filter_upwards [ae_restrict_of_ae hgen, ae_restrict_mem hTm] with z hz hzT
      exact configurationIntegrand_splitVector σ ρ hF s hfac (hz (hbox z hzT)).1
        hzT.1.2.2.2 (hz (hbox z hzT)).2
    refine ⟨?_, ?_⟩
    · rw [← hmp.integrableOn_comp_preimage hme]
      refine IntegrableOn.congr_set_ae ?_ hset
      refine Integrable.congr ?_ heq.symm
      refine Integrable.const_mul ?_ _
      rw [← Measure.prod_restrict]
      exact Integrable.mul_prod (hi₁.2 c₁ e₁) (hi₂.2 c₂ e₂)
    · rw [← hmp.setIntegral_preimage_emb hme, setIntegral_congr_set hset,
        integral_congr_ae heq, integral_const_mul, setIntegral_prod_mul]
  have hint : IsConfigurationIntegrable P.orientation P.boundaryOrientation F := by
    refine ⟨fun x y _ _ _ => ?_, fun c e => ?_⟩
    · obtain ⟨Ω, hΩ⟩ := hF x y
      exact ⟨Ω, fun w => by rw [hΩ]⟩
    · simpa using (hterm (charts.symm (c, e))).1
  refine ⟨hint, ?_⟩
  obtain ⟨S₁, hS₁⟩ := exists_finset_configurationIntegral (n := n) (o := K₁) (m := m₁)
    P.orientation P.boundaryOrientation
  obtain ⟨S₂, hS₂⟩ := exists_finset_configurationIntegral (n := n) (o := K₂) (m := m₂)
    P.orientation P.boundaryOrientation
  obtain ⟨h₁, hsum₁⟩ : (∀ ce ∉ S₁, ∀ u, I₁ ce.1 ce.2 u = 0) ∧
      configurationIntegral P.orientation P.boundaryOrientation F₁ =
        ∑ ce ∈ S₁, ∫ u in configurationTarget ce.1 ce.2, I₁ ce.1 ce.2 u := by
    first
      | exact hS₁ F₁ hi₁
      | exact ⟨(hS₁ F₁).1, (hS₁ F₁).2 hi₁⟩
      | exact hS₁ F₁
  obtain ⟨h₂, hsum₂⟩ : (∀ ce ∉ S₂, ∀ u, I₂ ce.1 ce.2 u = 0) ∧
      configurationIntegral P.orientation P.boundaryOrientation F₂ =
        ∑ ce ∈ S₂, ∫ u in configurationTarget ce.1 ce.2, I₂ ce.1 ce.2 u := by
    first
      | exact hS₂ F₂ hi₂
      | exact ⟨(hS₂ F₂).1, (hS₂ F₂).2 hi₂⟩
      | exact hS₂ F₂
  rw [hsum₁, hsum₂, Finset.sum_mul_sum, Finset.mul_sum, configurationIntegral, if_pos hint]
  refine (finsum_comp_equiv charts).symm.trans ?_
  rw [finsum_congr (fun a => (hterm a).2),
    finsum_eq_sum_of_support_subset _ (s := S₁ ×ˢ S₂) fun a ha => ?_, Finset.sum_product]
  · exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  · rw [Finset.coe_product]
    refine ⟨by_contra fun h => ha ?_, by_contra fun h => ha ?_⟩
    · show _ * _ * ((∫ u in _, I₁ a.1.1 a.1.2 u) * _) = 0
      rw [setIntegral_eq_zero_of_forall_eq_zero fun u _ => h₁ a.1 h u, zero_mul, mul_zero]
    · show _ * _ * (_ * ∫ u in _, I₂ a.2.1 a.2.2 u) = 0
      rw [setIntegral_eq_zero_of_forall_eq_zero fun u _ => h₂ a.2 h u, mul_zero, mul_zero]

end QuantisationTheory.BVBFV.ClusterLimit

end

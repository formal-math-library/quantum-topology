/-
The integral over a first point in the bulk and the other points of a configuration.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FirstPointIntegral

/-!
# The first bulk point of a configuration

An integrable form which at distinct interior points is a product of an integrable one at the first
bulk point and an integrable one at the other points integrates to the product of the integrals.
The configurations where the first point meets another one are negligible in every dimension, the
bulk having positive dimension.

## Main definitions

* `QuantisationTheory.BVBFV.firstBulkSplit`: the coordinates of the first bulk point and the others.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_firstBulk`: **the product.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n o m : ℕ}

/-- The coordinates of the first bulk point and those of the other points. -/
def firstBulkSplit (n o m : ℕ) :
    ConfigurationVector n (o + 1) m ≃ᵐ
      EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n o m :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => EuclideanSpace ℝ (Fin (n + 1))) 0).prodCongr
    (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc

/-- The parts of a configuration. -/
theorem firstBulkSplit_apply (u : ConfigurationVector n (o + 1) m) :
    firstBulkSplit n o m u = (u.1 0, (Fin.tail u.1, u.2)) :=
  Prod.ext rfl (Prod.ext (Fin.removeNth_zero u.1) rfl)

/-- Taking off the first bulk point keeps the measure. -/
theorem measurePreserving_firstBulkSplit : MeasurePreserving (firstBulkSplit n o m) := by
  have hE : SigmaFinite (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
    have : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).IsAddHaarMeasure := inferInstance
    inferInstance
  have h1 := (volume_preserving_piFinSuccAbove
      (fun _ : Fin (o + 1) => EuclideanSpace ℝ (Fin (n + 1))) 0).prod
    (MeasurePreserving.id (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n))))
  have h2 := measurePreserving_prodAssoc
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (volume : Measure (Fin o → EuclideanSpace ℝ (Fin (n + 1))))
    (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n)))
  exact h2.comp h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- An integral over the coordinates of one bulk point. -/
theorem setIntegral_configurationTarget_one (c : Fin (0 + 1) → M) (e : Fin 0 → N)
    (g : ConfigurationVector n (0 + 1) 0 → ℂ) :
    ∫ u in configurationTarget c e, g u =
      ∫ z in (extChartAt (𝓡∂ (n + 1)) (c 0)).target, g (fun _ => z, 0) := by
  let π : ConfigurationVector n (0 + 1) 0 ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun u => u.1 0
      invFun := fun z => (fun _ => z, 0)
      left_inv := fun u => Prod.ext (funext fun i => congrArg u.1 (Subsingleton.elim (α := Fin 1) _ _))
        (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_pi_apply 0).comp measurable_fst
      measurable_invFun := (measurable_pi_lambda _ fun _ => measurable_id).prodMk measurable_const }
  have hπ : MeasurePreserving π volume volume := by
    have h1 : MeasurePreserving (Prod.fst : ConfigurationVector n (0 + 1) 0 → _)
        volume volume := by
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.volume_eq_prod, Measure.map_fst_prod]
      simp [volume_pi]
    exact (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (n + 1)))).comp h1
  have ht : configurationTarget c e = π ⁻¹' (extChartAt (𝓡∂ (n + 1)) (c 0)).target := by
    ext u
    exact ⟨fun hu => hu.1 0, fun hu => ⟨fun v => (Subsingleton.elim (α := Fin 1) 0 v) ▸ hu,
      fun v => v.elim0, fun v w _ => Subsingleton.elim (α := Fin 1) v w, injective_of_subsingleton _⟩⟩
  rw [ht, ← hπ.setIntegral_preimage_emb π.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
    congrArg g (π.symm_apply_apply u).symm)

/-- **The integral over the first bulk point and the others**: an integrable form which is at
distinct interior points a product of an integrable one at the first point and an integrable one at
the others integrates to the product. -/
theorem configurationIntegral_firstBulk (s : ℂ) (e₀ y₀ : Fin 0 → N)
    {F : (Fin (o + 1) → M) → (Fin m → N) →
      (Fin ((o + 1) * (n + 1) + m * n) → ConfigurationVector n (o + 1) m) → ℂ}
    {F₁ : (Fin (0 + 1) → M) → (Fin 0 → N) →
      (Fin ((0 + 1) * (n + 1) + 0 * n) → ConfigurationVector n (0 + 1) 0) → ℂ}
    {F₂ : (Fin o → M) → (Fin m → N) →
      (Fin (o * (n + 1) + m * n) → ConfigurationVector n o m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) (hF₁ : IsConfigurationIntegrable oM oN F₁)
    (hF₂ : IsConfigurationIntegrable oM oN F₂)
    (h : ∀ c x e y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      F x y (configurationFrame (n := n) c x e y) = s *
        (F₁ (fun _ => x 0) y₀
            (configurationFrame (n := n) (fun _ => c 0) (fun _ => x 0) e₀ y₀) *
          F₂ (Fin.tail x) y (configurationFrame (n := n) (Fin.tail c) (Fin.tail x) e y))) :
    configurationIntegral oM oN F =
      s * (configurationIntegral oM oN F₁ * configurationIntegral oM oN F₂) := by
  classical
  obtain ⟨S₁, hS₁⟩ := exists_finset_configurationIntegral (n := n) (o := 0 + 1) (m := 0) oM oN
  obtain ⟨S₂, hS₂⟩ := exists_finset_configurationIntegral (n := n) (o := o) (m := m) oM oN
  obtain ⟨h₁, hsum₁⟩ := hS₁ F₁
  obtain ⟨h₂, hsum₂⟩ := hS₂ F₂
  let charts : ((Fin (0 + 1) → M) × (Fin 0 → N)) × ((Fin o → M) × (Fin m → N)) ≃
      (Fin (o + 1) → M) × (Fin m → N) :=
    { toFun := fun p => (Fin.cons (p.1.1 0) p.2.1, p.2.2)
      invFun := fun q => ((fun _ => q.1 0, e₀), (Fin.tail q.1, q.2))
      left_inv := fun p => Prod.ext (Prod.ext (funext fun i : Fin (0 + 1) => by
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
          rfl) (Subsingleton.elim _ _)) (Prod.ext (Fin.tail_cons (α := fun _ : Fin (o + 1) => M) (p.1.1 0) p.2.1) rfl)
      right_inv := fun q => Prod.ext (Fin.cons_self_tail (α := fun _ : Fin (o + 1) => M) q.1) rfl }
  let A := fun p : (Fin (0 + 1) → M) × (Fin 0 → N) =>
    ∫ u in configurationTarget p.1 p.2, configurationIntegrand oM oN F₁ p.1 p.2 u
  let B := fun p : (Fin o → M) × (Fin m → N) =>
    ∫ u in configurationTarget p.1 p.2, configurationIntegrand oM oN F₂ p.1 p.2 u
  have hσ : SigmaFinite (volume : Measure (ConfigurationVector n o m)) :=
    have := isAddHaarMeasure_volume_configurationVector (n := n) (k := o) (m := m)
    inferInstance
  have hterm : ∀ p, ∫ u in configurationTarget (charts p).1 (charts p).2,
      configurationIntegrand oM oN F (charts p).1 (charts p).2 u = s * (A p.1 * B p.2) := by
    rintro ⟨⟨c₁, e₁⟩, ⟨c, e⟩⟩
    obtain rfl : e₁ = e₀ := Subsingleton.elim _ _
    obtain ⟨cc, rfl, rfl⟩ : ∃ cc : Fin (o + 1) → M, c₁ = (fun _ => cc 0) ∧ c = Fin.tail cc :=
      ⟨Fin.cons (c₁ 0) c, funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        rfl, (Fin.tail_cons (α := fun _ : Fin (o + 1) => M) (c₁ 0) c).symm⟩
    rw [show charts ((fun _ => cc 0, e₁), (Fin.tail cc, e)) = (cc, e) from
      Prod.ext (Fin.cons_self_tail cc) rfl]
    dsimp only
    set Q := extChartAt (𝓡∂ (n + 1)) (cc 0)
    set T : Set (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n o m) :=
      Q.target ×ˢ configurationTarget (Fin.tail cc) e
    set U := configurationTarget (n := n) cc e
    have hsub : U ⊆ firstBulkSplit n o m ⁻¹' T := fun u hu => by
      rw [mem_preimage, firstBulkSplit_apply]
      exact ⟨hu.1 0, fun v => hu.1 v.succ, hu.2.1,
        fun v w hvw => Fin.succ_injective _ (hu.2.2.1 hvw), hu.2.2.2⟩
    have hTm : MeasurableSet T :=
      (Manifold.measurableSet_extChartAt_target _ _).prod measurableSet_target
    have hnull : volume (T \ (firstBulkSplit n o m).symm ⁻¹' U) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm
        (hTm.diff ((firstBulkSplit n o m).symm.measurable measurableSet_target))]
      refine (lintegral_congr fun v => ?_).trans lintegral_zero
      refine Set.Finite.measure_zero ((Set.finite_range fun w : Fin o =>
        Q ((extChartAt (𝓡∂ (n + 1)) (cc w.succ)).symm (v.1 w))).subset fun z hz => ?_) _
      obtain ⟨⟨hz₀, hv⟩, hU⟩ := hz
      by_contra hne
      refine hU ?_
      obtain ⟨u, hu⟩ := (firstBulkSplit n o m).surjective (z, v)
      rw [mem_preimage]
      show (firstBulkSplit n o m).symm (z, v) ∈ _
      rw [← hu, MeasurableEquiv.symm_apply_apply]
      rw [firstBulkSplit_apply, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      refine ⟨Fin.cases hz₀ hv.1, hv.2.1, ?_, hv.2.2.2⟩
      intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ b => exact (hne ⟨b, (congrArg Q hab.symm).trans (Q.right_inv hz₀)⟩).elim
      | succ a =>
        induction b using Fin.cases with
        | zero => exact (hne ⟨a, (congrArg Q hab).trans (Q.right_inv hz₀)⟩).elim
        | succ b => exact congrArg Fin.succ (hv.2.2.1 hab)
    have hset : U =ᵐ[volume] firstBulkSplit n o m ⁻¹' T := by
      refine ae_eq_set.2 ⟨measure_mono_null (fun u hu => hu.2 (hsub hu.1)) measure_empty, ?_⟩
      rw [← measurePreserving_firstBulkSplit.measure_preimage
        (hTm.diff ((firstBulkSplit n o m).symm.measurable measurableSet_target)).nullMeasurableSet]
        at hnull
      refine measure_mono_null (fun u hu => ?_) hnull
      exact ⟨hu.1, fun h' => hu.2 (by simpa using h')⟩
    have hheight : volume (⋃ v : Fin (o + 1),
        {u : ConfigurationVector n (o + 1) m | u.1 v 0 = 0}) = 0 :=
      measure_iUnion_null fun v => volume_height_eq_zero v
    calc ∫ u in U, configurationIntegrand oM oN F cc e u
        = ∫ u in U, s * (configurationIntegrand oM oN F₁ (fun _ => cc 0) e₁ (fun _ => u.1 0, 0) *
            configurationIntegrand oM oN F₂ (Fin.tail cc) e (Fin.tail u.1, u.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_target,
            ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hheight)] with u hu hu0
          have hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint
              ((extChartAt (𝓡∂ (n + 1)) (cc v)).symm (u.1 v)) :=
            fun v => by
            have hnn := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) _ (hu.1 v)
            rw [range_modelWithCornersEuclideanHalfSpace] at hnn
            exact isInteriorPoint_symm_of_pos (hu.1 v)
              (lt_of_le_of_ne hnn fun h0 => hu0 (mem_iUnion.2 ⟨v, h0.symm⟩))
          simp only [configurationIntegrand]
          rw [h _ _ _ _ hu.2.2.1 hu.2.2.2 hint]
          simp only [configurationSign, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty,
            mul_one, Fin.tail_def]
          rw [Subsingleton.elim (fun v : Fin 0 => (extChartAt (𝓡 n) (e₁ v)).symm
            ((0 : Fin 0 → EuclideanSpace ℝ (Fin n)) v)) y₀]
          push_cast
          ring
      _ = ∫ u in firstBulkSplit n o m ⁻¹' T,
            s * (configurationIntegrand oM oN F₁ (fun _ => cc 0) e₁ (fun _ => (firstBulkSplit n o m u).1, 0) *
              configurationIntegrand oM oN F₂ (Fin.tail cc) e (firstBulkSplit n o m u).2) := by
          rw [setIntegral_congr_set hset]
          simp only [firstBulkSplit_apply]
      _ = ∫ z in T, s * (configurationIntegrand oM oN F₁ (fun _ => cc 0) e₁ (fun _ => z.1, 0) *
            configurationIntegrand oM oN F₂ (Fin.tail cc) e z.2) := by
          exact measurePreserving_firstBulkSplit.setIntegral_preimage_emb
            (firstBulkSplit n o m).measurableEmbedding
            (fun z => s * (configurationIntegrand oM oN F₁ (fun _ => cc 0) e₁ (fun _ => z.1, 0) *
              configurationIntegrand oM oN F₂ (Fin.tail cc) e z.2)) T
      _ = s * (A (fun _ => cc 0, e₁) * B (Fin.tail cc, e)) := by
          simp only [integral_const_mul, A, B, setIntegral_configurationTarget_one]
          rw [Measure.volume_eq_prod]
          exact congrArg (s * ·) (setIntegral_prod_mul
            (fun z => configurationIntegrand oM oN F₁ (fun _ => cc 0) e₁ (fun _ => z, 0))
            (configurationIntegrand oM oN F₂ (Fin.tail cc) e) _ _)
  rw [configurationIntegral, if_pos hF, ← finsum_comp_equiv charts, finsum_congr hterm,
    finsum_eq_sum_of_support_subset _ (s := S₁ ×ˢ S₂), Finset.sum_product, hsum₁ hF₁, hsum₂ hF₂,
    Finset.sum_mul_sum, Finset.mul_sum]
  · simp only [A, B, Finset.mul_sum]
  · intro p hp
    by_contra hmem
    simp only [Finset.coe_product, mem_prod, SetLike.mem_coe, not_and_or] at hmem
    refine hp ?_
    dsimp only
    rcases hmem with hmem | hmem
    · rw [show A p.1 = 0 from setIntegral_eq_zero_of_forall_eq_zero fun u _ => h₁ _ hmem u]
      simp
    · rw [show B p.2 = 0 from setIntegral_eq_zero_of_forall_eq_zero fun u _ => h₂ _ hmem u]
      simp

end QuantisationTheory.BVBFV

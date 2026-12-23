/-
The product of the forms of two pieces at seam points is absolutely integrable.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.JointContraction
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceForm

/-!
# The forms of two pieces multiplied along the seam

The product of the fibre forms of regular factors of two pieces, each seeing some of the seam
points, and of smooth forms at seam points is absolutely integrable over tuples of distinct points
of the seam.  In a product of charts it is bounded by the iterated integral of the product of all
factors, which an integrable function dominates.

## Main definitions

* `QuantisationTheory.BVBFV.wedgePair`: a product as a bilinear map of two of its factors.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationIntegrable_jointFibre`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology ENNReal
open _root_.BVBFV (PolarisedManifold GaugeData PointFactor IsSmoothOnTwoPoints HomForm degreeSum
  wedgeValue PowerVector ConfigurationVector seamBasis configurationBasis configurationBulkPoint
  configurationBoundaryPoint configurationIntegrand configurationSign partitionWeight powerTangent
  IsConfigurationIntegrable)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k : ℕ}

/-- The value of a product on a fixed number of vectors is a form in these. -/
theorem exists_form_wedgeValue_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (l : List (HomForm V)) : ∃ Ω : V [⋀^Fin d]→L[ℝ] ℝ, ∀ w, wedgeValue l w = Ω w := by
  by_cases h : degreeSum l = d
  · subst h
    exact ⟨_root_.BVBFV.wedgeList l, fun w => by simp [_root_.BVBFV.wedgeValue]⟩
  · exact ⟨0, fun w => _root_.BVBFV.wedgeValue_of_degree_ne l h w⟩

/-- A product as a bilinear map of its last two factors. -/
def wedgePair (l : List (HomForm (PowerVector n k))) {N : ℕ} (w : Fin N → PowerVector n k)
    (D₁ D₂ : ℕ) : PowerVector n k [⋀^Fin D₁]→L[ℝ] ℝ →L[ℝ]
      PowerVector n k [⋀^Fin D₂]→L[ℝ] ℝ →L[ℝ] ℝ :=
  haveI := finiteDimensional_blockForms (n := n) (k := k) (D := D₁)
  haveI := finiteDimensional_blockForms (n := n) (k := k) (D := D₂)
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := PowerVector n k [⋀^Fin D₂]→L[ℝ] ℝ)
      (F' := ℝ)).toLinearMap.comp (LinearMap.mk₂ ℝ
        (fun a b => wedgeValue (l ++ [⟨D₁, a⟩, ⟨D₂, b⟩]) w)
        (fun a a' b => _root_.BVBFV.wedgeValue_add l [⟨D₂, b⟩] a a' w)
        (fun s a b => _root_.BVBFV.wedgeValue_smul l [⟨D₂, b⟩] s a w)
        (fun a b b' => by
          simp only [List.append_cons l ⟨D₁, a⟩ [⟨D₂, _⟩]]
          exact _root_.BVBFV.wedgeValue_add (l ++ [⟨D₁, a⟩]) [] b b' w)
        (fun s a b => by
          simp only [List.append_cons l ⟨D₁, a⟩ [⟨D₂, _⟩], smul_eq_mul]
          exact _root_.BVBFV.wedgeValue_smul (l ++ [⟨D₁, a⟩]) [] s b w)))

/-- The value of the bilinear map. -/
theorem wedgePair_apply (l : List (HomForm (PowerVector n k))) {N : ℕ} (w : Fin N → PowerVector n k)
    {D₁ D₂ : ℕ} (a : PowerVector n k [⋀^Fin D₁]→L[ℝ] ℝ) (b : PowerVector n k [⋀^Fin D₂]→L[ℝ] ℝ) :
    wedgePair l w D₁ D₂ a b = wedgeValue (l ++ [⟨D₁, a⟩, ⟨D₂, b⟩]) w :=
  rfl

section Weights

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)
  (e : Fin k → N)

/-- The weight of charts at seam points is continuous in coordinates. -/
theorem continuousOn_seamWeight :
    ContinuousOn (fun v : PowerVector n k =>
        seamWeight oN e fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
      {v | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target} := by
  have hpt : ∀ r, ContinuousOn (fun v : PowerVector n k => (extChartAt (𝓡 n) (e r)).symm (v r))
      {v | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target} := fun r =>
    (continuousOn_extChartAt_symm (e r)).comp (continuous_apply r).continuousOn fun v hv => hv r
  refine (continuousOn_finsetProd _ fun r _ =>
    ((Manifold.chartPartition (𝓡 n) N).1 (e r)).contMDiff.continuous.comp_continuousOn
      (hpt r)).mul (continuousOn_finsetProd _ fun r _ => ?_)
  have h := (_root_.BVBFV.continuousOn_frameSign_tangentCoordChange (𝓡 n) oN (e r)
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm))).comp (hpt r)
    fun v hv => (extChartAt (𝓡 n) (e r)).map_target (hv r)
  simpa [Function.comp_def] using h

/-- The weight is at most one. -/
theorem abs_seamWeight_le (y : Fin k → N) : |seamWeight oN e y| ≤ 1 := by
  rw [seamWeight, abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine mul_le_one₀ (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ => ?_)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ => (_root_.BVBFV.abs_frameSign _ _).le)
  rw [abs_of_nonneg (SmoothPartitionOfUnity.nonneg _ _ _)]
  exact SmoothPartitionOfUnity.le_one _ _ _

/-- Where the weight is not zero the coordinates lie in fixed compact sets. -/
theorem mem_of_seamWeight_ne_zero {v : PowerVector n k}
    (hv : ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target)
    (hw : seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ≠ 0) (r : Fin k) :
    v r ∈ extChartAt (𝓡 n) (e r) '' tsupport ((Manifold.chartPartition (𝓡 n) N).1 (e r)) :=
  ⟨_, subset_tsupport _ (Finset.prod_ne_zero_iff.1 (mul_ne_zero_iff.1 hw).1 r (Finset.mem_univ _)),
    (extChartAt (𝓡 n) (e r)).right_inv (hv r)⟩

end Weights

/-- The coordinates in fixed compact sets of the points of a piece. -/
def pieceBox {K m : ℕ} {P : PolarisedManifold n} (c : Fin K → P.M) (e' : Fin m → P.N) :
    Set (ConfigurationVector n K m) :=
  (univ.pi fun v => extChartAt (𝓡∂ (n + 1)) (c v) ''
      tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v))) ×ˢ
    univ.pi fun b => extChartAt (𝓡 n) (e' b) ''
      tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e' b))

/-- The box is compact and lies in the targets of the charts. -/
theorem isCompact_pieceBox {K m : ℕ} {P : PolarisedManifold n} (c : Fin K → P.M)
    (e' : Fin m → P.N) : IsCompact (pieceBox (n := n) c e') ∧
      ∀ u ∈ pieceBox (n := n) c e', (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
        ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e' b)).target := by
  have hM : ∀ v, tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v)) ⊆
      (extChartAt (𝓡∂ (n + 1)) (c v)).source := fun v => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).2 (c v)
  have hN : ∀ b, tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e' b)) ⊆
      (extChartAt (𝓡 n) (e' b)).source := fun b => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) P.N).2 (e' b)
  refine ⟨(isCompact_univ_pi fun v => (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (c v)).mono (hM v))).prod
    (isCompact_univ_pi fun b => (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e' b)).mono (hN b))), fun u hu => ⟨fun v => ?_, fun b => ?_⟩⟩
  · exact ((extChartAt (𝓡∂ (n + 1)) (c v)).mapsTo.mono_left (hM v)).image_subset
      (hu.1 v (mem_univ _))
  · exact ((extChartAt (𝓡 n) (e' b)).mapsTo.mono_left (hN b)).image_subset (hu.2 b (mem_univ _))

/-- Where the weight of a piece is not zero the coordinates lie in the box. -/
theorem mem_pieceBox_of_ne_zero {K m : ℕ} {P : PolarisedManifold n} {c : Fin K → P.M}
    {e' : Fin m → P.N} {u : ConfigurationVector n K m}
    (hc : ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target)
    (he : ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e' b)).target) (hw : pieceWeight c e' u ≠ 0) :
    u ∈ pieceBox (n := n) c e' := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hw).1
  exact ⟨fun v _ => ⟨_, subset_tsupport _ (Finset.prod_ne_zero_iff.1 h1 v (Finset.mem_univ _)),
      (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hc v)⟩,
    fun b _ => ⟨_, subset_tsupport _ (Finset.prod_ne_zero_iff.1 h2 b (Finset.mem_univ _)),
      (extChartAt (𝓡 n) (e' b)).right_inv (he b)⟩⟩

variable {k₁ k₂ K₁ K₂ m₁ m₂ : ℕ} {P₁ P₂ : PolarisedManifold n}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 n) S}
  {σ₁ : S → P₁.N} {σ₂ : S → P₂.N} {ε₁ ε₂ : ℝ} {G₁ : GaugeData n P₁.M P₁.N}
  {G₂ : GaugeData n P₂.M P₂.N} {ρ₁ : Fin k₁ → Fin k} {ρ₂ : Fin k₂ → Fin k}

/-- The standard vectors of the common coordinates. -/
theorem exists_jointBasis (n k K₁ m₁ K₂ m₂ : ℕ) :
    ∃ b : Basis (Fin (0 * (n + 1) + k * n + (K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n))) ℝ
        (JointVector n k K₁ m₁ K₂ m₂),
      ⇑b = pairFrame (pairFrame (seamBasis n k) (configurationBasis n K₁ m₁))
        (configurationBasis n K₂ m₂) := by
  refine ⟨(((((seamBasis n k).prod (configurationBasis n K₁ m₁)).reindex finSumFinEquiv)).prod
    (configurationBasis n K₂ m₂)).reindex finSumFinEquiv, funext fun i => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simp [pairFrame]
    | right i => simp [pairFrame]
  | right i => simp [pairFrame]

omit [T2Space S] [CompactSpace S] in
/-- The forms at seam points in coordinates. -/
theorem continuousOn_seamFormFactor {j : SeamForm n k S} (hj : IsSmoothForm (𝓡 n) j.2.2)
    (e : Fin k → S) :
    ContinuousOn (fun v : PowerVector n k => ((show EuclideanSpace ℝ (Fin n) [⋀^Fin j.2.1]→L[ℝ] ℝ
        from j.2.2 ((extChartAt (𝓡 n) (e j.1)).symm (v j.1))).compContinuousLinearMap
          (ContinuousLinearMap.proj j.1)).compContinuousLinearMap (powerTangent e v))
      {v | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target} := by
  refine (((ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.proj j.1) :
      EuclideanSpace ℝ (Fin n) [⋀^Fin j.2.1]→L[ℝ] ℝ →L[ℝ]
        PowerVector n k [⋀^Fin j.2.1]→L[ℝ] ℝ).continuous.comp_continuousOn
    ((hj (e j.1)).continuousOn.comp (continuous_apply j.1).continuousOn
      fun (v : PowerVector n k) (hv : v ∈ {v : PowerVector n k |
        ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target}) => hv j.1))).congr fun v _ => ?_
  exact ContinuousAlternatingMap.ext fun x => rfl

/-- **In a product of charts the weighted product is integrable.** -/
theorem integrableOn_seamWeight_mul_wedgePair (h₁ : IsSeamMap oS P₁.boundaryOrientation σ₁ ε₁)
    (h₂ : IsSeamMap oS P₂.boundaryOrientation σ₂ ε₂) (hρ₁ : Injective ρ₁) (hρ₂ : Injective ρ₂)
    (hi₁ : G₁.incl = P₁.incl) (hη₁ : IsSmoothOnTwoPoints P₁ G₁.eta)
    (hi₂ : G₂.incl = P₂.incl) (hη₂ : IsSmoothOnTwoPoints P₂ G₂.eta)
    {L₀ : List (SeamForm n k S)} (hL₀ : ∀ j ∈ L₀, IsSmoothForm (𝓡 n) j.2.2)
    {L₁ : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N)} (hL₁ : ∀ j ∈ L₁, j.IsRegular)
    {L₂ : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N)} (hL₂ : ∀ j ∈ L₂, j.IsRegular)
    (D₁ D₂ : ℕ) (e : Fin k → S) :
    IntegrableOn (fun v : PowerVector n k =>
        seamWeight oS e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
          wedgePair ((seamFormFactors L₀ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)).map
              (·.comp (powerTangent e v))) (seamBasis n k) D₁ D₂
            ((pieceFibre σ₁ ρ₁ G₁ L₁ D₁ fun r =>
              (extChartAt (𝓡 n) (e r)).symm (v r)).compContinuousLinearMap (powerTangent e v))
            ((pieceFibre σ₂ ρ₂ G₂ L₂ D₂ fun r =>
              (extChartAt (𝓡 n) (e r)).symm (v r)).compContinuousLinearMap (powerTangent e v)))
      (powerTarget e) := by
  classical
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D₁)
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D₂)
  let _ : CompleteSpace (PowerVector n k [⋀^Fin D₁]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  let _ : CompleteSpace (PowerVector n k [⋀^Fin D₂]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  have := sigmaFinite_volume_tuple k n
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  obtain ⟨SA₁, hSA₁, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n K₁ m₁ P₁.M P₁.N
  obtain ⟨SA₂, hSA₂, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n K₂ m₂ P₂.M P₂.N
  set A := {v : PowerVector n k | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target}
  set pt : PowerVector n k → Fin k → S := fun v r => (extChartAt (𝓡 n) (e r)).symm (v r)
  set l₀ : PowerVector n k → List (HomForm (PowerVector n k)) := fun v =>
    (seamFormFactors L₀ (pt v)).map (·.comp (powerTangent e v))
  set B := fun v => wedgePair (l₀ v) (seamBasis n k) D₁ D₂
  set f₁ := fun ce : (Fin K₁ → P₁.M) × (Fin m₁ → P₁.N) =>
    (pieceSeparated σ₁ ρ₁ ce.1 e ce.2).indicator
      fun z => pieceWeight ce.1 ce.2 z.2 • pieceForm σ₁ ρ₁ G₁ ce.1 e ce.2 L₁ D₁ z
  set f₂ := fun ce : (Fin K₂ → P₂.M) × (Fin m₂ → P₂.N) =>
    (pieceSeparated σ₂ ρ₂ ce.1 e ce.2).indicator
      fun z => pieceWeight ce.1 ce.2 z.2 • pieceForm σ₂ ρ₂ G₂ ce.1 e ce.2 L₂ D₂ z
  have hmeasA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun r =>
      (isOpen_extChartAt_target (e r)).measurableSet.preimage (measurable_pi_apply r)
  have hsum : ∀ v ∈ powerTarget e,
      wedgePair (l₀ v) (seamBasis n k) D₁ D₂
          ((pieceFibre σ₁ ρ₁ G₁ L₁ D₁ (pt v)).compContinuousLinearMap (powerTangent e v))
          ((pieceFibre σ₂ ρ₂ G₂ L₂ D₂ (pt v)).compContinuousLinearMap (powerTangent e v)) =
        B v (∑ ce ∈ SA₁, ∫ u, f₁ ce (v, u)) (∑ ce ∈ SA₂, ∫ u, f₂ ce (v, u)) := fun v hv => by
    rw [pieceFibre_eq_sum h₁ hρ₁ hSA₁ hv.1, pieceFibre_eq_sum h₂ hρ₂ hSA₂ hv.1]
  have hB : ContinuousOn B A := by
    refine continuousOn_clm_apply.2 fun a => continuousOn_clm_apply.2 fun b => ?_
    simp only [B, wedgePair_apply]
    have hl : ∀ v, l₀ v ++ [(⟨D₁, a⟩ : HomForm (PowerVector n k)), ⟨D₂, b⟩] =
        (L₀.map (Sum.inl (β := Bool)) ++ [Sum.inr false, Sum.inr true]).map
          (fun s : SeamForm n k S ⊕ Bool =>
          (⟨Sum.elim (fun j : SeamForm n k S => j.2.1) (fun c => bif c then D₂ else D₁) s,
            match s with
            | Sum.inl j => ((show EuclideanSpace ℝ (Fin n) [⋀^Fin j.2.1]→L[ℝ] ℝ from
                j.2.2 (pt v j.1)).compContinuousLinearMap
                  (ContinuousLinearMap.proj j.1)).compContinuousLinearMap (powerTangent e v)
            | Sum.inr false => a
            | Sum.inr true => b⟩ : HomForm (PowerVector n k))) := fun v => by
      simp only [l₀, seamFormFactors, List.map_append, List.map_map]
      rfl
    simp only [hl]
    refine _root_.BVBFV.continuousOn_wedgeValue _ _ _ (fun s hs => ?_) _ continuousOn_const
    rcases s with j | _ | _
    · refine continuousOn_seamFormFactor (hL₀ j ?_) e
      simpa using hs
    · exact continuousOn_const
    · exact continuousOn_const
  refine ⟨?_, ?_⟩
  · have hF : AEStronglyMeasurable (fun v => (∑ ce ∈ SA₁, ∫ u, f₁ ce (v, u),
        ∑ ce ∈ SA₂, ∫ u, f₂ ce (v, u))) (volume.restrict (powerTarget e)) :=
      ((Finset.stronglyMeasurable_fun_sum SA₁ fun ce _ =>
          stronglyMeasurable_sliceIntegral h₁ hi₁ hη₁ hL₁).aestronglyMeasurable).prodMk
        (Finset.stronglyMeasurable_fun_sum SA₂ fun ce _ =>
          stronglyMeasurable_sliceIntegral h₂ hi₂ hη₂ hL₂).aestronglyMeasurable
    have hsub : powerTarget e ⊆ A := fun v hv => hv.1
    refine (((continuousOn_seamWeight oS e).mono hsub).aestronglyMeasurable
      measurableSet_powerTarget).mul ?_
    refine ((isBoundedBilinearMap_apply.continuous.comp
      ((isBoundedBilinearMap_apply.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))).comp_aestronglyMeasurable
        (((hB.mono hsub).aestronglyMeasurable measurableSet_powerTarget).prodMk hF)).congr ?_
    exact (ae_restrict_mem measurableSet_powerTarget).mono fun v hv => (hsum v hv).symm
  -- the bound
  obtain ⟨bJ, hbJ⟩ := exists_jointBasis n k K₁ m₁ K₂ m₂
  let Qs : Set (PowerVector n k) := univ.pi fun r =>
    extChartAt (𝓡 n) (e r) '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 (e r))
  have hsrc : ∀ r, tsupport ((Manifold.chartPartition (𝓡 n) S).1 (e r)) ⊆
      (extChartAt (𝓡 n) (e r)).source := fun r => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) S).2 (e r)
  have hQs : IsCompact Qs := isCompact_univ_pi fun r =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e r)).mono (hsrc r))
  choose g hg hg0 hgb using fun p : ((Fin K₁ → P₁.M) × (Fin m₁ → P₁.N)) ×
      ((Fin K₂ → P₂.M) × (Fin m₂ → P₂.N)) =>
    exists_jointDomination (c₁ := p.1.1) (c₂ := p.2.1) (e := e) (e₁ := p.1.2) (e₂ := p.2.2)
      (ρ₁ := ρ₁) (ρ₂ := ρ₂) h₁ h₂ hi₁ hη₁ hi₂ hη₂ hL₀ hL₁ hL₂ bJ
      (Q := (Qs ×ˢ pieceBox (n := n) p.1.1 p.1.2) ×ˢ pieceBox (n := n) p.2.1 p.2.2)
      ((hQs.prod (isCompact_pieceBox p.1.1 p.1.2).1).prod (isCompact_pieceBox p.2.1 p.2.2).1)
      fun z hz => ⟨fun r => ((extChartAt (𝓡 n) (e r)).mapsTo.mono_left (hsrc r)).image_subset
          (hz.1.1 r (mem_univ r)),
        ((isCompact_pieceBox p.1.1 p.1.2).2 _ hz.1.2).1, ((isCompact_pieceBox p.1.1 p.1.2).2 _ hz.1.2).2,
        ((isCompact_pieceBox p.2.1 p.2.2).2 _ hz.2).1, ((isCompact_pieceBox p.2.1 p.2.2).2 _ hz.2).2⟩
  have hpt : ∀ v ∈ powerTarget e, ∀ p u₁ u₂,
      ‖(seamWeight oS e (pt v) • B v) (f₁ p.1 (v, u₁)) (f₂ p.2 (v, u₂))‖ₑ ≤
        ENNReal.ofReal (g p ((v, u₁), u₂)) := by
    intro v hv p u₁ u₂
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    show |seamWeight oS e (pt v) * B v (f₁ p.1 (v, u₁)) (f₂ p.2 (v, u₂))| ≤ _
    by_cases hu₁ : (v, u₁) ∈ pieceSeparated σ₁ ρ₁ p.1.1 e p.1.2
    swap; · simpa [f₁, indicator_of_notMem hu₁] using hg0 p ((v, u₁), u₂)
    by_cases hu₂ : (v, u₂) ∈ pieceSeparated σ₂ ρ₂ p.2.1 e p.2.2
    swap; · simpa [f₂, indicator_of_notMem hu₂] using hg0 p ((v, u₁), u₂)
    simp only [f₁, f₂, indicator_of_mem hu₁, indicator_of_mem hu₂, map_smul, smul_apply,
      smul_eq_mul]
    set w := seamWeight oS e (pt v) * (pieceWeight p.1.1 p.1.2 u₁ * pieceWeight p.2.1 p.2.2 u₂)
    set W := B v (pieceForm σ₁ ρ₁ G₁ p.1.1 e p.1.2 L₁ D₁ (v, u₁))
      (pieceForm σ₂ ρ₂ G₂ p.2.1 e p.2.2 L₂ D₂ (v, u₂))
    rw [show seamWeight oS e (pt v) * (pieceWeight p.2.1 p.2.2 u₂ *
      (pieceWeight p.1.1 p.1.2 u₁ * W)) = w * W by simp only [w]; ring]
    rcases eq_or_ne w 0 with hw | hw
    · simpa [hw] using hg0 p ((v, u₁), u₂)
    obtain ⟨hw₀, hw₁, hw₂⟩ : _ ∧ _ ∧ _ :=
      ⟨(mul_ne_zero_iff.1 hw).1, (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hw).2).1,
        (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hw).2).2⟩
    have hle : |w| ≤ 1 := by
      simp only [w, abs_mul]
      exact mul_le_one₀ (abs_seamWeight_le _ _ _) (by positivity)
        (mul_le_one₀ (_root_.BVBFV.abs_weightSign_le _ _) (abs_nonneg _)
          (_root_.BVBFV.abs_weightSign_le _ _))
    refine (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) hle).trans ?_)
    by_cases hdeg : degreeSum (l₀ v) + D₁ + D₂ = 0 * (n + 1) + k * n
    swap
    · simp only [W, B, wedgePair_apply]
      rw [_root_.BVBFV.wedgeValue_of_degree_ne _ (by
        rw [_root_.BVBFV.degreeSum_append]; simp only [degreeSum]; omega)]
      simpa using hg0 p ((v, u₁), u₂)
    refine le_trans (abs_wedgeValue_contraction_le (l₀ v)
      (pieceFactors σ₁ ρ₁ G₁ p.1.1 e p.1.2 L₁ (v, u₁))
      (pieceFactors σ₂ ρ₂ G₂ p.2.1 e p.2.2 L₂ (v, u₂)) hdeg (seamBasis n k)
      (configurationBasis n K₁ m₁) (configurationBasis n K₂ m₂)) ?_
    refine le_trans (le_of_eq ?_) (hgb p ((v, u₁), u₂)
      ⟨⟨⟨fun r _ => mem_of_seamWeight_ne_zero oS e hv.1 hw₀ r,
          mem_pieceBox_of_ne_zero hu₁.2.1 hu₁.2.2.1 hw₁⟩,
        mem_pieceBox_of_ne_zero hu₂.2.1 hu₂.2.2.1 hw₂⟩, hv.1, hu₁, hu₂⟩)
    rw [jointIntegrand, ← hbJ]
    refine congrArg (fun l => |wedgeValue l bJ|) ?_
    simp only [l₀, seamFormFactors, pieceFactors, jointFactors, List.map_map]
    rfl
  have hle : ∀ v ∈ powerTarget e, ‖seamWeight oS e (pt v) *
      wedgePair (l₀ v) (seamBasis n k) D₁ D₂
        ((pieceFibre σ₁ ρ₁ G₁ L₁ D₁ (pt v)).compContinuousLinearMap (powerTangent e v))
        ((pieceFibre σ₂ ρ₂ G₂ L₂ D₂ (pt v)).compContinuousLinearMap (powerTangent e v))‖ₑ ≤
      ∑ p ∈ SA₁ ×ˢ SA₂, ∫⁻ u₁, ∫⁻ u₂, ENNReal.ofReal (g p ((v, u₁), u₂)) := by
    intro v hv
    rw [hsum v hv, Finset.sum_product]
    show ‖(seamWeight oS e (pt v) • B v) _ _‖ₑ ≤ _
    rw [map_sum (seamWeight oS e (pt v) • B v), sum_apply]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_sum]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    exact (enorm_apply_setIntegral_le _ _ _).trans
      (lintegral_mono fun u₁ => lintegral_mono fun u₂ => hpt v hv (a, b) u₁ u₂)
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt ((setLIntegral_mono' measurableSet_powerTarget hle).trans
    (setLIntegral_le_lintegral _ _)) ?_
  have hgm : ∀ p, AEMeasurable (fun z => ENNReal.ofReal (g p z)) (jointVolume n k K₁ m₁ K₂ m₂) :=
    fun p => (hg p).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hin : ∀ p, AEMeasurable (fun z : PowerVector n k × ConfigurationVector n K₁ m₁ =>
      ∫⁻ u₂, ENNReal.ofReal (g p (z, u₂))) (volume.prod volume) := fun p =>
    (hgm p).lintegral_prod_right'
  rw [lintegral_finsetSum' _ fun p _ => (hin p).lintegral_prod_right']
  refine ENNReal.sum_lt_top.2 fun p _ => ?_
  rw [← lintegral_prod _ (hin p), ← lintegral_prod _ (hgm p)]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hg0 p))).1 (hg p).hasFiniteIntegral

/-- **The product of the forms of two pieces at seam points is absolutely integrable.** -/
theorem isConfigurationIntegrable_jointFibre {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
    [CompactSpace M] (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (h₁ : IsSeamMap oS P₁.boundaryOrientation σ₁ ε₁)
    (h₂ : IsSeamMap oS P₂.boundaryOrientation σ₂ ε₂) (hρ₁ : Injective ρ₁) (hρ₂ : Injective ρ₂)
    (hi₁ : G₁.incl = P₁.incl) (hη₁ : IsSmoothOnTwoPoints P₁ G₁.eta)
    (hi₂ : G₂.incl = P₂.incl) (hη₂ : IsSmoothOnTwoPoints P₂ G₂.eta)
    {L₀ : List (SeamForm n k S)} (hL₀ : ∀ j ∈ L₀, IsSmoothForm (𝓡 n) j.2.2)
    {L₁ : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N)} (hL₁ : ∀ j ∈ L₁, j.IsRegular)
    {L₂ : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N)} (hL₂ : ∀ j ∈ L₂, j.IsRegular)
    (D₁ D₂ : ℕ) :
    IsConfigurationIntegrable oM oS fun (_ : Fin 0 → M) y w =>
      (wedgeValue (seamFormFactors L₀ y ++ [⟨D₁, pieceFibre σ₁ ρ₁ G₁ L₁ D₁ y⟩,
        ⟨D₂, pieceFibre σ₂ ρ₂ G₂ L₂ D₂ y⟩]) (fun a => (w a).2) : ℂ) := by
  refine ⟨(Supplements.isTopForm_wedgeValue_snd _).isConfigurationForm, fun c₀ e => ?_⟩
  have hmain := (integrableOn_seamWeight_mul_wedgePair h₁ h₂ hρ₁ hρ₂ hi₁ hη₁ hi₂ hη₂ hL₀ hL₁ hL₂
    D₁ D₂ e).integrable_indicator measurableSet_powerTarget
  rw [configurationTarget_eq_powerTarget]
  refine (integrable_indicator_iff (measurableSet_powerTarget.preimage measurable_snd)).1 ?_
  refine ((hmain.ofReal (𝕜 := ℂ)).comp_snd
    (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))))).congr
      (Eventually.of_forall fun u => ?_)
  beta_reduce
  by_cases hu : u.2 ∈ powerTarget e
  · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Prod.snd ⁻¹' powerTarget e from hu)]
    simp only [wedgePair_apply, configurationIntegrand, _root_.BVBFV.snd_configurationFrame_eq,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, seamWeight, configurationSign]
    push_cast
    rw [← _root_.BVBFV.wedgeValue_map_comp (seamFormFactors L₀ _ ++ _) (powerTangent e u.2),
      List.map_append]
    rfl
  · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ Prod.snd ⁻¹' powerTarget e from hu)]
    simp

end QuantisationTheory.BVBFV

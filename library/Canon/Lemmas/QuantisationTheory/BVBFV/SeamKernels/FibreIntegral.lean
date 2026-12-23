/-
The fibre integral of a product over configurations along the seam points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamTestForms
import Canon.Lemmas.FieldTheory.BVBFV.State.PowerKernel
import Canon.Lemmas.FieldTheory.BVBFV.TopForm
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.BlockParts
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Fibre
import Canon.Lemmas.RibbonGraph.Cutoff

/-!
# Fibre integrals along the first boundary points

If the products of all smooth forms at the first `k` boundary points with a list `R` of forms are
integrable, then the weighted contraction of `R` is integrable over the other points, and the
integral of such a product is a constant times the integral over `N ^ k` of the product of the
forms with the fibre integral of `R`.

## Main definitions

* `QuantisationTheory.BVBFV.fibreForm`: the fibre integral.

## Main results

* `QuantisationTheory.BVBFV.integrableOn_fibreValue`
* `QuantisationTheory.BVBFV.configurationIntegral_frontIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Manifold Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm PowerVector ConfigurationVector seamBasis
  configurationIntegral IsConfigurationIntegrable configurationIntegrand configurationTarget
  configurationBulkPoint configurationBoundaryPoint configurationFrame configurationSign partitionWeight powerTangent
  coordinateForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k K m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {R : (Fin K → M) → (Fin (k + m) → N) → List (HomForm (ConfigurationVector n K (k + m)))}
  {D : ℕ} {q : Fin k → ℕ} {θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ}
  {c : Fin K → M} {e : Fin k → N} {e' : Fin m → N}

/-- Lebesgue measure on tuples of vectors is σ-finite. -/
theorem sigmaFinite_volume_tuple (p a : ℕ) :
    SigmaFinite (volume : Measure (Fin p → EuclideanSpace ℝ (Fin a))) := by
  rw [volume_pi]
  infer_instance

/-- Lebesgue measure on configurations is σ-finite. -/
theorem sigmaFinite_volume_configuration :
    SigmaFinite (volume : Measure (ConfigurationVector n K m)) := by
  have := sigmaFinite_volume_tuple K (n + 1)
  have := sigmaFinite_volume_tuple m n
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The coordinates of distinct points in a product of charts. -/
def powerTarget (e : Fin k → N) : Set (PowerVector n k) :=
  {v | (∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target) ∧
    Injective fun r => (extChartAt (𝓡 n) (e r)).symm (v r)}

/-- The coordinates of the other points that are distinct from each other and from `y`. -/
def fibreTarget (c : Fin K → M) (e' : Fin m → N) (y : Fin k → N) :
    Set (ConfigurationVector n K m) :=
  {u | u ∈ configurationTarget c e' ∧ Injective (Fin.append y (configurationBoundaryPoint e' u))}

variable (oM oN R D) in
/-- The fibre integral of `R` along the first boundary points. -/
def fibreForm (y : Fin k → N) : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
  ∑ᶠ ce : (Fin K → M) × (Fin m → N),
    ∫ u in fibreTarget ce.1 ce.2 y, fibreValue oM oN R D ce.1 ce.2 y u

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M] [T2Space N]
  [CompactSpace N] in
/-- The split coordinates of distinct points. -/
theorem seamJoin_mem_configurationTarget (v : PowerVector n k) (u : ConfigurationVector n K m) :
    seamJoin (v, u) ∈ configurationTarget c (Fin.append e e') ↔
      v ∈ powerTarget e ∧
        u ∈ fibreTarget c e' (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) := by
  have hb : (fun b => (extChartAt (𝓡 n) (Fin.append e e' b)).symm ((seamJoin (v, u)).2 b)) =
      Fin.append (fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
        (configurationBoundaryPoint e' u) :=
    configurationBoundaryPoint_seamJoin v u
  simp only [configurationTarget, powerTarget, fibreTarget, mem_ofPred_eq]
  rw [hb, seamJoin_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨fun r => by simpa using h2 (Fin.castAdd m r), fun r r' h => ?_⟩,
      ⟨h1, fun b => by simpa using h2 (Fin.natAdd k b), h3, fun b b' h => ?_⟩, h4⟩
    · exact Fin.castAdd_injective k m (h4 (by simpa using h))
    · exact Fin.natAdd_injective m k (h4 (by simpa [configurationBoundaryPoint] using h))
  · rintro ⟨⟨h2, -⟩, ⟨h1, h2', h3, -⟩, h4⟩
    refine ⟨h1, fun b => ?_, h3, h4⟩
    induction b using Fin.addCases with
    | left r => simpa using h2 r
    | right r => simpa using h2' r

omit [CompactSpace M] [CompactSpace N] [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The split coordinates of distinct points form a measurable set. -/
theorem measurableSet_splitTarget :
    MeasurableSet (seamJoin (n := n) (k := k) (K := K) (m := m) ⁻¹'
      configurationTarget c (Fin.append e e')) :=
  _root_.BVBFV.measurableSet_target.preimage seamJoin.continuous.measurable

/-- **The weighted coefficient over the split coordinates is integrable.** -/
theorem integrableOn_configurationIntegrand_seamJoin
    (hR : IsConfigurationIntegrable oM oN (frontIntegrand R θ)) :
    IntegrableOn (fun z : PowerVector n k × ConfigurationVector n K m =>
        configurationIntegrand oM oN (frontIntegrand R θ) c (Fin.append e e') (seamJoin z))
      (seamJoin ⁻¹' configurationTarget c (Fin.append e e')) (volume.prod volume) :=
  (measurePreserving_seamJoin.integrableOn_comp_preimage measurableEmbedding_seamJoin).2
    (hR.2 c (Fin.append e e'))

omit [T2Space N] [CompactSpace N] in
/-- The differential of a product of charts takes a product of test forms to coordinate forms. -/
theorem frontValue_eq_coordinateValue {Z : CoordinateChoice n k} {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (Z.1 r : ℕ)]→L[ℝ] ℝ}
    (hψ : ∀ r, ∀ w ∈ (extChartAt (𝓡 n) (e r)).target,
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin (Z.1 r : ℕ)]→L[ℝ] ℝ from
        ψ r ((extChartAt (𝓡 n) (e r)).symm w)).compContinuousLinearMap
          (tangentCoordChange (𝓡 n) (e r) ((extChartAt (𝓡 n) (e r)).symm w)
            ((extChartAt (𝓡 n) (e r)).symm w)) = φ r w • coordinateForm (Z.2 r))
    {v : PowerVector n k} (hv : ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target)
    (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    frontValue ψ e v a = (∏ r, φ r (v r)) *
      coordinateValue Z (a.compContinuousLinearMap (powerTangent e v)) := by
  rw [frontValue, ← _root_.BVBFV.wedgeValue_map_comp, List.map_append, tupleFactors,
    List.map_ofFn, List.map_singleton, List.ofFn_eq_map,
    List.map_congr_left (g := fun r => (⟨(Z.1 r : ℕ), φ r (v r) •
      (coordinateForm (Z.2 r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
        HomForm (PowerVector n k))) fun r _ => ?_,
    _root_.BVBFV.wedgeValue_map_smul, ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.prod_ofFn]
  · rfl
  · refine congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun w => ?_)
    exact congrArg (fun b : EuclideanSpace ℝ (Fin n) [⋀^Fin (Z.1 r : ℕ)]→L[ℝ] ℝ => b fun i => w i r)
      (hψ r (v r) (hv r))

/-- Where the weight of a product of charts lives there are test forms equal to the coordinate
forms. -/
theorem exists_testForms (e : Fin k → N) (Z : CoordinateChoice n k) :
    ∃ ψ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (Z.1 r : ℕ)]→L[ℝ] ℝ,
      (∀ r, IsSmoothForm (𝓡 n) (ψ r)) ∧
      ∀ v ∈ powerTarget e, ∀ a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
        seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) * frontValue ψ e v a =
          seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
            coordinateValue Z (a.compContinuousLinearMap (powerTangent e v)) := by
  classical
  have hex : ∀ r, ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (extChartAt (𝓡 n) (e r)).target ∧
      ∀ y, (Manifold.chartPartition (𝓡 n) N).1 (e r) y ≠ 0 →
        φ (extChartAt (𝓡 n) (e r) y) = 1 := by
    intro r
    set T := tsupport ((Manifold.chartPartition (𝓡 n) N).1 (e r))
    have hT : T ⊆ (extChartAt (𝓡 n) (e r)).source := by
      rw [extChartAt_source]
      exact (Manifold.chartPartition (𝓡 n) N).2 (e r)
    have hK : IsCompact (extChartAt (𝓡 n) (e r) '' T) :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn ((continuousOn_extChartAt (e r)).mono hT)
    obtain ⟨L, hL, hKL, hLt⟩ := exists_compact_between hK (isOpen_extChartAt_target (e r))
      ((extChartAt (𝓡 n) (e r)).mapsTo.mono_left hT).image_subset
    obtain ⟨φ, hφ, -, h1, h0⟩ := exists_contDiff_one_nhds_of_subset_interior hK.isClosed hKL
    have hsupp : tsupport φ ⊆ L :=
      closure_minimal (fun w hw => by_contra fun h => hw (h0 w h)) hL.isClosed
    exact ⟨φ, hφ, IsCompact.of_isClosed_subset hL (isClosed_tsupport _) hsupp, hsupp.trans hLt,
      fun y hy => h1.self_of_nhdsSet _ ⟨y, subset_tsupport _ hy, rfl⟩⟩
  choose φ hφ hφc hφt hφ1 using hex
  choose ψ hψ _ hψu using fun r => _root_.BVBFV.exists_isSmoothForm_chart (e r) (hφ r) (hφc r)
    (hφt r) (coordinateForm (Z.2 r))
  refine ⟨ψ, hψ, fun v hv a => ?_⟩
  rw [frontValue_eq_coordinateValue hψu hv.1]
  rcases eq_or_ne (∏ r, (Manifold.chartPartition (𝓡 n) N).1 (e r)
      ((extChartAt (𝓡 n) (e r)).symm (v r))) 0 with h0 | h0
  · simp only [seamWeight, h0, zero_mul]
  · have hone : ∀ r, φ r (v r) = 1 := fun r => by
      have := hφ1 r _ (Finset.prod_ne_zero_iff.1 h0 r (Finset.mem_univ _))
      rwa [(extChartAt (𝓡 n) (e r)).right_inv (hv.1 r)] at this
    simp [hone]

/-- A component vanishes unless the degrees add up. -/
theorem coordinateValue_eq_zero {Z : CoordinateChoice n k}
    (h : (∑ r, (Z.1 r : ℕ)) + D ≠ 0 * (n + 1) + k * n) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    coordinateValue Z a = 0 := by
  refine _root_.BVBFV.wedgeValue_of_degree_ne _ ?_ _
  rw [_root_.BVBFV.degreeSum_append, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map,
    ← List.ofFn_eq_map, List.sum_ofFn]
  simpa [degreeSum] using h

/-- **The weighted contraction is integrable** over the split coordinates. -/
theorem integrableOn_fibreValue
    (hR : ∀ (q : Fin k → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) → IsConfigurationIntegrable oM oN (frontIntegrand R θ)) :
    IntegrableOn (fun z : PowerVector n k × ConfigurationVector n K m =>
        (seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (z.1 r)) •
          fibreValue oM oN R D c e' (fun r => (extChartAt (𝓡 n) (e r)).symm (z.1 r))
            z.2).compContinuousLinearMap (powerTangent e z.1))
      (seamJoin ⁻¹' configurationTarget c (Fin.append e e')) (volume.prod volume) := by
  classical
  obtain ⟨L, hL⟩ := exists_coordinateValue_leftInverse (n := n) (k := k) (D := D)
  set Φ := fun z : PowerVector n k × ConfigurationVector n K m =>
    (seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (z.1 r)) •
      fibreValue oM oN R D c e' (fun r => (extChartAt (𝓡 n) (e r)).symm (z.1 r))
        z.2).compContinuousLinearMap (powerTangent e z.1)
  have hsum : Φ = fun z => ∑ Z, coordinateValue Z (Φ z) • L (Pi.single Z 1) := funext fun z => by
    conv_lhs => rw [← hL (Φ z), pi_eq_sum_univ' fun Z => coordinateValue Z (Φ z)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun Z _ => map_smul L _ _
  show IntegrableOn Φ _ _
  rw [hsum]
  refine integrable_finsetSum _ fun Z _ => Integrable.smul_const ?_ _
  by_cases hdeg : (∑ r, (Z.1 r : ℕ)) + D = 0 * (n + 1) + k * n
  swap
  · exact (integrable_zero _ _ _).congr
      (Eventually.of_forall fun z => (coordinateValue_eq_zero hdeg _).symm)
  obtain ⟨ψ, hψ, hval⟩ := exists_testForms (oN := oN) (D := D) e Z
  have hI := ((integrableOn_configurationIntegrand_seamJoin (c := c) (e := e) (e' := e')
    (hR _ ψ hψ)).re).const_mul (frameConstant n k K m)⁻¹
  refine hI.congr ((ae_restrict_mem measurableSet_splitTarget).mono fun z hz => ?_)
  obtain ⟨v, u⟩ := z
  have hv := ((seamJoin_mem_configurationTarget v u).1 hz).1
  show (frameConstant n k K m)⁻¹ *
    (configurationIntegrand oM oN (frontIntegrand R ψ) c (Fin.append e e') (seamJoin (v, u))).re = _
  rw [configurationIntegrand_frontIntegrand hdeg, Complex.ofReal_re, ← mul_assoc,
    inv_mul_cancel₀ (frameConstant_ne_zero n k K m), one_mul, hval v hv]
  exact (_root_.BVBFV.wedgeValue_smul _ [] _ _ _).symm

/-- The product with a form, as a linear map of the form. -/
def frontValueLinear (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ) (D : ℕ)
    (e : Fin k → N) (v : PowerVector n k) :
    (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun := frontValue θ e v
  map_add' a b := _root_.BVBFV.wedgeValue_add _ [] a b _
  map_smul' s a := frontValue_smul v s a

/-- The form on configurations of points of `N` given by forms and a form on tuples. -/
def tupleIntegrand {M' : Type*} (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ)
    {D : ℕ} (f : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    (Fin 0 → M') → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
  (wedgeValue (tupleFactors θ y ++ [⟨D, f y⟩]) (fun a => (w a).2) : ℂ)

omit [T2Space N] [CompactSpace N] in
/-- The differential of a product of charts, inverted on its targets. -/
theorem exists_comp_powerTangent (w : ℝ) (hw : w ≠ 0) {v : PowerVector n k}
    (hv : v ∈ powerTarget e) :
    ∃ L : (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →L[ℝ] PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      ∀ a, L ((w • a).compContinuousLinearMap (powerTangent e v)) = a := by
  have hs := _root_.BVBFV.surjective_powerTangent hv.1
  let T := (LinearEquiv.ofBijective (powerTangent e v).toLinearMap
    ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩).toContinuousLinearEquiv
  refine ⟨w⁻¹ • ContinuousAlternatingMap.compContinuousLinearMapCLM T.symm.toContinuousLinearMap,
    fun a => ContinuousAlternatingMap.ext fun z => ?_⟩
  show w⁻¹ * (w * a fun i => powerTangent e v (T.symm (z i))) = a z
  rw [inv_mul_cancel_left₀ hw]
  exact congrArg a (funext fun i => T.apply_symm_apply (z i))

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The configurations without bulk points in a product of charts. -/
theorem configurationTarget_eq_powerTarget {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] (c₀ : Fin 0 → M') :
    configurationTarget (n := n) c₀ e =
      {u : ConfigurationVector n 0 k | u.2 ∈ powerTarget e} :=
  Set.ext fun _ => ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨fun v => v.elim0, h.1,
    fun v => v.elim0, h.2⟩⟩

omit [CompactSpace N] [IsManifold (𝓡 n) ∞ N] in
/-- The coordinates of distinct points form a measurable set. -/
theorem measurableSet_powerTarget : MeasurableSet (powerTarget (n := n) e) := by
  have hbox : IsOpen {v : PowerVector n k | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r =>
      (isOpen_extChartAt_target (e r)).preimage (continuous_apply r)
  have hinj : IsOpen {y : Fin k → N | Injective y} := by
    rw [show {y : Fin k → N | Injective y} =
        ⋂ r, ⋂ r', ⋂ (_ : r ≠ r'), {y : Fin k → N | y r ≠ y r'} from
      Set.ext fun y => by simp [Injective, not_imp_not]]
    exact isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun r' =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply r) (continuous_apply r')
  have hc : ContinuousOn (fun (v : PowerVector n k) r => (extChartAt (𝓡 n) (e r)).symm (v r))
      {v : PowerVector n k | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target} :=
    continuousOn_pi.2 fun r => (continuousOn_extChartAt_symm (e r)).comp
      (continuous_apply r).continuousOn fun v hv => hv r
  exact (hc.isOpen_inter_preimage hbox hinj).measurableSet

/-- **The slices of the weighted contraction are integrable**, and commute with the product. -/
theorem ae_setIntegral_fibreValue
    (hR : ∀ (q : Fin k → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) → IsConfigurationIntegrable oM oN (frontIntegrand R θ))
    (hq : (∑ r, q r) + D = 0 * (n + 1) + k * n) :
    ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
      (∫ u : ConfigurationVector n K m,
          (seamJoin ⁻¹' configurationTarget c (Fin.append e e')).indicator (fun z =>
            configurationIntegrand oM oN (frontIntegrand R θ) c (Fin.append e e') (seamJoin z))
            (v, u)) =
        ((frameConstant n k K m * (seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
          frontValue θ e v (∫ u in fibreTarget c e' (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)),
            fibreValue oM oN R D c e' (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) u)) : ℝ) :
            ℂ) := by
  have := sigmaFinite_volume_tuple k n
  have := sigmaFinite_volume_configuration (n := n) (K := K) (m := m)
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D)
  let _ : CompleteSpace (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  have hΦ := ((integrableOn_fibreValue (c := c) (e := e) (e' := e') (D := D) hR).integrable_indicator
    measurableSet_splitTarget).prod_right_ae
  refine hΦ.mono fun v hint hv => ?_
  set w := seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
  set A := fibreTarget (n := n) c e' (fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
  have hslice : Prod.mk v ⁻¹' (seamJoin ⁻¹' configurationTarget c (Fin.append e e')) = A :=
    Set.ext fun u => (seamJoin_mem_configurationTarget v u).trans (and_iff_right hv)
  have hA : MeasurableSet A := hslice ▸ measurableSet_splitTarget.preimage measurable_prodMk_left
  have hind : ∀ {F : Type} [Zero F] (f : PowerVector n k × ConfigurationVector n K m → F) u,
      (seamJoin ⁻¹' configurationTarget c (Fin.append e e')).indicator f (v, u) =
        A.indicator (fun u => f (v, u)) u := fun f u => by
    rw [← hslice, ← Set.indicator_comp_right]
    rfl
  simp only [hind] at hint ⊢
  rw [integral_indicator hA]
  simp only [configurationIntegrand_frontIntegrand hq]
  rw [integral_complex_ofReal, integral_const_mul, integral_const_mul]
  rcases eq_or_ne w 0 with hw | hw
  · simp only [w] at hw
    simp only [w, hw, zero_mul]
  · obtain ⟨L, hL⟩ := exists_comp_powerTangent (D := D) w hw hv
    have hg := L.integrable_comp (integrable_indicator_iff hA |>.1 hint)
    simp only [w, hL] at hg
    refine congrArg (fun t : ℝ => ((frameConstant n k K m * (w * t) : ℝ) : ℂ)) ?_
    exact (frontValueLinear θ D e v).toContinuousLinearMap.integral_comp_comm hg

/-- **The fibre integral is a finite sum.** -/
theorem fibreForm_eq_sum {S : Finset ((Fin K → M) × (Fin m → N))}
    (hS : ∀ ce ∉ S, ∀ x y, partitionWeight (n := n) ce x y = 0) (y : Fin k → N) :
    fibreForm oM oN R D y =
      ∑ ce ∈ S, ∫ u in fibreTarget ce.1 ce.2 y, fibreValue oM oN R D ce.1 ce.2 y u := by
  rw [fibreForm, finsum_eq_sum_of_support_subset]
  intro ce hce
  by_contra h
  exact hce (setIntegral_eq_zero_of_forall_eq_zero fun u _ => by simp [fibreValue, hS ce h])

/-- The integral of an integrable form as a sum over the charts of the first boundary points and
those of the other points. -/
theorem configurationIntegral_eq_sum_append {M' : Type*}
    {F : (Fin K → M) → (Fin (k + m) → N) →
      (Fin (K * (n + 1) + (k + m) * n) → ConfigurationVector n K (k + m)) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M']
    [CompactSpace M'] {SB : Finset ((Fin 0 → M') × (Fin k → N))}
    (hSB : ∀ ce ∉ SB, ∀ x y, partitionWeight (n := n) ce x y = 0)
    {SA : Finset ((Fin K → M) × (Fin m → N))}
    (hSA : ∀ ce ∉ SA, ∀ x y, partitionWeight (n := n) ce x y = 0) :
    configurationIntegral oM oN F = ∑ p ∈ SB ×ˢ SA,
      ∫ u in configurationTarget p.2.1 (Fin.append p.1.2 p.2.2),
        configurationIntegrand oM oN F p.2.1 (Fin.append p.1.2 p.2.2) u := by
  classical
  set g : ((Fin 0 → M') × (Fin k → N)) × (Fin K → M) × (Fin m → N) →
      (Fin K → M) × (Fin (k + m) → N) := fun p => (p.2.1, Fin.append p.1.2 p.2.2)
  have hg : Injective g := by
    rintro ⟨⟨c₀, e⟩, c, e'⟩ ⟨⟨d₀, f⟩, d, f'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((Fin.appendEquiv k m).injective
      (a₁ := (e, e')) (a₂ := (f, f')) h.2)
    obtain rfl := h.1
    obtain rfl : c₀ = d₀ := funext fun v => v.elim0
    rfl
  rw [_root_.BVBFV.configurationIntegral_eq_sum hF (S := (SB ×ˢ SA).image g) ?_,
    Finset.sum_image hg.injOn]
  rintro ⟨c, e⟩ h x y
  obtain ⟨⟨e₁, e₂⟩, rfl⟩ := (Fin.appendEquiv k m).surjective e
  obtain ⟨c₀, -⟩ : ∃ c₀ : Fin 0 → M', True := ⟨fun v => v.elim0, trivial⟩
  show partitionWeight (n := n) (c, Fin.append e₁ e₂) x y = 0
  by_cases hA : (c, e₂) ∈ SA
  · have hB : (c₀, e₁) ∉ SB := fun hB =>
      h (Finset.mem_image.2 ⟨((c₀, e₁), c, e₂), Finset.mem_product.2 ⟨hB, hA⟩, rfl⟩)
    have h0 := hSB _ hB (fun v => v.elim0) fun r => y (Fin.castAdd m r)
    simp only [partitionWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h0
    simp [partitionWeight, Fin.prod_univ_add, h0]
  · have h0 := hSA _ hA x fun r => y (Fin.natAdd k r)
    simp only [partitionWeight, mul_eq_zero] at h0
    rcases h0 with h0 | h0 <;> simp [partitionWeight, Fin.prod_univ_add, h0]

/-- **The integral of a product over configurations** is a constant times the integral over
tuples of the product with the fibre integral. -/
theorem configurationIntegral_frontIntegrand {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M']
    [CompactSpace M'] (oM' : Manifold.Orientation (𝓡∂ (n + 1)) M')
    (hR : ∀ (q : Fin k → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) → IsConfigurationIntegrable oM oN (frontIntegrand R θ))
    (hθ : ∀ r, IsSmoothForm (𝓡 n) (θ r)) (hq : (∑ r, q r) + D = 0 * (n + 1) + k * n) :
    IsConfigurationIntegrable oM' oN (tupleIntegrand θ (fibreForm oM oN R D)) ∧
      configurationIntegral oM oN (frontIntegrand R θ) = (frameConstant n k K m : ℂ) *
        configurationIntegral oM' oN (tupleIntegrand θ (fibreForm oM oN R D)) := by
  classical
  have := sigmaFinite_volume_tuple k n
  have := sigmaFinite_volume_configuration (n := n) (K := K) (m := m)
  obtain ⟨SA, hSA, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n K m M N
  obtain ⟨SB, hSB, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n 0 k M' N
  set cut : (Fin k → N) → (Fin K → M) × (Fin m → N) →
      PowerVector n k × ConfigurationVector n K m → ℂ := fun e ce =>
    (seamJoin ⁻¹' configurationTarget ce.1 (Fin.append e ce.2)).indicator fun z =>
      configurationIntegrand oM oN (frontIntegrand R θ) ce.1 (Fin.append e ce.2) (seamJoin z)
  have hcut : ∀ e ce, Integrable (cut e ce) (volume.prod volume) := fun e ce =>
    (integrableOn_configurationIntegrand_seamJoin (hR q θ hθ)).integrable_indicator
      measurableSet_splitTarget
  have hcutint : ∀ e ce, ∫ z, cut e ce z ∂(volume.prod volume) =
      ∫ u in configurationTarget ce.1 (Fin.append e ce.2),
        configurationIntegrand oM oN (frontIntegrand R θ) ce.1 (Fin.append e ce.2) u := fun e ce => by
    rw [integral_indicator measurableSet_splitTarget,
      measurePreserving_seamJoin.setIntegral_preimage_emb measurableEmbedding_seamJoin]
  set G : (Fin k → N) → PowerVector n k → ℂ := fun e v =>
    ((seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
      frontValue θ e v (fibreForm oM oN R D fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) : ℝ) : ℂ)
  have hG : ∀ e, (powerTarget e).indicator (G e) =ᵐ[volume] fun v =>
      ((frameConstant n k K m)⁻¹ : ℂ) * ∑ ce ∈ SA, ∫ u, cut e ce (v, u) := fun e => by
    filter_upwards [(eventually_all_finset SA).2 fun (ce : (Fin K → M) × (Fin m → N)) _ =>
      ae_setIntegral_fibreValue (c := ce.1) (e := e) (e' := ce.2) hR hq] with v hv
    by_cases hmem : v ∈ powerTarget e
    · simp only [cut]
      rw [indicator_of_mem hmem, Finset.sum_congr rfl fun ce hce => hv ce hce hmem]
      simp only [G, fibreForm_eq_sum hSA]
      rw [show frontValue θ e v = ⇑(frontValueLinear θ D e v) from rfl, map_sum]
      push_cast
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (frameConstant_ne_zero n k K m))]
      simp [frontValueLinear]
    · rw [indicator_of_notMem hmem, Finset.sum_eq_zero fun ce _ => ?_, mul_zero]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun u => indicator_of_notMem ?_ _)
      exact fun h => hmem ((seamJoin_mem_configurationTarget v u).1 h).1
  have hGint : ∀ e, Integrable ((powerTarget e).indicator (G e)) volume := fun e =>
    ((integrable_finsetSum SA fun ce _ => (hcut e ce).integral_prod_left).const_mul _).congr
      (hG e).symm
  have hG0 : ∀ (c₀ : Fin 0 → M') e, configurationIntegrand oM' oN
      (tupleIntegrand θ (fibreForm oM oN R D)) c₀ e = fun u => G e u.2 := fun c₀ e => by
    funext u
    simp only [configurationIntegrand, tupleIntegrand, G, frontValue,
      _root_.BVBFV.snd_configurationFrame_eq, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      seamWeight, configurationSign]
    push_cast
    ring
  have hint : IsConfigurationIntegrable oM' oN (tupleIntegrand θ (fibreForm oM oN R D)) := by
    refine ⟨(Supplements.isTopForm_wedgeValue_snd _).isConfigurationForm, fun c₀ e => ?_⟩
    rw [hG0, configurationTarget_eq_powerTarget]
    refine (integrable_indicator_iff ?_).1 ?_
    · exact measurableSet_powerTarget.preimage measurable_snd
    · exact ((hGint e).comp_snd (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))))).congr
        (Eventually.of_forall fun u => rfl)
  refine ⟨hint, ?_⟩
  have hrhs : configurationIntegral oM' oN (tupleIntegrand θ (fibreForm oM oN R D)) =
      ∑ ce₀ ∈ SB, ∫ v, (powerTarget ce₀.2).indicator (G ce₀.2) v := by
    rw [_root_.BVBFV.configurationIntegral_eq_sum hint hSB]
    refine Finset.sum_congr rfl fun ce₀ _ => ?_
    rw [hG0, configurationTarget_eq_powerTarget, _root_.BVBFV.setIntegral_snd,
      integral_indicator measurableSet_powerTarget]
  have hlhs : configurationIntegral oM oN (frontIntegrand R θ) =
      ∑ p ∈ SB ×ˢ SA, ∫ z, cut p.1.2 p.2 z ∂(volume.prod volume) := by
    rw [configurationIntegral_eq_sum_append (hR q θ hθ) hSB hSA]
    exact Finset.sum_congr rfl fun p _ => (hcutint p.1.2 p.2).symm
  rw [hlhs, hrhs, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ce₀ _ => ?_
  rw [Finset.sum_congr rfl fun ce _ => integral_prod _ (hcut ce₀.2 ce),
    ← integral_finsetSum _ fun ce _ => (hcut ce₀.2 ce).integral_prod_left,
    integral_congr_ae (hG ce₀.2), integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (frameConstant_ne_zero n k K m)), one_mul]

end QuantisationTheory.BVBFV

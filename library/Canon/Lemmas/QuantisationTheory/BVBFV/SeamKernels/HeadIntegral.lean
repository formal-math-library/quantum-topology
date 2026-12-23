/-
The fibre integral against any forms on the tuples of the first points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral

/-!
# The fibre integral against any forms on the first points

The fibre integral of a list `R` along the first `k` boundary points is defined as soon as the
products of `R` with smooth forms at these points are integrable.  It then represents `R` against
every list `F` of forms on `N ^ k`, smooth or not, whose product with `R` is integrable.

## Main definitions

* `QuantisationTheory.BVBFV.headIntegrand`: the product of `F` and `R`.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_headIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Manifold Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm PowerVector ConfigurationVector seamBasis
  configurationBasis configurationIntegral IsConfigurationIntegrable configurationIntegrand
  configurationTarget configurationBulkPoint configurationBoundaryPoint configurationFrame
  configurationSign partitionWeight powerTangent chartTangent)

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
  {F : (Fin k → N) → List (HomForm (PowerVector n k))} {D : ℕ}
  {c : Fin K → M} {e : Fin k → N} {e' : Fin m → N}

/-- The first boundary points of a vector of configurations. -/
def headVector : ConfigurationVector n K (k + m) →L[ℝ] PowerVector n k :=
  (ContinuousLinearMap.pi fun r =>
    ContinuousLinearMap.proj (Fin.castAdd m r)).comp (ContinuousLinearMap.snd ℝ _ _)

variable (R F) in
/-- The product of the forms `F` at the first boundary points with the list `R`. -/
def headIntegrand :
    (Fin K → M) → (Fin (k + m) → N) →
      (Fin (K * (n + 1) + (k + m) * n) → ConfigurationVector n K (k + m)) → ℂ := fun x y w =>
  (wedgeValue ((F fun r => y (Fin.castAdd m r)).map (·.comp headVector) ++ R x y) w : ℂ)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- Forms at the points of a tuple are such forms. -/
theorem frontIntegrand_eq_headIntegrand {q : Fin k → ℕ}
    (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ) :
    frontIntegrand R θ = headIntegrand R (tupleFactors θ) := by
  funext x y w
  simp only [frontIntegrand, headIntegrand, tupleFactors, List.map_ofFn]
  rfl

variable (F) in
/-- The product with a form on tuples of vectors, on the frame of a product of charts, as a linear
map of the form. -/
def headValue (D : ℕ) (e : Fin k → N) (v : PowerVector n k) :
    (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun a := wedgeValue (F (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ++ [⟨D, a⟩])
    (powerTangent e v ∘ seamBasis n k)
  map_add' a b := _root_.BVBFV.wedgeValue_add _ [] a b _
  map_smul' s a := _root_.BVBFV.wedgeValue_smul _ [] s a _

variable (hq : ∀ y, degreeSum (F y) + D = 0 * (n + 1) + k * n)
include hq

/-- **The weighted coefficient of the product, split at the first points.** -/
theorem configurationIntegrand_headIntegrand (v : PowerVector n k)
    (u : ConfigurationVector n K m) :
    configurationIntegrand oM oN (headIntegrand R F) c (Fin.append e e') (seamJoin (v, u)) =
      (frameConstant n k K m * (seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
        headValue F D e v (fibreValue oM oN R D c e'
          (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) u)) : ℝ) := by
  set y : Fin k → N := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
  set x := configurationBulkPoint c u
  set L : List (HomForm (ConfigurationVector n K (k + m))) :=
    (F y).map (·.comp headVector) ++ R x (Fin.append y (configurationBoundaryPoint e' u)) with hL
  have hframe : configurationFrame c (configurationBulkPoint c (seamJoin (v, u))) (Fin.append e e')
      (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u))) =
      ⇑(chartTangent c (Fin.append e e') (seamJoin (v, u))) ∘
        ⇑(configurationBasis n K (k + m)) := funext fun i =>
    (_root_.BVBFV.configurationFrame_eq_chartTangent c (Fin.append e e') (seamJoin (v, u)) i).trans
      (congrArg (chartTangent c (Fin.append e e') (seamJoin (v, u)))
        (_root_.BVBFV.configurationBasis_apply i).symm)
  have hfib : configurationFrame c x e' (configurationBoundaryPoint e' u) =
      ⇑(chartTangent c e' u) ∘ ⇑(configurationBasis n K m) := funext fun i =>
    (_root_.BVBFV.configurationFrame_eq_chartTangent c e' u i).trans
      (congrArg (chartTangent c e' u) (_root_.BVBFV.configurationBasis_apply i).symm)
  have hjoin : ⇑(chartTangent c (Fin.append e e') (seamJoin (v, u))) ∘ ⇑seamJoin ∘
      pairFrame (seamBasis n k) (configurationBasis n K m) =
      ⇑seamJoin ∘ pairFrame (powerTangent e v ∘ seamBasis n k)
        (configurationFrame c x e' (configurationBoundaryPoint e' u)) := by
    rw [hfib, ← map_pairFrame]
    funext a
    exact chartTangent_seamJoin v u _
  obtain ⟨Ω, hΩ⟩ :=
    _root_.BVBFV.exists_alternatingMap_eq_wedgeValue L (K * (n + 1) + (k + m) * n)
  have hfst : ((headVector (n := n) (k := k) (K := K) (m := m)).comp seamJoin) =
      ContinuousLinearMap.fst ℝ (PowerVector n k) (ConfigurationVector n K m) :=
    ContinuousLinearMap.ext fun z => funext fun r => by simp [headVector, seamJoin_snd]
  have hval : wedgeValue L (⇑seamJoin ∘ pairFrame (powerTangent e v ∘ seamBasis n k)
        (configurationFrame c x e' (configurationBoundaryPoint e' u)) ∘
          Fin.cast (splitDimension n k K m).symm) =
      headValue F D e v (secondSlot (wedgeForm (D + (K * (n + 1) + m * n))
        ((R x (Fin.append y (configurationBoundaryPoint e' u))).map (·.comp seamJoin)))
        (configurationFrame c x e' (configurationBoundaryPoint e' u))) := by
    rw [← _root_.BVBFV.wedgeValue_map_comp, hL, List.map_append, List.map_map,
      ← _root_.BVBFV.wedgeValue_congr_cast _ (splitDimension n k K m).symm]
    rw [show ((fun a : HomForm (ConfigurationVector n K (k + m)) => a.comp seamJoin) ∘
        fun a : HomForm (PowerVector n k) => a.comp headVector) =
      fun a : HomForm (PowerVector n k) => a.comp (ContinuousLinearMap.fst ℝ (PowerVector n k)
        (ConfigurationVector n K m)) from funext fun a => by rw [← hfst]; rfl,
      wedgeValue_map_fst_append _ _ (hq y)]
    rfl
  have h1 := apply_configurationBasis n k K m
    (Ω.compLinearMap (chartTangent c (Fin.append e e') (seamJoin (v, u))).toLinearMap)
  show ((_ : ℝ) : ℂ) * headIntegrand R F (configurationBulkPoint c (seamJoin (v, u)))
    (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))
    (configurationFrame c (configurationBulkPoint c (seamJoin (v, u))) (Fin.append e e')
      (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))) = _
  rw [headIntegrand, ← Complex.ofReal_mul, hframe, configurationBulkPoint_seamJoin,
    configurationBoundaryPoint_seamJoin]
  refine congrArg Complex.ofReal ?_
  rw [show (fun r => Fin.append (fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
      (configurationBoundaryPoint e' u) (Fin.castAdd m r)) = y from funext fun r => Fin.append_left ..]
  rw [show wedgeValue L (⇑(chartTangent c (Fin.append e e') (seamJoin (v, u))) ∘
      ⇑(configurationBasis n K (k + m))) = frameConstant n k K m *
        wedgeValue L (⇑seamJoin ∘ pairFrame (powerTangent e v ∘ seamBasis n k)
          (configurationFrame c x e' (configurationBoundaryPoint e' u)) ∘
            Fin.cast (splitDimension n k K m).symm) from by
      rw [← hΩ, ← hΩ, ← Function.comp_assoc ⇑seamJoin, ← hjoin]
      exact h1, hval, fibreValue, map_smul, smul_eq_mul]
  show (_ * configurationSign oM oN c (configurationBulkPoint c u) (Fin.append e e')
    (configurationBoundaryPoint (Fin.append e e') (seamJoin (v, u)))) * _ = _
  rw [configurationBoundaryPoint_seamJoin, configurationSign_append]
  simp only [y, x, configurationBoundaryPoint, seamJoin_apply, configurationBulkPoint, seamWeight,
    partitionWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

variable (hR : ∀ (q : Fin k → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) → IsConfigurationIntegrable oM oN (frontIntegrand R θ))
include hR

/-- The slices commute with the product. -/
theorem ae_setIntegral_headValue :
    ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
      (∫ u : ConfigurationVector n K m,
          (seamJoin ⁻¹' configurationTarget c (Fin.append e e')).indicator (fun z =>
            configurationIntegrand oM oN (headIntegrand R F) c (Fin.append e e') (seamJoin z))
            (v, u)) =
        ((frameConstant n k K m * (seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
          headValue F D e v (∫ u in fibreTarget c e' (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)),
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
  have hind : ∀ {T : Type} [Zero T] (f : PowerVector n k × ConfigurationVector n K m → T) u,
      (seamJoin ⁻¹' configurationTarget c (Fin.append e e')).indicator f (v, u) =
        A.indicator (fun u => f (v, u)) u := fun f u => by
    rw [← hslice, ← Set.indicator_comp_right]
    rfl
  simp only [hind] at hint ⊢
  rw [integral_indicator hA]
  simp only [configurationIntegrand_headIntegrand hq]
  rw [integral_complex_ofReal, integral_const_mul, integral_const_mul]
  rcases eq_or_ne w 0 with hw | hw
  · simp only [w] at hw
    simp only [w, hw, zero_mul]
  · obtain ⟨L, hL⟩ := exists_comp_powerTangent (D := D) w hw hv
    have hg := L.integrable_comp (integrable_indicator_iff hA |>.1 hint)
    simp only [w, hL] at hg
    refine congrArg (fun t : ℝ => ((frameConstant n k K m * (w * t) : ℝ) : ℂ)) ?_
    exact (headValue F D e v).toContinuousLinearMap.integral_comp_comm hg

/-- **The integral of a product with any forms on the first points** is a constant times the
integral over tuples of their product with the fibre integral. -/
theorem configurationIntegral_headIntegrand {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M']
    [CompactSpace M'] (oM' : Manifold.Orientation (𝓡∂ (n + 1)) M')
    (hF : IsConfigurationIntegrable oM oN (headIntegrand R F)) :
    IsConfigurationIntegrable oM' oN (fun _ y (w : Fin (0 * (n + 1) + k * n) →
        ConfigurationVector n 0 k) =>
      (wedgeValue (F y ++ [⟨D, fibreForm oM oN R D y⟩]) (fun a => (w a).2) : ℂ)) ∧
      configurationIntegral oM oN (headIntegrand R F) = (frameConstant n k K m : ℂ) *
        configurationIntegral oM' oN (fun _ y (w : Fin (0 * (n + 1) + k * n) →
            ConfigurationVector n 0 k) =>
          (wedgeValue (F y ++ [⟨D, fibreForm oM oN R D y⟩]) (fun a => (w a).2) : ℂ)) := by
  classical
  have := sigmaFinite_volume_tuple k n
  have := sigmaFinite_volume_configuration (n := n) (K := K) (m := m)
  set T : (Fin 0 → M') → (Fin k → N) → (Fin (0 * (n + 1) + k * n) →
      ConfigurationVector n 0 k) → ℂ := fun _ y w =>
    (wedgeValue (F y ++ [⟨D, fibreForm oM oN R D y⟩]) (fun a => (w a).2) : ℂ)
  obtain ⟨SA, hSA, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n K m M N
  obtain ⟨SB, hSB, -⟩ := _root_.BVBFV.exists_finset_partitionWeight n 0 k M' N
  set cut : (Fin k → N) → (Fin K → M) × (Fin m → N) →
      PowerVector n k × ConfigurationVector n K m → ℂ := fun e ce =>
    (seamJoin ⁻¹' configurationTarget ce.1 (Fin.append e ce.2)).indicator fun z =>
      configurationIntegrand oM oN (headIntegrand R F) ce.1 (Fin.append e ce.2) (seamJoin z)
  have hcut : ∀ e ce, Integrable (cut e ce) (volume.prod volume) := fun e ce =>
    ((measurePreserving_seamJoin.integrableOn_comp_preimage measurableEmbedding_seamJoin).2
      (hF.2 ce.1 (Fin.append e ce.2))).integrable_indicator measurableSet_splitTarget
  have hcutint : ∀ e ce, ∫ z, cut e ce z ∂(volume.prod volume) =
      ∫ u in configurationTarget ce.1 (Fin.append e ce.2),
        configurationIntegrand oM oN (headIntegrand R F) ce.1 (Fin.append e ce.2) u := fun e ce => by
    rw [integral_indicator measurableSet_splitTarget,
      measurePreserving_seamJoin.setIntegral_preimage_emb measurableEmbedding_seamJoin]
  set G : (Fin k → N) → PowerVector n k → ℂ := fun e v =>
    ((seamWeight oN e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
      headValue F D e v (fibreForm oM oN R D fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) : ℝ) : ℂ)
  have hG : ∀ e, (powerTarget e).indicator (G e) =ᵐ[volume] fun v =>
      ((frameConstant n k K m)⁻¹ : ℂ) * ∑ ce ∈ SA, ∫ u, cut e ce (v, u) := fun e => by
    filter_upwards [(eventually_all_finset SA).2 fun (ce : (Fin K → M) × (Fin m → N)) _ =>
      ae_setIntegral_headValue (c := ce.1) (e := e) (e' := ce.2) hq hR] with v hv
    by_cases hmem : v ∈ powerTarget e
    · simp only [cut]
      rw [indicator_of_mem hmem, Finset.sum_congr rfl fun ce hce => hv ce hce hmem]
      simp only [G, fibreForm_eq_sum hSA, map_sum]
      push_cast
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (frameConstant_ne_zero n k K m))]
      simp
    · rw [indicator_of_notMem hmem, Finset.sum_eq_zero fun ce _ => ?_, mul_zero]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun u => indicator_of_notMem ?_ _)
      exact fun h => hmem ((seamJoin_mem_configurationTarget v u).1 h).1
  have hGint : ∀ e, Integrable ((powerTarget e).indicator (G e)) volume := fun e =>
    ((integrable_finsetSum SA fun ce _ => (hcut e ce).integral_prod_left).const_mul _).congr
      (hG e).symm
  have hG0 : ∀ (c₀ : Fin 0 → M') e, configurationIntegrand oM' oN T c₀ e =
      fun u => G e u.2 := fun c₀ e => by
    funext u
    simp only [configurationIntegrand, T, G, headValue, LinearMap.coe_mk, AddHom.coe_mk,
      _root_.BVBFV.snd_configurationFrame_eq, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      seamWeight, configurationSign]
    push_cast
    ring
  have hint : IsConfigurationIntegrable oM' oN T := by
    refine ⟨(Supplements.isTopForm_wedgeValue_snd _).isConfigurationForm, fun c₀ e => ?_⟩
    rw [hG0, configurationTarget_eq_powerTarget]
    refine (integrable_indicator_iff ?_).1 ?_
    · exact measurableSet_powerTarget.preimage measurable_snd
    · exact ((hGint e).comp_snd (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))))).congr
        (Eventually.of_forall fun u => rfl)
  refine ⟨hint, ?_⟩
  have hrhs : configurationIntegral oM' oN T =
      ∑ ce₀ ∈ SB, ∫ v, (powerTarget ce₀.2).indicator (G ce₀.2) v := by
    rw [_root_.BVBFV.configurationIntegral_eq_sum hint hSB]
    refine Finset.sum_congr rfl fun ce₀ _ => ?_
    rw [hG0, configurationTarget_eq_powerTarget, _root_.BVBFV.setIntegral_snd,
      integral_indicator measurableSet_powerTarget]
  have hlhs : configurationIntegral oM oN (headIntegrand R F) =
      ∑ p ∈ SB ×ˢ SA, ∫ z, cut p.1.2 p.2 z ∂(volume.prod volume) := by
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
    · exact Finset.sum_congr rfl fun p _ => (hcutint p.1.2 p.2).symm
    · rintro ⟨c, e⟩ h
      obtain ⟨⟨e₁, e₂⟩, rfl⟩ := (Fin.appendEquiv k m).surjective e
      obtain ⟨c₀, -⟩ : ∃ c₀ : Fin 0 → M', True := ⟨fun v => v.elim0, trivial⟩
      have hp : ∀ x : Fin K → M, ∀ y : Fin (k + m) → N,
          partitionWeight (n := n) (c, Fin.append e₁ e₂) x y = 0 := fun x y => by
        by_cases hA : (c, e₂) ∈ SA
        · have hB : (c₀, e₁) ∉ SB := fun hB =>
            h (Finset.mem_image.2 ⟨((c₀, e₁), c, e₂), Finset.mem_product.2 ⟨hB, hA⟩, rfl⟩)
          have h0 := hSB _ hB (fun v => v.elim0) fun r => y (Fin.castAdd m r)
          simp only [partitionWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h0
          simp [partitionWeight, Fin.prod_univ_add, h0]
        · have h0 := hSA _ hA x fun r => y (Fin.natAdd k r)
          simp only [partitionWeight, mul_eq_zero] at h0
          rcases h0 with h0 | h0 <;> simp [partitionWeight, Fin.prod_univ_add, h0]
      exact hp
  rw [hlhs, hrhs, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ce₀ _ => ?_
  rw [Finset.sum_congr rfl fun ce _ => integral_prod _ (hcut ce₀.2 ce),
    ← integral_finsetSum _ fun ce _ => (hcut ce₀.2 ce).integral_prod_left,
    integral_congr_ae (hG ce₀.2), integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (frameConstant_ne_zero n k K m)), one_mul]

end QuantisationTheory.BVBFV

end

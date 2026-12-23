/-
The fibre integrands of a piece are integrable over almost every tuple of seam points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Pullback

/-!
# Integrable fibres over seam points

If the products of a list `R` of forms on configurations with all smooth forms at the first `k`
boundary points are integrable, then for almost every tuple of coordinates of points of a seam the
weighted contraction of `R` at the images of the points is integrable over the other points.  So
the fibre integral of `R` pulled back to the seam is an integral almost everywhere.

## Main results

* `QuantisationTheory.BVBFV.ae_integrableOn_fibreValue_seam`
-/

open MeasureTheory Module Set Function Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open _root_.BVBFV (HomForm PowerVector ConfigurationVector configurationTarget powerTangent
  IsConfigurationIntegrable)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A set on which an injective map with non-singular differentials has null image is null. -/
theorem measure_eq_zero_of_image_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : InjOn f s)
    (hdet : ∀ x ∈ s, (f' x).det ≠ 0) (h : μ (f '' s) = 0) : μ s = 0 := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hs hf' hinj,
    lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin μ hs hf')] at h
  have hfalse : ∀ᵐ x ∂μ.restrict s, False := by
    filter_upwards [h, ae_restrict_mem hs] with x hx hxs
    exact absurd (ENNReal.ofReal_eq_zero.1 hx) (not_le.2 (abs_pos.2 (hdet x hxs)))
  rw [ae_iff] at hfalse
  simpa using hfalse

variable {n k K m : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {R : (Fin K → M) → (Fin (k + m) → N) → List (HomForm (ConfigurationVector n K (k + m)))}
  {D : ℕ} {c : Fin K → M} {e' : Fin m → N}

/-- At almost all coordinates of tuples in a product of charts with weight the fibre integrand is
integrable. -/
theorem ae_integrableOn_fibreValue
    (hR : ∀ (q : Fin k → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) → IsConfigurationIntegrable oM oN (frontIntegrand R θ))
    (b : Fin k → N) :
    ∀ᵐ v : PowerVector n k, v ∈ powerTarget b →
      seamWeight oN b (fun r => (extChartAt (𝓡 n) (b r)).symm (v r)) ≠ 0 →
      IntegrableOn (fibreValue oM oN R D c e' fun r => (extChartAt (𝓡 n) (b r)).symm (v r))
        (fibreTarget c e' fun r => (extChartAt (𝓡 n) (b r)).symm (v r)) := by
  have := sigmaFinite_volume_tuple k n
  have := sigmaFinite_volume_configuration (n := n) (K := K) (m := m)
  have hΦ := ((integrableOn_fibreValue (c := c) (e := b) (e' := e') (D := D)
    hR).integrable_indicator measurableSet_splitTarget).prod_right_ae
  refine hΦ.mono fun v hint hv hw => ?_
  set s : Fin k → N := fun r => (extChartAt (𝓡 n) (b r)).symm (v r)
  have hslice : Prod.mk v ⁻¹' (seamJoin ⁻¹' configurationTarget c (Fin.append b e')) =
      fibreTarget (n := n) c e' s :=
    Set.ext fun u => (seamJoin_mem_configurationTarget v u).trans (and_iff_right hv)
  have hA : MeasurableSet (fibreTarget (n := n) c e' s) :=
    hslice ▸ measurableSet_splitTarget.preimage measurable_prodMk_left
  have hind : ∀ {F : Type} [Zero F] (f : PowerVector n k × ConfigurationVector n K m → F) u,
      (seamJoin ⁻¹' configurationTarget c (Fin.append b e')).indicator f (v, u) =
        (fibreTarget (n := n) c e' s).indicator (fun u => f (v, u)) u := fun f u => by
    rw [← hslice, ← Set.indicator_comp_right]
    rfl
  simp only [hind] at hint
  obtain ⟨L, hL⟩ := exists_comp_powerTangent (D := D) _ hw hv
  have hg := L.integrable_comp ((integrable_indicator_iff hA).1 hint)
  simp only [s, hL] at hg
  exact hg

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 n) S}
  {σ : S → N} {ε : ℝ}

omit [T2Space N] [CompactSpace N] [T2Space S] [CompactSpace S] in
/-- Coordinates of seam tuples whose images have coordinates in a null set form a null set. -/
theorem IsSeamMap.measure_seamPreimage_eq_zero (h : IsSeamMap oS oN σ ε) (e : Fin k → S)
    (b : Fin k → N) {Z : Set (PowerVector n k)} (hZ : volume Z = 0) :
    volume {v : PowerVector n k | (∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target ∧
      σ ((extChartAt (𝓡 n) (e r)).symm (v r)) ∈ (extChartAt (𝓡 n) (b r)).source) ∧
      (fun r => seamTransition σ (e r) (b r) (v r)) ∈ Z} = 0 := by
  obtain ⟨Z', hZZ', hZ'm, hZ'⟩ := exists_measurable_superset_of_null hZ
  set φ : PowerVector n k → PowerVector n k := fun v r => seamTransition σ (e r) (b r) (v r)
  set O : Set (PowerVector n k) := {v | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target ∧
    σ ((extChartAt (𝓡 n) (e r)).symm (v r)) ∈ (extChartAt (𝓡 n) (b r)).source}
  refine measure_mono_null (show _ ⊆ O ∩ φ ⁻¹' Z' from fun v hv => ⟨hv.1, hZZ' hv.2⟩) ?_
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun r => ?_
    have hr : IsOpen ((extChartAt (𝓡 n) (e r)).target ∩
        σ ∘ (extChartAt (𝓡 n) (e r)).symm ⁻¹' (extChartAt (𝓡 n) (b r)).source) :=
      (h.smooth.continuous.comp_continuousOn
        (continuousOn_extChartAt_symm (e r))).isOpen_inter_preimage
          (isOpen_extChartAt_target (e r)) (isOpen_extChartAt_source (I := 𝓡 n) (b r))
    exact hr.preimage (continuous_apply (A := fun _ : Fin k => EuclideanSpace ℝ (Fin n)) r)
  have hd : ∀ v ∈ O, HasFDerivAt φ (ContinuousLinearMap.pi fun r =>
      (seamTransitionDeriv σ (e r) (b r) (v r)).comp (ContinuousLinearMap.proj r)) v :=
    fun v hv => hasFDerivAt_pi.2 fun r => HasFDerivAt.comp
      (g := seamTransition σ (e r) (b r)) (f := fun w : PowerVector n k => w r) v
      (h.hasFDerivAt_seamTransition (hv r).1 (hv r).2) (hasFDerivAt_apply (𝕜 := ℝ) r v)
  have hφ : ContinuousOn φ O := fun v hv => (hd v hv).continuousAt.continuousWithinAt
  have hmeas : MeasurableSet (O ∩ φ ⁻¹' Z') := by
    have hr := hφ.domRestrict.measurable hZ'm
    have := hO.measurableSet.subtype_image hr
    rwa [show Subtype.val '' (O.domRestrict φ ⁻¹' Z') = O ∩ φ ⁻¹' Z' from by
      ext v; simp [Set.domRestrict, and_comm]] at this
  refine measure_eq_zero_of_image_null volume hmeas
    (fun v hv => (hd v hv.1).hasFDerivWithinAt) ?_ ?_
    (measure_mono_null (image_subset_iff.2 fun v hv => hv.2) hZ')
  · intro v hv v' hv' heq
    funext r
    have h1 := congrFun heq r
    simp only [φ, seamTransition] at h1
    exact (extChartAt (𝓡 n) (e r)).symm.injOn (hv.1 r).1 (hv'.1 r).1
      (h.injective ((extChartAt (𝓡 n) (b r)).injOn (hv.1 r).2 (hv'.1 r).2 h1))
  · intro v hv
    show LinearMap.det (LinearMap.pi fun r =>
      (seamTransitionDeriv σ (e r) (b r) (v r)).toLinearMap.comp (LinearMap.proj r)) ≠ 0
    rw [LinearMap.det_pi]
    exact Finset.prod_ne_zero_iff.2 fun r _ =>
      h.det_seamTransitionDeriv_ne_zero (hv.1 r).1 (hv.1 r).2

omit [T2Space S] [CompactSpace S] in
/-- **The fibre integrand is integrable over almost every tuple of seam points.** -/
theorem ae_integrableOn_fibreValue_seam (h : IsSeamMap oS oN σ ε)
    (hR : ∀ (q : Fin k → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ),
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) → IsConfigurationIntegrable oM oN (frontIntegrand R θ))
    (e : Fin k → S) :
    ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
      IntegrableOn (fibreValue oM oN R D c e'
          (σ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
        (fibreTarget c e' (σ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))) := by
  classical
  obtain ⟨SN, -, hSN⟩ := _root_.BVBFV.exists_finset_partitionWeight n 0 k M N
  set Z : (Fin k → N) → Set (PowerVector n k) := fun b => {w | w ∈ powerTarget b ∧
    seamWeight oN b (fun r => (extChartAt (𝓡 n) (b r)).symm (w r)) ≠ 0 ∧
    ¬IntegrableOn (fibreValue oM oN R D c e' fun r => (extChartAt (𝓡 n) (b r)).symm (w r))
      (fibreTarget c e' fun r => (extChartAt (𝓡 n) (b r)).symm (w r))}
  have hZ : ∀ b, volume (Z b) = 0 := fun b => by
    refine measure_mono_null ?_ (ae_iff.1
      (ae_integrableOn_fibreValue (c := c) (e' := e') (D := D) hR b))
    exact fun w hw hh => hw.2.2 (hh hw.1 hw.2.1)
  have hbad : ∀ᵐ v : PowerVector n k, ∀ b ∈ SN, ¬((∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target ∧
      σ ((extChartAt (𝓡 n) (e r)).symm (v r)) ∈ (extChartAt (𝓡 n) (b.2 r)).source) ∧
      (fun r => seamTransition σ (e r) (b.2 r) (v r)) ∈ Z b.2) :=
    (eventually_all_finset SN).2 fun b _ =>
      measure_eq_zero_iff_ae_notMem.1 (h.measure_seamPreimage_eq_zero e b.2 (hZ b.2))
  filter_upwards [hbad] with v hv hmem
  set y := σ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r) with hy
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ SN, _root_.BVBFV.partitionWeight (n := n) b b.1 y ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨b₀, hb₀⟩ : SN.Nonempty := Finset.nonempty_of_sum_ne_zero
      (by rw [hSN (fun v => v.elim0) y]; exact one_ne_zero)
    have h1 := hSN b₀.1 y
    rw [Finset.sum_eq_zero fun b hb => ?_] at h1
    · exact zero_ne_one h1
    · rw [← hall b hb]
      exact congrArg (fun x => _root_.BVBFV.partitionWeight (n := n) b x y)
        (funext fun v => v.elim0)
  have hsrc : ∀ r, y r ∈ (extChartAt (𝓡 n) (b.2 r)).source := fun r => by
    exact (by_contra fun hn => hb0 (_root_.BVBFV.partitionWeight_eq_zero hn) :
      _root_.BVBFV.IsInCharts (n := n) b.1 b.2 b.1 y).2 r
  have hpt : (fun r => (extChartAt (𝓡 n) (b.2 r)).symm
      (seamTransition σ (e r) (b.2 r) (v r))) = y :=
    funext fun r => (extChartAt (𝓡 n) (b.2 r)).left_inv (hsrc r)
  by_contra hno
  refine hv b hb ⟨fun r => ⟨hmem.1 r, hsrc r⟩, ⟨fun r => (extChartAt (𝓡 n) (b.2 r)).map_source
    (hsrc r), ?_⟩, ?_, ?_⟩
  · show Injective fun r => (extChartAt (𝓡 n) (b.2 r)).symm
      (seamTransition σ (e r) (b.2 r) (v r))
    rw [hpt]
    exact h.injective.comp hmem.2
  · rw [hpt]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.1
      (right_ne_zero_of_mul hb0) |> Finset.prod_ne_zero_iff.2) ?_
    refine Finset.prod_ne_zero_iff.2 fun r _ => ?_
    unfold Manifold.frameSign
    split_ifs <;> norm_num
  · rwa [hpt]

end QuantisationTheory.BVBFV

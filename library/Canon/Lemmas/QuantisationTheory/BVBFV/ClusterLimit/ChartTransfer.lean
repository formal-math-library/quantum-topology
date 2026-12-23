/-
Limits in a chart at a seam transferred to the coordinates of configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ChangeOfChart
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ChartLimit
import Mathlib.Topology.TietzeExtension

/-!
# From a chart at a seam to configurations

Coordinates of configurations are defined on compact sets which need not be neighbourhoods: at
points on the boundary they are relative ones.  Limits pass to them along an injective
differentiable map of the compact set, and so the limit in a chart at a seam gives one near a
configuration.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsLimitOn.of_coordinates`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_limit_nhds`
-/

open MeasureTheory Module Filter Set Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Coordinates

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [μ.IsAddHaarMeasure]
  {f g : ℝ → Z → ℝ} {f₀ g₀ : Z → ℝ} {s : Set Z} {Φ : Z → Z} {Φ' : Z → Z →L[ℝ] Z} {O W : Set Z}
  (hs : IsCompact s) (hΦ : ∀ z ∈ s, HasFDerivWithinAt Φ (Φ' z) s z) (hinj : InjOn Φ s)

include hs hΦ hinj in
/-- **Limits from coordinates on a compact set.** -/
theorem IsLimitOn.of_coordinates (hf : ∀ᶠ t in 𝓝[>] 0, ∀ z ∈ s, |(Φ' z).det| * g t (Φ z) = f t z)
    (hf₀ : ∀ z ∈ s, |(Φ' z).det| * g₀ (Φ z) = f₀ z) (hg : ∀ᶠ t in 𝓝[>] 0, support (g t) ⊆ Φ '' s)
    (hg₀ : support g₀ ⊆ Φ '' s) (hW : IsOpen W) (h : IsLimitOn μ g g₀ W)
    (hO : MapsTo Φ (O ∩ s) W) :
    IsLimitOn μ (fun t => s.indicator (f t)) (s.indicator f₀) O := by
  intro θ hθ hc hsub
  have hcont : ContinuousOn Φ s := fun z hz => (hΦ z hz).continuousWithinAt
  set T := Φ '' (tsupport θ ∩ s)
  have hT : IsCompact T := (hc.inter hs).image_of_continuousOn (hcont.mono inter_subset_right)
  have hTW : T ⊆ W := image_subset_iff.2 fun z hz => hO ⟨hsub hz.1, hz.2⟩
  -- the function on the coordinates
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  set e : s ≃ₜ Φ '' s := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn Φ s hinj)
    ((hcont.domRestrict).subtype_mk fun z => mem_image_of_mem Φ z.2)
  have he : ∀ z (hz : z ∈ s), e.symm ⟨Φ z, mem_image_of_mem Φ hz⟩ = ⟨z, hz⟩ := fun z hz =>
    e.symm_apply_eq.2 (Subtype.ext rfl)
  obtain ⟨χ₁, hχ₁⟩ := ContinuousMap.exists_restrict_eq (hs.image_of_continuousOn hcont).isClosed
    (⟨fun w => θ (e.symm w).1, by fun_prop⟩ : C(Φ '' s, ℝ))
  obtain ⟨L, hL, hTL, hLW⟩ := exists_compact_between hT hW hTW
  obtain ⟨κ, hκ1, hκ0, -, -⟩ := exists_continuous_one_zero_of_isCompact hT
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hTL)
  set χ : Z → ℝ := fun w => χ₁ w * κ w
  have hsupp : support χ ⊆ L := fun w hw => interior_subset (s := L) (not_not.1 fun hn =>
    (mul_ne_zero_iff.1 hw).2 (hκ0 hn))
  have hts : tsupport χ ⊆ L := closure_minimal hsupp hL.isClosed
  have hval : ∀ z ∈ s, χ (Φ z) = θ z := fun z hz => by
    have h1 : χ₁ (Φ z) = θ z := by
      have h2 := congrArg (fun c : C(Φ '' s, ℝ) => c ⟨Φ z, mem_image_of_mem Φ hz⟩) hχ₁
      simpa [he z hz] using h2
    by_cases h0 : θ z = 0
    · simp [χ, h1, h0]
    · simp [χ, h1, hκ1 (mem_image_of_mem Φ ⟨subset_tsupport θ h0, hz⟩)]
  have key : ∀ F G : Z → ℝ, (∀ z ∈ s, |(Φ' z).det| * G (Φ z) = F z) → support G ⊆ Φ '' s →
      ∫ w, χ w * G w ∂μ = ∫ z, θ z * s.indicator F z ∂μ := fun F G hFG hG => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ '' s) (fun w hw => by
        rw [notMem_support.1 fun h' => hw (hG h'), mul_zero]),
      integral_image_eq_integral_abs_det_fderiv_smul μ hs.measurableSet hΦ hinj,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
        (f := fun z => θ z * s.indicator F z) (fun z hz => by simp [hz])]
    refine setIntegral_congr_fun hs.measurableSet fun z hz => ?_
    simp [hval z hz, hz, ← hFG z hz, mul_left_comm]
  refine (((h χ (χ₁.continuous.mul κ.continuous) (hL.of_isClosed_subset (isClosed_tsupport _) hts)
    (hts.trans hLW)).congr' ((hf.and hg).mono fun t ht => key _ _ ht.1 ht.2)).mono_right ?_)
  rw [key _ _ hf₀ hg₀]

include hs hΦ hinj in
/-- Integrability passes along the coordinates. -/
theorem integrableOn_of_coordinates {F G : Z → ℝ} (hO : IsOpen O)
    (hFG : ∀ z ∈ s, |(Φ' z).det| * G (Φ z) = F z) (h : IntegrableOn G (Φ '' (O ∩ s)) μ) :
    IntegrableOn (s.indicator F) O μ := by
  have hm : MeasurableSet (O ∩ s) := hO.measurableSet.inter hs.measurableSet
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hm
    (fun z hz => (hΦ z hz.2).mono inter_subset_right) (hinj.mono inter_subset_right)] at h
  rw [IntegrableOn, integrable_indicator_iff hs.measurableSet, IntegrableOn,
    Measure.restrict_restrict hs.measurableSet, inter_comm]
  exact h.congr_fun (fun z hz => hFG z hz.2) hm

end Coordinates

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q : Type*} [Fintype V]
  {l : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} {e : EuclideanSpace ℝ (Fin (n + 1))}
  (μ : Measure ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)) [μ.IsAddHaarMeasure]
  {b : Basis (Fin N) ℝ ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)}

/-- **The limit near a configuration** from the flat limits in a chart at it: the functions
vanish off `A`, of which `s` is a neighbourhood at `u`, and are read on `s` as factor products. -/
theorem exists_limit_nhds (he : l e = 1) (cls : V → Q) {ι : Type} {L : List ι} {q : ι → ℕ}
    {η : ∀ i, ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →
      (((V → EuclideanSpace ℝ (Fin (n + 1))) × E) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}
    {f : ℝ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E → ℝ}
    {f₀ g₀ : (V → EuclideanSpace ℝ (Fin (n + 1))) × E → ℝ}
    {A s U : Set ((V → EuclideanSpace ℝ (Fin (n + 1))) × E)}
    {u : (V → EuclideanSpace ℝ (Fin (n + 1))) × E}
    (hfA : ∀ t, support (f t) ⊆ A) (hf₀A : support f₀ ⊆ A) (hs : IsCompact s) (hsA : s ∈ 𝓝[A] u)
    (hu : u ∈ s) {Φ : _ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E}
    {Φ' : _ → (V → EuclideanSpace ℝ (Fin (n + 1))) × E →L[ℝ]
      (V → EuclideanSpace ℝ (Fin (n + 1))) × E}
    (hΦ : ∀ z ∈ s, HasFDerivWithinAt Φ (Φ' z) s z) (hinj : InjOn Φ s)
    (hf : ∀ᶠ t in 𝓝[>] 0, ∀ z ∈ s, |(Φ' z).det| * factorValue L q η b t (Φ z) = f t z)
    (hf₀ : ∀ z ∈ s, |(Φ' z).det| * g₀ (Φ z) = f₀ z)
    (hg : ∀ᶠ t in 𝓝[>] 0, support (factorValue L q η b t) ⊆ Φ '' s) (hg₀ : support g₀ ⊆ Φ '' s)
    (hU : IsOpen U) (huU : Φ u ∈ U)
    (hm : ∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (factorValue L q η b h) μ)
    (hoff : ∀ z ∈ U, seamSet l z = ∅ → ∃ W ∈ 𝓝 z, IntegrableOn g₀ W μ ∧
      ∀ᶠ h in 𝓝[>] 0, EqOn (factorValue L q η b h) g₀ W)
    (hseam : ∀ z ∈ U, (seamSet l z).Nonempty → HasFlatLimit l e cls b L q η z) :
    ∃ O, IsOpen O ∧ u ∈ O ∧ (∀ᶠ h in 𝓝[>] 0, IntegrableOn (f h) O μ) ∧ IntegrableOn f₀ O μ ∧
      IsLimitOn μ f f₀ O := by
  have hcont : ContinuousOn Φ s := fun z hz => (hΦ z hz).continuousWithinAt
  obtain ⟨K, hK, huK, hKU⟩ := exists_compact_between (isCompact_singleton (x := Φ u)) hU
    (singleton_subset_iff.2 huU)
  obtain ⟨O₁, hO₁, hO₁A⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hsA
  obtain ⟨O₂, hO₂, hO₂K⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((hcont u hu).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds (huK (mem_singleton _))))
  set O := interior (O₁ ∩ O₂)
  have hO : MapsTo Φ (O ∩ s) (interior K) := fun z hz => hO₂K ⟨(interior_subset hz.1).2, hz.2⟩
  have heq : ∀ {F : (V → EuclideanSpace ℝ (Fin (n + 1))) × E → ℝ}, support F ⊆ A →
      EqOn (s.indicator F) F O := fun {F} hF z hz => by
    by_cases hzs : z ∈ s
    · simp [hzs]
    · rw [indicator_of_notMem hzs]
      exact (notMem_support.1 fun h => hzs (hO₁A ⟨(interior_subset hz).1, hF h⟩)).symm
  obtain ⟨hint, hint₀⟩ := eventually_integrableOn_of_flatLimits he μ hm hoff hseam hK hKU
  have himg : Φ '' (O ∩ s) ⊆ K :=
    image_subset_iff.2 fun z hz => show Φ z ∈ K from interior_subset (hO hz)
  refine ⟨O, isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem hO₁ hO₂), ?_,
    (integrableOn_of_coordinates hs hΦ hinj isOpen_interior hf₀ (hint₀.mono_set himg)).congr_fun
      (heq hf₀A) isOpen_interior.measurableSet, ?_⟩
  · filter_upwards [hint, hf] with t ht hft
    exact (integrableOn_of_coordinates hs hΦ hinj isOpen_interior hft
      (ht.mono_set himg)).congr_fun (heq (hfA t)) isOpen_interior.measurableSet
  · intro θ hθ hc hsub
    have h := IsLimitOn.of_coordinates hs hΦ hinj hf hf₀ hg hg₀ isOpen_interior
      (fun χ hχ hχc hχs => isLimitOn_of_flatLimits he μ hm hoff hseam hU χ hχ hχc
        (hχs.trans (interior_subset.trans hKU))) hO θ hθ hc hsub
    have hrw : ∀ {F : (V → EuclideanSpace ℝ (Fin (n + 1))) × E → ℝ}, support F ⊆ A →
        (fun z => θ z * s.indicator F z) = fun z => θ z * F z := fun {F} hF => funext fun z => by
      by_cases hz : z ∈ tsupport θ
      · rw [heq hF (hsub hz)]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    simpa only [hrw (hfA _), hrw hf₀A] using h

end QuantisationTheory.BVBFV.ClusterLimit

end

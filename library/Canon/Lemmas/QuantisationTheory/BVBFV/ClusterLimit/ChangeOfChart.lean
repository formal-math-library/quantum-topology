/-
Limits of integrals under changes of coordinates, and from local to global.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.LimitInduction
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.UrysohnsLemma

/-!
# Limits in other coordinates

Convergence of integrals against continuous functions with compact support passes along an
injective differentiable map with the absolute value of its Jacobian, and if it holds near every
point of a compact set outside which the functions vanish, the integrals themselves converge.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsLimitOn.image`
* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_integral_of_local`
-/

open MeasureTheory Filter Set Function
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [μ.IsAddHaarMeasure]

/-- **Limits in other coordinates.** -/
theorem IsLimitOn.image {f : ℝ → Z → ℝ} {f₀ : Z → ℝ} {W : Set Z} (hW : IsOpen W) {Ψ : Z → Z}
    {Ψ' : Z → Z →L[ℝ] Z} (hΨ : ∀ z ∈ W, HasFDerivWithinAt Ψ (Ψ' z) W z) (hinj : InjOn Ψ W)
    (hopen : ∀ O ⊆ W, IsOpen O → IsOpen (Ψ '' O))
    (h : IsLimitOn μ (fun t z => |(Ψ' z).det| * f t (Ψ z)) (fun z => |(Ψ' z).det| * f₀ (Ψ z)) W) :
    IsLimitOn μ f f₀ (Ψ '' W) := by
  intro θ hθ hc hsub
  have hcont : ContinuousOn Ψ W := fun z hz => (hΨ z hz).continuousWithinAt
  set χ := W.indicator (θ ∘ Ψ)
  have hT : IsCompact (W ∩ Ψ ⁻¹' tsupport θ) := by
    refine isCompact_of_finite_subcover fun {α} O hO hcov => ?_
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun a => Ψ '' (O a ∩ W))
      (fun a => hopen _ inter_subset_right ((hO a).inter hW)) fun x hx => by
        obtain ⟨z, hzW, rfl⟩ := hsub hx
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov ⟨hzW, hx⟩)
        exact mem_iUnion.2 ⟨a, z, ⟨ha, hzW⟩, rfl⟩
    refine ⟨t, fun z hz => ?_⟩
    obtain ⟨a, ha, z', ⟨hz'O, hz'W⟩, hz'⟩ := mem_iUnion₂.1 (ht hz.2)
    exact mem_iUnion₂.2 ⟨a, ha, hinj hz'W hz.1 hz' ▸ hz'O⟩
  have hsupp : support χ ⊆ W ∩ Ψ ⁻¹' tsupport θ := fun z hz => by
    by_cases hzW : z ∈ W
    · exact ⟨hzW, subset_tsupport θ (by simpa [χ, hzW] using hz)⟩
    · simp [χ, hzW] at hz
  have htsupp : tsupport χ ⊆ W ∩ Ψ ⁻¹' tsupport θ :=
    closure_minimal hsupp hT.isClosed
  have hχ : Continuous χ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · exact ((hθ.comp_continuousOn hcont).continuousAt
        (hW.mem_nhds (htsupp hz).1)).congr (eventually_of_mem (hW.mem_nhds (htsupp hz).1)
          fun w hw => (indicator_of_mem hw _).symm)
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        ((isClosed_tsupport χ).isOpen_compl.eventually_mem hz |>.mono fun w hw =>
          (image_eq_zero_of_notMem_tsupport hw).symm)
  have key : ∀ g : Z → ℝ, ∫ z, χ z * (|(Ψ' z).det| * g (Ψ z)) ∂μ = ∫ x, θ x * g x ∂μ := fun g => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) (fun z hz => by simp [χ, hz]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ψ '' W) (f := fun x => θ x * g x)
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h' => hx (hsub h')]),
      integral_image_eq_integral_abs_det_fderiv_smul μ hW.measurableSet hΨ hinj]
    refine setIntegral_congr_fun hW.measurableSet fun z hz => ?_
    simp [χ, hz, mul_left_comm]
  refine (((h χ hχ (hT.of_isClosed_subset (isClosed_tsupport χ) htsupp)
    (htsupp.trans inter_subset_left)).congr fun t => key (f t)).mono_right ?_)
  rw [key f₀]

omit [μ.IsAddHaarMeasure] in
/-- **From local to global**: functions zero outside a compact set whose integrals converge near
each of its points, where they are integrable, have converging integrals. -/
theorem tendsto_integral_of_local {f : ℝ → Z → ℝ} {f₀ : Z → ℝ} {K : Set Z} (hK : IsCompact K)
    (hsupp : ∀ t, support (f t) ⊆ K) (hsupp₀ : support f₀ ⊆ K)
    (hloc : ∀ z ∈ K, ∃ O, IsOpen O ∧ z ∈ O ∧ (∀ᶠ t in 𝓝[>] 0, IntegrableOn (f t) O μ) ∧
      IntegrableOn f₀ O μ ∧ IsLimitOn μ f f₀ O) :
    (∀ᶠ t in 𝓝[>] 0, Integrable (f t) μ) ∧ Integrable f₀ μ ∧
      Tendsto (fun t => ∫ z, f t z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, f₀ z ∂μ)) := by
  choose! O hOo hzO hf hf₀ hlim using hloc
  obtain ⟨T, hT, hcov⟩ := hK.elim_nhds_subcover O fun z hz => (hOo z hz).mem_nhds (hzO z hz)
  have hint : ∀ {g : Z → ℝ}, support g ⊆ K → (∀ z ∈ T, IntegrableOn g (O z) μ) → Integrable g μ :=
    fun hg hi =>
      (((integrableOn_finset_iUnion).2 hi).mono_set hcov).integrable_of_forall_notMem_eq_zero
      fun x hx => notMem_support.1 fun h => hx (hg h)
  have hev : ∀ᶠ t in 𝓝[>] 0, Integrable (f t) μ :=
    ((Finset.eventually_all T).2 fun z hz => hf z (hT z hz)).mono fun t ht => hint (hsupp t) ht
  have h₀ : Integrable f₀ μ := hint hsupp₀ fun z hz => hf₀ z (hT z hz)
  refine ⟨hev, h₀, ?_⟩
  have hL : IsLimitOn μ f f₀ univ := by
    refine IsLimitOn.of_forall_nhds (hev.mono fun t ht => ht.locallyIntegrable)
      h₀.locallyIntegrable fun z _ => ?_
    by_cases hz : z ∈ K
    · exact ⟨O z, hOo z hz, hzO z hz, hlim z hz⟩
    · refine ⟨Kᶜ, hK.isClosed.isOpen_compl, hz, fun θ hθ _ hsub => ?_⟩
      have h0 : ∀ g : Z → ℝ, support g ⊆ K → ∀ x, θ x * g x = 0 := fun g hg x => by
        by_cases hx : x ∈ K
        · simp [image_eq_zero_of_notMem_tsupport fun h => hsub h hx]
        · simp [notMem_support.1 fun h => hx (hg h)]
      simp [h0 _ (hsupp _), h0 _ hsupp₀]
  obtain ⟨θ, hθone, -, hθc, -⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (disjoint_empty K)
  have hmul : ∀ g : Z → ℝ, support g ⊆ K → (fun x => θ x * g x) = g :=
    fun g hg => funext fun x => by
    by_cases hx : x ∈ K
    · simp [hθone hx]
    · simp [notMem_support.1 fun h => hx (hg h)]
  have h := hL θ θ.continuous hθc (subset_univ _)
  simpa only [hmul _ (hsupp _), hmul _ hsupp₀] using h

end QuantisationTheory.BVBFV.ClusterLimit

end

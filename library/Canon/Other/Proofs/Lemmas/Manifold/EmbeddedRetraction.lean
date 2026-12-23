import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth retractions onto immersed compact sets

A map of a manifold into a finite-dimensional vector space that is injective on a compact set, with
injective differential there, has a smooth left inverse near the image of the set. Near each of its
points a left inverse is given by a linear map; these are patched one after the other, each applied
to an interpolation of the point and its image under the retraction built so far.

## Main results

* `Canon.exists_retraction_of_injective_immersion`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : M → F}

/-- An immersion injective on a compact set has near each of its points a smooth left inverse. -/
private theorem exists_local_section {S : Set M} (hS : IsCompact S)
    (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ι) (hinj : InjOn ι S) [FiniteDimensional ℝ F] {p : M}
    (hp : p ∈ S) (hd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ι p)) :
    ∃ (σ : F → M) (W : Set F) (O : Set M), IsOpen W ∧ ι p ∈ W ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ σ W ∧ IsOpen O ∧
      (∀ q ∈ O, σ (ι q) = q) ∧ ∀ q ∈ S, ι q ∈ W → q ∈ O := by
  let A : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ι p
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective A.toLinearMap
    (LinearMap.ker_eq_bot.2 hd)
  let L : F →L[ℝ] E := L₀.toContinuousLinearMap
  have hLι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (L ∘ ι) := L.contDiff.contMDiff.comp hι
  have hder : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (L ∘ ι) p (L.comp A) :=
    L.hasFDerivAt.hasMFDerivAt.comp p ((hι p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L ∘ ι) p) := by
    have he : L.comp A = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL₀ v
    rw [hder.mfderiv]
    show Bijective fun v => L (A v)
    rw [show (fun v => L (A v)) = id from funext fun v => DFunLike.congr_fun he v]
    exact bijective_id
  obtain ⟨Φ, hpΦ, hΦ⟩ :=
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hLι.contMDiffOn (mem_univ p) hbij
  refine ⟨fun z => Φ.symm (L z), L ⁻¹' Φ.target ∩ (ι '' (S \ Φ.source))ᶜ, Φ.source,
    (Φ.open_target.preimage L.continuous).inter ?_, ⟨?_, ?_⟩, ?_, Φ.open_source, fun q hqs => ?_,
    fun q hqS hq => by_contra fun h => hq.2 ⟨q, ⟨hqS, h⟩, rfl⟩⟩
  · exact ((hS.diff Φ.open_source).image hι.continuous).isClosed.isOpen_compl
  · show L (ι p) ∈ Φ.target
    rw [show L (ι p) = Φ p from hΦ hpΦ]
    exact Φ.map_source hpΦ
  · rintro ⟨q, ⟨hqS, hq⟩, he⟩
    exact hq (hinj hqS hp he ▸ hpΦ)
  · exact Φ.symm.contMDiffOn_toFun.comp L.contDiff.contMDiff.contMDiffOn fun z hz => hz.1
  · show Φ.symm (L (ι q)) = q
    rw [show L (ι q) = Φ q from hΦ hqs]
    exact Φ.left_inv hqs

/-- An immersion injective on a compact set has a smooth left inverse near the image of the
set. -/
theorem exists_retraction_of_injective_immersion [Nonempty M] [FiniteDimensional ℝ F] {S : Set M}
    (hS : IsCompact S) (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ι) (hinj : InjOn ι S)
    (hd : ∀ y ∈ S, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ι y)) :
    ∃ (r : F → M) (U : Set F), IsOpen U ∧ ι '' S ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U ∧ ∀ q ∈ S, r (ι q) = q := by
  classical
  choose σ W O hW hpW hσ hO hσι hWO using fun p : S =>
    exists_local_section hS hι hinj p.2 (hd p p.2)
  choose χ hχ hχ1 hχc hχW using fun p : S =>
    exists_contDiff_bump (isCompact_singleton (x := ι p)) (hW p)
      (singleton_subset_iff.2 (hpW p))
  choose V hV1 hV hpV using fun p : S =>
    eventually_nhds_iff.1 ((nhdsSet_singleton (x := ι p)) ▸ hχ1 p)
  obtain ⟨t, ht⟩ := (hS.image hι.continuous).elim_finite_subcover V hV
    (by rintro _ ⟨p, hp, rfl⟩; exact mem_iUnion.2 ⟨⟨p, hp⟩, hpV ⟨p, hp⟩⟩)
  suffices ∀ s : Finset S, ∃ (r : F → M) (U : Set F), IsOpen U ∧
      (∀ p ∈ s, ι '' S ∩ V p ⊆ U) ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U ∧
      ∀ q ∈ S, ι q ∈ U → r (ι q) = q by
    obtain ⟨r, U, hU, hsub, hr, hrι⟩ := this t
    have hcov : ι '' S ⊆ U := fun z hz => by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht hz)
      exact hsub p hp ⟨hz, hzp⟩
    exact ⟨r, U, hU, hcov, hr, fun q hq => hrι q hq (hcov (mem_image_of_mem ι hq))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary M, ∅, isOpen_empty, by simp, by simp, by simp⟩
  | @insert p s hps IH =>
    obtain ⟨r, U, hU, hsub, hr, hrι⟩ := IH
    let mix : F → F := fun z => (1 - χ p z) • ι (r z) + χ p z • z
    have hmix : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ mix U :=
      ((contDiff_const.sub (hχ p)).contMDiff.contMDiffOn.smul (hι.comp_contMDiffOn hr)).add
        ((hχ p).contMDiff.smul contMDiff_id).contMDiffOn
    let r' : F → M := fun z => if z ∈ tsupport (χ p) then σ p (mix z) else r z
    refine ⟨r', (U \ tsupport (χ p)) ∪ (U ∩ mix ⁻¹' W p ∩ (U ∩ r ⁻¹' O p)) ∪ (V p ∩ W p),
      ?_, ?_, ?_, ?_⟩
    · exact ((hU.sdiff (isClosed_tsupport _)).union
        ((hmix.continuousOn.isOpen_inter_preimage hU (hW p)).inter
          (hr.continuousOn.isOpen_inter_preimage hU (hO p)))).union ((hV p).inter (hW p))
    · intro p' hp' z hz
      rcases Finset.mem_insert.1 hp' with rfl | hp'
      · exact .inr ⟨hz.2, hχW _ (subset_closure (by simp [hV1 _ z hz.2]))⟩
      · obtain ⟨q, hqS, rfl⟩ := hz.1
        have hzU := hsub p' hp' hz
        by_cases hs : ι q ∈ tsupport (χ p)
        · refine .inl (.inr ⟨⟨hzU, ?_⟩, hzU, ?_⟩)
          swap
          · show r (ι q) ∈ O p
            rw [hrι q hqS hzU]
            exact hWO p q hqS (hχW p hs)
          show (1 - χ p (ι q)) • ι (r (ι q)) + χ p (ι q) • ι q ∈ W p
          rw [hrι q hqS hzU, ← add_smul, sub_add_cancel, one_smul]
          exact hχW p hs
        · exact .inl (.inl ⟨hzU, hs⟩)
    · have hout : ∀ z ∈ U, z ∉ tsupport (χ p) → ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r' z :=
        fun z hzU hs => (hr.contMDiffAt (hU.mem_nhds hzU)).congr_of_eventuallyEq <| by
          filter_upwards [(isClosed_tsupport (χ p)).isOpen_compl.mem_nhds hs] with w hw
          exact if_neg hw
      rintro z ((⟨hzU, hs⟩ | ⟨⟨hzU, hzW⟩, -, hzO⟩) | ⟨hzV, hzW⟩)
      · exact (hout z hzU hs).contMDiffWithinAt
      · by_cases hs : z ∈ tsupport (χ p)
        swap
        · exact (hout z hzU hs).contMDiffWithinAt
        have hzU' := (hmix.continuousOn.isOpen_inter_preimage hU (hW p)).inter
          (hr.continuousOn.isOpen_inter_preimage hU (hO p))
        refine (((hσ p).comp (hmix.mono fun w hw => hw.1.1) fun w hw => hw.1.2).contMDiffAt
          (hzU'.mem_nhds ⟨⟨hzU, hzW⟩, hzU, hzO⟩)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
        filter_upwards [hzU'.mem_nhds ⟨⟨hzU, hzW⟩, hzU, hzO⟩] with w hw
        by_cases hw' : w ∈ tsupport (χ p)
        · exact if_pos hw'
        · have hmw : mix w = ι (r w) := by simp [mix, image_eq_zero_of_notMem_tsupport hw']
          show r' w = σ p (mix w)
          rw [hmw, hσι p (r w) hw.2.2]
          exact if_neg hw'
      · refine (((hσ p).contMDiffAt ((hW p).mem_nhds hzW)).congr_of_eventuallyEq ?_
          ).contMDiffWithinAt
        filter_upwards [(hV p).mem_nhds hzV] with w hw
        have h1 : χ p w = 1 := hV1 p w hw
        have hws : w ∈ tsupport (χ p) := subset_closure (by simp [h1])
        show r' w = σ p w
        rw [show r' w = σ p (mix w) from if_pos hws]
        simp [mix, h1]
    · intro q hqS hq
      by_cases hs : ι q ∈ tsupport (χ p)
      · have hqW : ι q ∈ W p := hχW p hs
        show r' (ι q) = q
        rw [show r' (ι q) = σ p (mix (ι q)) from if_pos hs]
        suffices mix (ι q) = ι q by rw [this, hσι p q (hWO p q hqS hqW)]
        show (1 - χ p (ι q)) • ι (r (ι q)) + χ p (ι q) • ι q = ι q
        rcases hq with (⟨hqU, -⟩ | ⟨⟨hqU, -⟩, -⟩) | ⟨hqV, -⟩
        · rw [hrι q hqS hqU, ← add_smul, sub_add_cancel, one_smul]
        · rw [hrι q hqS hqU, ← add_smul, sub_add_cancel, one_smul]
        · rw [hV1 p _ hqV]
          simp
      · show r' (ι q) = q
        rw [show r' (ι q) = r (ι q) from if_neg hs]
        rcases hq with (⟨hqU, -⟩ | ⟨⟨hqU, -⟩, -⟩) | ⟨hqV, -⟩
        · exact hrι q hqS hqU
        · exact hrι q hqS hqU
        · exact absurd (subset_closure (by simp [hV1 p _ hqV])) hs

end Canon

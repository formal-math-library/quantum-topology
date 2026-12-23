/-
The obstruction space at the zeros of the equations in the slice.
-/
import Canon.Lemmas.SeibergWitten.Generic.Injectivity
import Canon.Lemmas.SeibergWitten.Generic.Obstruction
import Canon.Lemmas.SeibergWitten.Generic.Orbits
import Canon.Lemmas.SeibergWitten.Generic.Perturbations

/-!
# Zeros of the equations in the slice

A zero without function of the equations in the slice for a perturbation of every Sobolev class is
a smooth monopole for a smooth perturbation with the same equations almost everywhere, and the
derivative there is the symbol in the slice at this monopole.  So the transversality proved for
smooth monopoles holds at these zeros.

## Main results

* `SeibergWitten.eq_zero_of_orthogonal_fderiv_of_orthogonal_coclosedForms`: the perturbations reach
  the cokernel.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.FrameHodge Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- A two-form of every Sobolev class has the components of a smooth one almost everywhere. -/
theorem exists_contMDiff_ae_eq_twoForm
    (hη : ∀ k i j, MemFrameL2Sobolev he k fun x => η x ![e i x, e j x]) :
    ∃ η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η' x ![e i x, e j x]) ∧
      ∀ᵐ x ∂frameVolume e, ∀ l : Fin 3,
        η' x ![e (l + 1) x, e (l + 2) x] = η x ![e (l + 1) x, e (l + 2) x] := by
  choose c hc hcη using fun l : Fin 3 =>
    SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev he fun k =>
      hη k (l + 1) (l + 2)
  refine ⟨frameTwoForm he fun x l => c l x, fun i j => ?_, ?_⟩
  · simp only [frameTwoForm_apply, Fin.sum_univ_three]
    exact (((hc 0).mul contMDiff_const).add ((hc 1).mul contMDiff_const)).add
      ((hc 2).mul contMDiff_const)
  · filter_upwards [ae_all_iff.2 hcη] with x hx l
    rw [frameTwoForm_apply_succ, hx l]

omit [T2Space M] [CompactSpace M] [BorelSpace M] [BoundarylessManifold I M] [BorelSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [MeasurableSpace M] in
/-- The equations depend on the perturbation only through its three components. -/
theorem seibergWittenAt_congr_perturbation {η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {x : M} (h : ∀ l : Fin 3,
      η' x ![e (l + 1) x, e (l + 2) x] = η x ![e (l + 1) x, e (l + 2) x])
    (K : C₇ × (Fin 3 → C₇)) :
    seibergWittenAt he u η' x K = seibergWittenAt he u η x K := by
  simp only [seibergWittenAt, h]

/-- **A zero without function is a smooth monopole**, and there the derivative of the equations in
the slice is the symbol at this monopole. -/
theorem exists_smooth_monopole_of_zero (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k i j, MemFrameL2Sobolev he k fun x => η x ![e i x, e j x])
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h0 : F J = 0) (hψ : ¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0) :
    ∃ (η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (f : M → C₇) (x₀ : M),
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η' x ![e i x, e j x]) ∧
      ContMDiff I 𝓘(ℝ, C₇) ∞ f ∧
      (∀ x, seibergWittenAt he u η' x (f x, fun i => frameDeriv e i f x) = 0) ∧
      (f x₀).1 ≠ 0 ∧ (∀ᵐ x ∂frameVolume e, tripleToPair (J.1 x).1 = f x) ∧
      ∀ h, ⇑(fderiv ℝ F J h : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv (sliceSymbol he u x (f x) (h.1 x)) := by
  have : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    exact hψ (ae_of_all _ fun x => hM.elim x)
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨η', hη's, hη'⟩ := exists_contMDiff_ae_eq_twoForm hη
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  replace hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x) :=
    fun J => (hp J).mono fun x hx => hx
  obtain ⟨hmon, hdiv⟩ := isMonopole_and_coclosed_of_sliceEquation hp hf
    ((sliceEquation_eq_zero_of_value hFe).1 h0)
  have hmon' : IsMonopole he u η' (p J) := by
    filter_upwards [hmon, hη'] with x h1 h2
    exact (seibergWittenAt_congr_perturbation h2 _).trans h1
  obtain ⟨f, hfs, hpf⟩ := exists_contMDiff_ae_eq_of_isMonopole he hu hE hη's hmon' hdiv
  have hJf : ∀ᵐ x ∂frameVolume e, tripleToPair (J.1 x).1 = f x := by
    filter_upwards [hp J, hpf] with x h1 h2
    rw [h1] at h2
    exact congrArg Prod.fst h2
  have hS : ∀ x, seibergWittenAt he u η' x (f x, fun i => frameDeriv e i f x) = 0 := by
    have hjet : ContMDiff I 𝓘(ℝ, V₈ × (Fin 3 → V₈)) ∞
        fun x => pairJetToTriple (f x, fun i => frameDeriv e i f x) :=
      pairJetToTriple.contMDiff.comp (hfs.prodMk_space (contMDiff_pi_space.2 fun i =>
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hfs))
    have hc : Continuous fun x => seibergWittenAt he u η' x (f x, fun i => frameDeriv e i f x) := by
      have h1 : Continuous fun x => tripleToPair (linearizationSymbol he u x 0 0
          (pairJetToTriple (f x, fun i => frameDeriv e i f x))) :=
        (tripleToPair.continuous.comp (tripleEquiv.symm.continuous.comp
          ((contMDiff_operatorZeroAt he hu).clm_apply hjet).continuous)).congr fun x => by
          simp [operatorZeroAt_apply]
      have h2 : Continuous fun x => tripleToPair
          (linearizationCross (direction he u x) (f x) (pairToTriple (f x))) :=
        tripleToPair.continuous.comp (((contMDiff_linearizationCross_direction he hu).clm_apply
          hfs).clm_apply (pairToTriple.contMDiff.comp hfs)).continuous
      exact (((contMDiff_seibergWittenAt_zero he hu hη's).continuous.add h1).add
        (h2.const_smul (1 / 2 : ℝ))).congr fun x => seibergWittenAt_zero_add he u η' x
          (f x, fun i => frameDeriv e i f x)
    refine fun x => congrFun ((hc.ae_eq_iff_eq (frameVolume e) continuous_const).1 ?_) x
    filter_upwards [hmon', hpf] with x h1 h2
    rw [← h2]
    exact h1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, (f x₀).1 ≠ 0 := by
    by_contra! hall
    refine hψ ?_
    filter_upwards [hJf] with x hx
    exact (congrArg Prod.fst hx).trans (hall x)
  refine ⟨η', f, x₀, hη's, hfs, hS, hx₀, hJf, fun h => ?_⟩
  filter_upwards [coeFn_fderiv_sliceMap hE hu (memLp_pi_iff.2 fun i => (hη 0 _ _).memLp) hFe hf h,
    hJf] with x h1 h2
  rw [h1, h2]

variable [ConnectedSpace M]

/-- **The perturbations reach the cokernel** at every zero without function for a perturbation off
the wall. -/
theorem eq_zero_of_orthogonal_fderiv_of_orthogonal_coclosedForms (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k, η ∈ restrictedPerturbations he u k)
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {b : coclosedForms he →ₗ[ℝ] sliceRange he} (hb : ∀ κ : coclosedForms he,
      ⇑(b κ : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv ((0, -(κ : M → Fin 3 → ℝ) x, 0) : V₈))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h0 : F J = 0) {w : sliceRange he} (hw : ∀ v, ⟪w, fderiv ℝ F J v⟫ = 0)
    (hwb : ∀ κ, ⟪w, b κ⟫ = 0) : w = 0 := by
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  replace hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x) :=
    fun J => (hp J).mono fun x hx => hx
  have hψ : ¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0 := fun h =>
    not_spinor_eq_zero_of_mem_restrictedPerturbations (hη 0)
      (isMonopole_and_coclosed_of_sliceEquation hp hf
        ((sliceEquation_eq_zero_of_value hFe).1 h0)).1 (by
        filter_upwards [hp J, h] with x h1 h2
        rw [h1]
        exact h2)
  obtain ⟨η', f, x₀, hη's, hfs, hS, hx₀, -, hder⟩ :=
    exists_smooth_monopole_of_zero hE hu (fun k => (hη k).1.1) hFe hf h0 hψ
  refine Subtype.ext (ae_eq_zero_of_orthogonal_slice_of_orthogonal_closed he hu hη's hfs hS hE hx₀
    (w : Lp TripleSpace 2 (frameVolume e)) (mem_sliceRange_iff.1 w.2) (fun K => ?_) fun κ hκ hκd => ?_)
  · rw [← hw K, Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hder K] with x hx
    rw [hx]
  · have hmem : κ ∈ coclosedForms he :=
      ⟨hκ, fun x => neg_eq_zero.1 (hκd x)⟩
    refine neg_eq_zero.1 (Eq.trans ?_ (hwb ⟨κ, hmem⟩))
    rw [Submodule.coe_inner, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hb ⟨κ, hmem⟩] with x hx
    rw [hx, ← inner_neg_right, ← map_neg]
    congr 2
    simp

end SeibergWitten

/-
Regular zeros in the slice: irreducibility and finitely many orbits.
-/
import Canon.Lemmas.SeibergWitten.Generic.FreeAction
import Canon.Lemmas.SeibergWitten.Generic.Phase
import Canon.Lemmas.SeibergWitten.Invariance.ResidualEquivalence
import Canon.SeibergWitten.Count

/-!
# Regular zeros in the slice have finitely many orbits

Off the wall the spinor of a monopole does not vanish almost everywhere; on a connected manifold
its stabiliser in the gauge group is then trivial.  Regular zeros with non-vanishing spinor are
isolated modulo phases, so a compact set of them meets finitely many gauge orbits.

## Main results

* `SeibergWitten.not_spinor_eq_zero_of_mem_restrictedPerturbations`: no reducibles off the wall.
* `SeibergWitten.isIrreducible_of_coclosed`: irreducibility in the slice.
* `SeibergWitten.exists_finite_gauge_representatives`: finitely many orbits.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.FrameHodge Manifold.SobolevEmbedding ParametrisedTransversality
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

omit [T2Space M] [CompactSpace M] in
/-- **Off the wall the spinor of a monopole does not vanish.** -/
theorem not_spinor_eq_zero_of_mem_restrictedPerturbations {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ restrictedPerturbations he u k) {c : Configuration he}
    (hc : IsMonopole he u η c) : ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0 := fun h0 => by
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  refine hη.2 ⟨P c, ?_⟩
  filter_upwards [hc, h0, hP c] with x h1 h2 h3 i
  have h4 := congrFun (congrArg Prod.snd h1) i
  simp only [seibergWittenAt, h2] at h4
  have hq : (quadratic (direction he u x) (0 : ℍ[ℝ]) (Pi.single i 1)).im = 0 := by
    simp [quadratic, spinorInner, clifford, spinorSMul]
  rw [hq] at h4
  simp only [mul_zero, zero_sub, Prod.snd_zero, Pi.zero_apply, neg_eq_zero] at h4
  rw [h3]
  exact h4

/-- **A configuration of the slice with non-vanishing spinor is irreducible.** -/
theorem isIrreducible_of_coclosed [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : Configuration he} (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) = 0)
    (hψ : ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) : IsIrreducible he u c := by
  refine ⟨inferInstance, hu, fun γ hγc => ?_⟩
  obtain ⟨hγ, -, him⟩ := hγc
  obtain ⟨g, hae, hg⟩ := exists_residualGauge_of_gaugeImage hE hu hγ
    (f := ⟨c, mem_coclosedSlice.2 hdiv⟩) (f' := ⟨c, mem_coclosedSlice.2 hdiv⟩) him
  have := isOpenPosMeasure_frameVolume he
  have hform : gaugeForm e (fun y => ((g : M → Circle) y : ℂ)) = 0 := by
    refine ((contMDiff_and_signature_eq_zero g.2.2).1.continuous.ae_eq_iff_eq (frameVolume e)
      continuous_zero).1 ?_
    filter_upwards [hg] with x hx
    have h2 := congrArg Prod.snd hx
    simpa using h2
  obtain ⟨θ, hθ⟩ := exists_eq_exp_of_gaugeForm_eq_zero he g.2.1 hform
  have h1 : conj ((Circle.exp θ : Circle) : ℂ) = 1 := by
    by_contra hne
    refine hψ ?_
    filter_upwards [hg] with x hx
    by_contra hx0
    have h2 := congrArg Prod.fst hx
    rw [hθ x] at h2
    exact hne (eq_one_of_spinorSMul_eq_self (by rw [RCLike.norm_conj, Circle.norm_coe]) hx0
      h2.symm)
  filter_upwards [hae] with x hx
  rw [hx, hθ x, ← map_eq_one_iff _ (starRingEnd ℂ).injective]
  exact h1

omit [T2Space M] [CompactSpace M] in
/-- A triple whose spinor does not vanish is moved by the generator of the phases. -/
theorem phase_ne_zero_of_spinor {Jp : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hJp : ∀ J, ∀ᵐ x ∂frameVolume e, ((Jp J).1 x).1 =
      (spinorSMul (direction he u x) Complex.I (J.1 x).1.1, 0, 0))
    (hu : ∀ x, u x ≠ 0) {J : ↥(frameSobolevJets V₈ he)}
    (hψ : ¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0) : Jp J ≠ 0 := fun h0 => by
  refine hψ ?_
  filter_upwards [hJp J, Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x h1 h2
  rw [h0] at h1
  have h3 : spinorSMul (direction he u x) Complex.I (J.1 x).1.1 = 0 := by
    rw [show ((0 : ↥(frameSobolevJets V₈ he)).1 x) = 0 from h2] at h1
    exact (congrArg Prod.fst h1).symm
  have h4 := congrArg (spinorSMul (direction he u x) Complex.I) h3
  rw [spinorSMul_I_I_of_sum_sq (sum_sq_direction he u (hu x))] at h4
  simpa [spinorSMul] using h4

/-- A zero of the map in the slice solves the equations. -/
theorem sliceEquation_eq_zero_of_value {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {J : ↥(frameSobolevJets V₈ he)} :
    F J = 0 ↔ ∀ᵐ x ∂frameVolume e, sliceEquation he u η x (J.1 x) = 0 := by
  constructor
  · intro h
    filter_upwards [hFe J, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
    rw [h, Submodule.coe_zero, h2] at h1
    exact tripleEquiv.map_eq_zero_iff.1 h1.symm
  · intro h
    refine Subtype.ext (Lp.ext ?_)
    rw [Submodule.coe_zero]
    filter_upwards [hFe J, h, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3
    rw [h1, h2, h3, map_zero]
    rfl

/-- **Regular zeros are isolated modulo gauge** in the slice. -/
theorem eventually_gaugeEquivalent_of_regular (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he} (hF : ContDiff ℝ ∞ F)
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {J₀ : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J₀.1 x).1.2.2 = 0)
    (h0 : F J₀ = 0) (hψ : ¬ ∀ᵐ x ∂frameVolume e, (J₀.1 x).1.1 = 0)
    (hreg : Function.Surjective (fderiv ℝ F J₀) ∧ finrank ℝ (fderiv ℝ F J₀).ker = 1) :
    ∀ᶠ J in 𝓝 J₀, (∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) → F J = 0 →
      GaugeEquivalent he u (p J) (p J₀) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨Jp, hJp, hJ3⟩ := exists_tripleJetPhase (he := he) hu
  have hrot : ∀ y : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (y.1 x).1.2.2 = 0) ∧
      F y = 0 → ∀ c : ℂ, ‖c‖ = 1 → GaugeEquivalent he u (p y) (p (rotatePhase Jp c y)) ∧
        F (rotatePhase Jp c y) = 0 := fun y hy c hc =>
    have h := rotatePhase_slice_zero hE hu hJp hp hy.1
      ((sliceEquation_eq_zero_of_value hFe).1 hy.2) hc
    ⟨h.1, (sliceEquation_eq_zero_of_value hFe).2 h.2.2⟩
  have hev := eventually_exists_rotatePhase_eq (F := F)
    (S := {y | (∀ᵐ x ∂frameVolume e, (y.1 x).1.2.2 = 0) ∧ F y = 0}) hJ3 hF.contDiffAt
    (fun c hc => (hrot J₀ ⟨hf, h0⟩ c hc).2) (phase_ne_zero_of_spinor hJp hu.2 hψ) hreg.1 hreg.2
    fun y hy c hc => (hrot y hy c hc).2
  filter_upwards [hev] with J hJ hJf hJ0
  obtain ⟨c, hc, hcJ⟩ := hJ ⟨hJf, hJ0⟩
  rw [← hcJ]
  exact (hrot J ⟨hJf, hJ0⟩ c hc).1

/-- **Regular zeros meet finitely many orbits.**  A compact set of regular zeros without function
and with non-vanishing spinor has finitely many gauge representatives. -/
theorem exists_finite_gauge_representatives (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he} (hF : ContDiff ℝ ∞ F)
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {K : Set ↥(frameSobolevJets V₈ he)} (hKc : IsCompact {J | J ∈ K ∧ F J = 0})
    (hKf : ∀ J ∈ K, ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (hψ : ∀ J ∈ K, F J = 0 → ¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0)
    (hreg : ∀ J ∈ K, F J = 0 → Function.Surjective (fderiv ℝ F J) ∧
      finrank ℝ (fderiv ℝ F J).ker = 1) :
    ∃ R : Finset (Configuration he), ∀ J ∈ K, F J = 0 →
      ∃ r ∈ R, GaugeEquivalent he u (p J) r := by
  classical
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover
    (fun x => {J | (∀ᵐ y ∂frameVolume e, (J.1 y).1.2.2 = 0) → F J = 0 →
      GaugeEquivalent he u (p J) (p x)})
    fun x hx => eventually_gaugeEquivalent_of_regular hE hu hF hFe hp (hKf x hx.1) hx.2
      (hψ x hx.1 hx.2) (hreg x hx.1 hx.2)
  refine ⟨t.image p, fun J hJ hJ0 => ?_⟩
  obtain ⟨x, hxt, hxU⟩ := mem_iUnion₂.1 (hcov ⟨hJ, hJ0⟩)
  exact ⟨p x, Finset.mem_image_of_mem p hxt, hxU (hKf J hJ) hJ0⟩

end SeibergWitten

end

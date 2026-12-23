/-
Suitable perturbations near a perturbation off the wall.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.FiniteParameters
import Canon.Lemmas.SeibergWitten.Compactness.Cover
import Canon.Lemmas.SeibergWitten.Generic.Injectivity
import Canon.Lemmas.SeibergWitten.Generic.Perturbations
import Canon.Lemmas.SeibergWitten.Generic.SliceObstruction
import Canon.Lemmas.SeibergWitten.Reduction.GaugeInvariance

/-!
# Suitable perturbations are dense off the wall

Finitely many smooth co-closed one-forms have arbitrarily small combinations which make a smooth
perturbation off the wall suitable: every monopole is then irreducible and non-degenerate and
there are finitely many up to gauge.  The equations are restricted to the compact piece of the
slice, where regular parameters are found by Sard's theorem in finite dimensions, as the
perturbations reach the cokernel at every zero.

## Main results

* `SeibergWitten.exists_suitable_near`: the suitable perturbations.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.FrameHodge Manifold.SobolevEmbedding ParametrisedTransversality
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A regular point with kernel a line stays one when a constant is added. -/
theorem regular_add_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {x : X} (c : Y)
    (h : Function.Surjective (fderiv ℝ F x)) (hk : finrank ℝ (fderiv ℝ F x).ker = 1) :
    Function.Surjective (fderiv ℝ (fun y => F y + c) x) ∧
      finrank ℝ (fderiv ℝ (fun y => F y + c) x).ker = 1 := by
  rw [fderiv_add_const]
  exact ⟨h, hk⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The zeros of the moved map are the zeros of the moved equations. -/
theorem value_add_formValue {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {b : coclosedForms he →ₗ[ℝ] sliceRange he} (hb : ∀ κ : coclosedForms he,
      ⇑(b κ : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv ((0, -(κ : M → Fin 3 → ℝ) x, 0) : V₈))
    (κ : coclosedForms he) (J : ↥(frameSobolevJets V₈ he)) :
    ⇑((F J + b κ : sliceRange he) : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv
        (sliceEquation he u (η + frameTwoForm he (κ : M → Fin 3 → ℝ)) x (J.1 x)) := by
  rw [Submodule.coe_add]
  filter_upwards [Lp.coeFn_add (F J : Lp TripleSpace 2 (frameVolume e)) (b κ), hFe J, hb κ]
    with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, ← map_add, sliceEquation_add_frameTwoForm]

/-- The constant terms of the moved equations. -/
theorem constant_add_formValue {G : Lp C₇ 2 (frameVolume e)}
    (hG : ⇑G =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0)
    {b : coclosedForms he →ₗ[ℝ] sliceRange he} (hb : ∀ κ : coclosedForms he,
      ⇑(b κ : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv ((0, -(κ : M → Fin 3 → ℝ) x, 0) : V₈))
    (κ : coclosedForms he) :
    ⇑(((tripleEquiv : V₈ →L[ℝ] TripleSpace).comp pairToTriple).compLpL 2 (frameVolume e) G +
        (b κ : Lp TripleSpace 2 (frameVolume e))) =ᵐ[frameVolume e] fun x => tripleEquiv
      (pairToTriple (seibergWittenAt he u (η + frameTwoForm he (κ : M → Fin 3 → ℝ)) x 0)) := by
  set q := ((tripleEquiv : V₈ →L[ℝ] TripleSpace).comp pairToTriple)
  filter_upwards [Lp.coeFn_add (q.compLpL 2 (frameVolume e) G) (b κ : Lp TripleSpace 2 _),
    q.coeFn_compLp G, hG, hb κ] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h4]
  refine (congrArg (· + _) h2).trans ?_
  rw [h3]
  show tripleEquiv (pairToTriple _) + _ = _
  rw [← map_add]
  refine congrArg tripleEquiv (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [seibergWittenAt]
  · funext k
    simp [seibergWittenAt, frameTwoForm_apply_succ]
    ring
  · simp

omit [T2Space M] [CompactSpace M] in
/-- The triples without function and with bounded coordinates form a closed set. -/
theorem isClosed_piece {q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
    {g : ↥(frameSobolevJets V₈ he) → ℝ} (hg : Continuous g) (R : ℝ) :
    IsClosed {J | q J = 0 ∧ g J ≤ R} :=
  (isClosed_eq q.continuous continuous_const).inter (isClosed_le hg continuous_const)

/-- The function vanishes almost everywhere exactly when its jet vanishes. -/
theorem function_jet_eq_zero_iff {q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
    (hq : ∀ J, ∀ᵐ x ∂frameVolume e, ((q J).1 x).1 = (J.1 x).1.2.2)
    (J : ↥(frameSobolevJets V₈ he)) :
    q J = 0 ↔ ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0 := by
  constructor
  · intro h
    filter_upwards [hq J, Lp.coeFn_zero (ℝ × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2
    rw [h] at h1
    rw [show ((0 : ↥(frameSobolevJets ℝ he)).1 x) = 0 from h2] at h1
    exact h1.symm
  · intro h
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_
    filter_upwards [hq J, h] with x h1 h2
    rw [h1, h2]

omit [T2Space M] [CompactSpace M] in
/-- Triples without function with the same pair exist for every configuration. -/
theorem exists_triple_of_configuration {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x)) (c : Configuration he) :
    ∃ J : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) ∧ p J = c := by
  obtain ⟨ι, hι⟩ := exists_jetComp he pairToTriple
  refine ⟨ι c, (hι c).mono fun x hx => by rw [hx]; rfl, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [hp (ι c), hι c] with x h1 h2
  rw [h1, h2]
  rfl

/-- Finitely many forms make the moved map regular on the piece for arbitrarily small
combinations. -/
theorem exists_small_regular_slice (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he} (hF : ContDiff ℝ ∞ F)
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    (hFred : ∀ J, (fderiv ℝ F J).IsFredholm)
    {G : Lp C₇ 2 (frameVolume e)}
    (hG : ⇑G =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0)
    {b : coclosedForms he →ₗ[ℝ] sliceRange he} (hb : ∀ κ : coclosedForms he,
      ⇑(b κ : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv ((0, -(κ : M → Fin 3 → ℝ) x, 0) : V₈))
    {n : ℕ} {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ)}
    (hπ : ∀ J : ↥(frameSobolevJets (Fin 3 → ℝ) he),
      (∀ᵐ x ∂frameVolume e, ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
      (∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0) →
      π J = 0 → J = 0)
    {P : Configuration he →L[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hP : ∀ f, ∀ᵐ x ∂frameVolume e, (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2))
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
    (hq : ∀ J, ∀ᵐ x ∂frameVolume e, ((q J).1 x).1 = (J.1 x).1.2.2) (R : ℝ)
    (hdual : ∀ J ∈ {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R}, F J = 0 → ∀ w : sliceRange he,
      (∀ v, ⟪w, fderiv ℝ F J v⟫ = 0) → (∀ κ, ⟪w, b κ⟫ = 0) → w = 0) :
    (∀ κ : coclosedForms he, IsCompact
      {J | J ∈ {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R} ∧ F J + b κ = 0}) ∧
    ∃ s : Finset (coclosedForms he), ∀ ε > (0 : ℝ), ∃ t : s → ℝ, ‖t‖ < ε ∧
      ∀ J ∈ {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R},
        F J + b (∑ i : s, t i • (i : coclosedForms he)) = 0 →
          Function.Surjective (fderiv ℝ F J) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := secondCountableTopology_of_compact he
  have := isFiniteMeasure_frameVolume he
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology ↥(frameSobolevJets V₈ he) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  set K := {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R}
  have hKc : IsClosed K := isClosed_piece (π.continuous.comp (P.continuous.comp p.continuous)).norm R
  have hsub : ∀ (κ : ℕ → coclosedForms he) (κ₀ : coclosedForms he)
      (x : ℕ → ↥(frameSobolevJets V₈ he)),
      (∀ m, x m ∈ K ∧ F (x m) + b (κ m) = 0) →
      Tendsto (fun m => b (κ m)) atTop (𝓝 (b κ₀)) →
      ∃ (φ : ℕ → ℕ) (x₀ : ↥(frameSobolevJets V₈ he)),
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) ∧ x₀ ∈ K := fun κ κ₀ x hx hlim => by
    obtain ⟨φ, x₀, hφ, hx₀⟩ := exists_subseq_tendsto_slice_zeros hE hu hπ hP hp (J := x)
      (η := fun m => η + frameTwoForm he (κ m : M → Fin 3 → ℝ))
      (fun m => constant_add_formValue hG hb (κ m))
      (((continuous_subtype_val.tendsto _).comp hlim).const_add _) (fun m => (hx m).1.2)
      (fun m => (function_jet_eq_zero_iff hq _).1 (hx m).1.1)
      fun m => (sliceEquation_eq_zero_of_value
        (F := fun J => F J + b (κ m)) (value_add_formValue hFe hb (κ m))).1 (hx m).2
    exact ⟨φ, x₀, hφ, hx₀, hKc.mem_of_tendsto hx₀ (Eventually.of_forall fun m => (hx _).1)⟩
  refine ⟨fun κ => IsSeqCompact.isCompact fun x hx => ?_, ?_⟩
  · obtain ⟨φ, x₀, hφ, hx₀, hx₀K⟩ := hsub (fun _ => κ) κ x hx tendsto_const_nhds
    refine ⟨x₀, ⟨hx₀K, ?_⟩, φ, hφ, hx₀⟩
    exact tendsto_nhds_unique ((hF.continuous.add continuous_const).continuousAt.tendsto.comp
      hx₀) (tendsto_const_nhds.congr fun m => ((hx (φ m)).2).symm)
  have hdual' : ∀ J ∈ K, F J = 0 → ∀ f : StrongDual ℝ (sliceRange he),
      (∀ v, f (fderiv ℝ F J v) = 0) → (∀ κ, f (b κ) = 0) → f = 0 := fun J hJ hJ0 f hf hfb => by
    set w := (InnerProductSpace.toDual ℝ (sliceRange he)).symm f
    have hw : ∀ v, ⟪w, v⟫ = f v := fun v => InnerProductSpace.toDual_symm_apply
    have hw0 : w = 0 := hdual J hJ hJ0 w (fun v => (hw _).trans (hf v))
      fun κ => (hw _).trans (hfb κ)
    ext v
    rw [← hw, hw0, inner_zero_left]
    rfl
  obtain ⟨s, hs⟩ := exists_small_regular_combination (U := univ) isOpen_univ hF.contDiffOn
    (fun J _ => hFred J) b (K := K) (subset_univ _)
    (fun s x t t₀ hx ht => hsub (fun m => ∑ i : s, t m i • (i : coclosedForms he))
      (∑ i : s, t₀ i • (i : coclosedForms he)) x hx (by
        simp only [map_sum, map_smul]
        exact tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.1 ht i).smul_const _)))
    hdual'
  exact ⟨s, hs⟩

variable [ConnectedSpace M]

/-- A zero without function off the wall with injective linearisation is a non-degenerate
monopole. -/
theorem isNondegenerate_of_zero (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ restrictedPerturbations he u k)
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h0 : ∀ᵐ x ∂frameVolume e, sliceEquation he u η x (J.1 x) = 0)
    (hinj : (¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0) →
      Function.Injective (linearization he u (fun x => (J.1 x).1.1) (fun x => (J.1 x).1.2.1))) :
    (¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0) ∧ IsNondegenerate he u η (p J) := by
  obtain ⟨hmon, hdiv⟩ := isMonopole_and_coclosed_of_sliceEquation hp hf h0
  have hψ' := not_spinor_eq_zero_of_mem_restrictedPerturbations hη hmon
  have hψ : ¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0 := fun h0 => hψ' (by
    filter_upwards [hp J, h0] with x h1 h2
    rw [h1]
    exact h2)
  refine ⟨hψ, (isNondegenerate_iff_injective hE he hu η _).2
    ⟨hmon, isIrreducible_of_coclosed hE hu hdiv hψ', ?_⟩⟩
  have hlin : linearization he u (fun x => ((p J).1 x).1.1) (fun x => ((p J).1 x).1.2) =
      linearization he u (fun x => (J.1 x).1.1) (fun x => (J.1 x).1.2.1) := by
    refine LinearMap.ext fun w => Germ.coe_eq.2 ((hp J).mono fun x hx => ?_)
    show linearizationAt he u x _ _ _ = linearizationAt he u x _ _ _
    simp only [hx, pairOfJet, tripleToPair_apply]
  rw [hlin]
  exact hinj hψ

/-- **Regular pieces give suitable perturbations**: off the wall a piece which meets every gauge
orbit, whose zeros are compact and regular with injective linearisation. -/
theorem isSuitable_of_regular_piece (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} (hη : η ∈ restrictedPerturbations he u k)
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he} (hF : ContDiff ℝ ∞ F)
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {n : ℕ} {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ)}
    {P : Configuration he →L[ℝ] ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    {p : ↥(frameSobolevJets V₈ he) →L[ℝ] Configuration he}
    (hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x))
    {q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
    (hq : ∀ J, ∀ᵐ x ∂frameVolume e, ((q J).1 x).1 = (J.1 x).1.2.2) {R : ℝ}
    (hR : ∀ c : Configuration he, ∃ c' : Configuration he, GaugeEquivalent he u c c' ∧
      (∀ᵐ x ∂frameVolume e,
        ∑ i, (((c'.1 x).2 i).2 i + frameDivergence he i x * (c'.1 x).1.2 i) = 0) ∧
      ‖π (P c')‖ ≤ R)
    (hcpt : IsCompact {J | J ∈ {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R} ∧ F J = 0})
    (hreg : ∀ J ∈ {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R}, F J = 0 →
      Function.Surjective (fderiv ℝ F J) ∧ finrank ℝ (fderiv ℝ F J).ker = 1 ∧
      ((¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0) →
        Function.Injective (linearization he u (fun x => (J.1 x).1.1)
          (fun x => (J.1 x).1.2.1)))) :
    IsSuitable he u k η := by
  have hzero : ∀ J ∈ {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R}, F J = 0 →
      (¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0) ∧ IsNondegenerate he u η (p J) :=
    fun J hJ hJ0 => isNondegenerate_of_zero hE hu hη hp ((function_jet_eq_zero_iff hq J).1 hJ.1)
      ((sliceEquation_eq_zero_of_value hFe).1 hJ0) (hreg J hJ hJ0).2.2
  obtain ⟨Rs, hRs⟩ := exists_finite_gauge_representatives hE hu hF hFe hp hcpt
    (fun J hJ => (function_jet_eq_zero_iff hq J).1 hJ.1)
    (fun J hJ h0 => (hzero J hJ h0).1) fun J hJ h0 => ⟨(hreg J hJ h0).1, (hreg J hJ h0).2.1⟩
  have hlift : ∀ c, IsMonopole he u η c → ∃ J ∈ {J | q J = 0 ∧ ‖π (P (p J))‖ ≤ R},
      F J = 0 ∧ GaugeEquivalent he u c (p J) := fun c hc => by
    obtain ⟨c', hcc', hdiv, hle⟩ := hR c
    obtain ⟨J, hf, rfl⟩ := exists_triple_of_configuration hp c'
    exact ⟨J, ⟨(function_jet_eq_zero_iff hq J).2 hf, hle⟩, (sliceEquation_eq_zero_of_value hFe).2
      (sliceEquation_eq_zero_of_isMonopole hp hf ((hcc'.isMonopole_iff hE).1 hc) hdiv), hcc'⟩
  refine ⟨hη, fun c hc => ?_, ⟨Rs, fun c hc => ?_⟩, hu.1, hu.2⟩
  · obtain ⟨J, hJ, hJ0, hcJ⟩ := hlift c hc
    have hnc := (hcJ.isNondegenerate_iff hE).2 (hzero J hJ hJ0).2
    exact ⟨hnc.2.1, hnc⟩
  · obtain ⟨J, hJ, hJ0, hcJ⟩ := hlift c hc
    obtain ⟨r, hr, hJr⟩ := hRs J hJ hJ0
    exact ⟨r, hr, hcJ.trans hE hJr⟩


/-- **Suitable perturbations near a perturbation off the wall**: finitely many smooth co-closed
one-forms have arbitrarily small combinations which move it to a suitable perturbation without
meeting the wall on the way. -/
theorem exists_suitable_near (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hη : ∀ k, η ∈ restrictedPerturbations he u k) :
    ∃ s : Finset (coclosedForms he), ∀ ε > (0 : ℝ), ∃ t : s → ℝ, ‖t‖ < ε ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ k, η + frameTwoForm he
        ((∑ i : s, (r * t i) • (i : coclosedForms he) : coclosedForms he) : M → Fin 3 → ℝ) ∈
          restrictedPerturbations he u k) ∧
      ∀ k, IsSuitable he u k (η + frameTwoForm he
        ((∑ i : s, t i • (i : coclosedForms he) : coclosedForms he) : M → Fin 3 → ℝ)) := by
  have := isFiniteMeasure_frameVolume he
  have hηm : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e) := memLp_pi_iff.2 fun i => ((hη 0).1.1 _ _).memLp
  obtain ⟨F, hF, hFe, hFred, -⟩ := exists_sliceMap hE he hu hηm
  obtain ⟨G, hG⟩ := exists_monopoleConstLp he hu.1 hu.2 η hηm
  obtain ⟨b, hb⟩ := exists_formValue he
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨π, hπ⟩ := exists_harmonicCoordinates hh
  obtain ⟨P, hP⟩ := exists_jetComp he (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  obtain ⟨q, hq⟩ := exists_jetComp he ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))
  replace hP : ∀ f : Configuration he, ∀ᵐ x ∂frameVolume e,
      (P f).1 x = ((f.1 x).1.2, fun i => ((f.1 x).2 i).2) := fun f => (hP f).mono fun x hx => hx
  replace hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x) :=
    fun J => (hp J).mono fun x hx => hx
  replace hq : ∀ J, ∀ᵐ x ∂frameVolume e, ((q J).1 x).1 = (J.1 x).1.2.2 :=
    fun J => (hq J).mono fun x hx => by rw [hx]; rfl
  obtain ⟨R, hR⟩ := exists_gaugeEquivalent_coclosed_coordinates_le hP hE hu hh horth hexp hπ
  obtain ⟨hcpt, s, hs⟩ := exists_small_regular_slice hE hu hF hFe (fun J => (hFred J).1) hG hb
    (fun _ hd hc h0 => eq_zero_of_harmonicCoordinates_eq_zero hexp hπ hd hc h0) hP hp hq R
    fun J hJ hJ0 w hw hwb => eq_zero_of_orthogonal_fderiv_of_orthogonal_coclosedForms hE hu hη
      hFe hb ((function_jet_eq_zero_iff hq J).1 hJ.1) hJ0 hw hwb
  obtain ⟨δ, hδ, hres⟩ := exists_forall_mem_restrictedPerturbations hu.1 hu.2 hη s
  refine ⟨s, fun ε hε => ?_⟩
  obtain ⟨t, ht, hreg⟩ := hs (min ε δ) (lt_min hε hδ)
  have htδ := ht.trans_le (min_le_right _ _)
  refine ⟨t, ht.trans_le (min_le_left _ _), fun r hr => hres (fun i => r * t i) ?_, fun k => ?_⟩
  · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => ?_) htδ
    rw [norm_mul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (norm_le_pi_norm t i)
  set κ : coclosedForms he := ∑ i : s, t i • (i : coclosedForms he)
  exact isSuitable_of_regular_piece hE hu (hres t htδ k) (hF.add contDiff_const)
    (value_add_formValue hFe hb κ) hp hq hR (hcpt κ) fun J hJ hJ0 =>
      have h := regular_add_const (b κ) (hreg J hJ hJ0) ((hFred J).2 (hreg J hJ hJ0))
      ⟨h.1, h.2, fun hψ => injective_linearization_of_regular_zero hE hu (hres t htδ k).1
        (value_add_formValue hFe hb κ) ((function_jet_eq_zero_iff hq J).1 hJ.1) hJ0 hψ h.1⟩

end SeibergWitten

end

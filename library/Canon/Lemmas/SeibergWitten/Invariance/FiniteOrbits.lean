/-
Non-degenerate monopoles off the wall are finitely many up to gauge.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Isolation
import Canon.Lemmas.SeibergWitten.Generic.Piece
import Canon.Lemmas.SeibergWitten.Invariance.Assembly
import Canon.Lemmas.SeibergWitten.Invariance.Kernel
import Canon.Lemmas.SeibergWitten.Invariance.ResidualAction

/-!
# Finitely many orbits of non-degenerate monopoles

On a closed connected manifold let every monopole of a perturbation off the wall be
non-degenerate.  In the slice a compact set of zeros meets every orbit, and each of them is
isolated up to the phases, which are gauge transformations: so finitely many orbits remain.

## Main results

* `SeibergWitten.PathData.exists_finite_representatives`: finitely many orbits at a parameter.
* `SeibergWitten.isSuitable_of_forall_isNondegenerate`: such a perturbation is suitable.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  Manifold.FrameHodge SymmetricFamilyCount
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- A non-degenerate zero in the slice is isolated up to gauge among the zeros of its
parameter. -/
theorem PathData.eventually_gaugeEquivalent (P : PathData he u) (hE : finrank ℝ E = 3) {k : ℕ}
    (hP : ∀ t, P.pert t ∈ restrictedPerturbations (P.isFrame t) (P.field t) k) {t : ℝ}
    (hnd : ∀ c, IsMonopole (P.isFrame t) (P.field t) (P.pert t) c →
      IsNondegenerate (P.isFrame t) (P.field t) (P.pert t) c)
    {x₀ : coclosedSlice he} (h0 : P.family (t, x₀) = 0) :
    ∀ᶠ x in 𝓝 x₀, P.family (t, x) = 0 → GaugeEquivalent he u x.1 x₀.1 := by
  have := completeSpace_coclosedSlice he
  obtain ⟨J, JD, hskew, hcube, hlift, hJ, -⟩ :=
    exists_slicePhase he (contMDiff_direction he u P.base_regular.1 P.base_regular.2)
      fun x => sum_direction_sq he u (P.base_regular.2 x)
  obtain ⟨m, b, hb, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨_, _, U, A, π, hL, hA, hincl, -, hU, him, -, -⟩ :=
    exists_residualAction hE he P.base_regular hb horth hexp hskew hcube hJ
  have hgauge : ∀ g : residualGauge he, ∃ γ : M → ℂ, IsGaugeTransformation he γ ∧
      (∀ x : coclosedSlice he, IsGaugeImage he u γ x.1 (g • x).1) ∧
      ∀ y, ⇑(U g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => spinorRightMul (spinorSMul (direction he u x) (starRingEnd ℂ (γ x)) 1)
          ((y : Lp TripleSpace 2 (frameVolume e)) x) :=
    fun g => ⟨_, isGaugeTransformation_of_smooth he g.2.1 fun x => Circle.norm_coe _, him g, hU g⟩
  have hF := P.isPhaseFamily_family hE hJ hlift hL hA hincl hgauge hP
  obtain ⟨T, hT⟩ := exists_configurationTransport he (P.isFrame t)
  have hnd' := hnd _ ((P.family_eq_zero_iff_isMonopole hE (z := (t, x₀)) (hT x₀.1)).1 h0)
  have hinj : Function.Injective
      (bordered (sliceIncl he) (spaceDeriv P.family (t, x₀)) (J (sliceIncl he x₀)) 0 1) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    simp only [bordered_apply, smul_zero, add_zero, inner_zero_left, zero_add, one_mul,
      Prod.mk_eq_zero] at hq
    obtain ⟨h1, h2⟩ := PathData.eq_zero_of_spaceDeriv_add_phase P (z := (t, x₀)) hJ (hT x₀.1)
      hnd' hE h0 hq.1 hq.2.1
    exact Prod.ext h1 (Prod.ext h2 hq.2.2)
  filter_upwards [hF.eventually_exists_phaseRot_eq h0
    (bordered_bijective_of_injective (P.compactResolvent_spaceDeriv hE (t, x₀)) hinj)] with x hx hx0
  obtain ⟨θ, hθ⟩ := hx hx0
  obtain ⟨g, hg⟩ := hF.phase θ
  obtain ⟨γ, hγ, him, -⟩ := hgauge g
  exact ⟨γ, hγ, P.base_regular, by rw [← hθ, ← hg]; exact him x⟩

/-- **Finitely many orbits**: at a parameter at which every monopole is non-degenerate finitely
many configurations meet every gauge orbit of monopoles. -/
theorem PathData.exists_finite_representatives (P : PathData he u) (hE : finrank ℝ E = 3)
    (hfs : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (P.frame p.1) p.2 i j) {k : ℕ}
    (hP : ∀ t, P.pert t ∈ restrictedPerturbations (P.isFrame t) (P.field t) k) (t : ℝ)
    (hnd : ∀ c, IsMonopole (P.isFrame t) (P.field t) (P.pert t) c →
      IsNondegenerate (P.isFrame t) (P.field t) (P.pert t) c) :
    ∃ R : Finset (Configuration (P.isFrame t)),
      ∀ c, IsMonopole (P.isFrame t) (P.field t) (P.pert t) c →
        ∃ r ∈ R, GaugeEquivalent (P.isFrame t) (P.field t) c r := by
  classical
  obtain ⟨T, hT⟩ := exists_configurationTransport he (P.isFrame t)
  have hTeq := fun f g => gaugeEquivalent_iff_of_transportJet he (P.isFrame t) P.base_regular
    (P.field_regular t) (P.direction_eq t) (hT f) (hT g)
  obtain ⟨K, hK, hKz, hKc⟩ := P.exists_compactPiece hE hfs (isCompact_singleton (x := t))
  have hloc : ∀ z ∈ K, {y : ℝ × coclosedSlice he |
      y ∈ K → GaugeEquivalent he u y.2.1 z.2.1} ∈ 𝓝 z := by
    rintro ⟨s, x₀⟩ hz
    obtain ⟨hs, hz0⟩ := hKz _ hz
    obtain rfl : s = t := hs
    filter_upwards [(continuous_snd.tendsto (s, x₀)).eventually
      (P.eventually_gaugeEquivalent hE hP hnd hz0)] with y hy hyK
    obtain ⟨hys, hy0⟩ := hKz y hyK
    exact hy (by rwa [show (s, y.2) = y from Prod.ext hys.symm rfl])
  obtain ⟨S, hS, hcov⟩ := hK.elim_nhds_subcover _ hloc
  refine ⟨S.image fun z => T z.2.1, fun c hc => ?_⟩
  obtain ⟨f, rfl⟩ := T.surjective c
  obtain ⟨Pj, hPj⟩ := Manifold.SobolevEmbedding.exists_jetComp he
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨f', hff', hdiv⟩ := exists_gaugeEquivalent_coclosed hPj hE P.base_regular f
  have hm := (((hTeq f f').1 hff').isMonopole_iff hE).1 hc
  obtain ⟨y, hy, hyK⟩ := hKc (t, ⟨f', mem_coclosedSlice.2 hdiv⟩) rfl
    ((P.family_eq_zero_iff_isMonopole hE (z := (t, ⟨f', mem_coclosedSlice.2 hdiv⟩)) (hT f')).2 hm)
  obtain ⟨z, hzS, hzy⟩ := mem_iUnion₂.1 (hcov hyK)
  exact ⟨T z.2.1, Finset.mem_image_of_mem _ hzS,
    (hTeq f z.2.1).1 ((hff'.trans hE hy).trans hE (hzy hyK))⟩

/-- **Off the wall a perturbation all of whose monopoles are non-degenerate is suitable.** -/
theorem isSuitable_of_forall_isNondegenerate (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η ∈ restrictedPerturbations he u k)
    (hnd : ∀ c, IsMonopole he u η c → IsNondegenerate he u η c) (k : ℕ) :
    IsSuitable he u k η := by
  obtain ⟨P, hfs, -, hP, h1, h2, h3, -, -, -⟩ := exists_pathData_of_perturbationPath hE he hu.1
    hu.2 he (fun x => by rw [frameMatrix_self]; exact Matrix.PosDef.one) hu.1 hu.2 rfl
    (η₀ := η) (η₁ := η) (ζ := η - η) (k := k) (hη k).1 (hη k).1
    (sub_mem_closedTwoForms (hη k).1 (hη k).1)
    fun t => by
      rw [sub_self, smul_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]
      exact hη k
  have key : ∀ {f : Fin 3 → (x : M) → TangentSpace I x} (hf : IsLocalFrameOn I E ∞ f univ)
      {v : (x : M) → TangentSpace I x} {ξ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ},
      f = e → v = u → ξ = η →
      ((∀ c, IsMonopole hf v ξ c → IsNondegenerate hf v ξ c) →
        ∃ R : Finset (Configuration hf), ∀ c, IsMonopole hf v ξ c →
          ∃ r ∈ R, GaugeEquivalent hf v c r) →
      ∃ R : Finset (Configuration he), ∀ c, IsMonopole he u η c →
        ∃ r ∈ R, GaugeEquivalent he u c r := by
    rintro f hf v ξ rfl rfl rfl h
    exact h hnd
  exact ⟨hη k, fun c hc => ⟨(hnd c hc).2.1, hnd c hc⟩,
    key (P.isFrame 0) h1 h2 h3 (P.exists_finite_representatives hE hfs hP 0), hu⟩

end SeibergWitten

end

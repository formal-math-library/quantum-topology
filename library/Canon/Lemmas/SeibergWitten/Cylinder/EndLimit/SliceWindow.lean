/-
Increments in the slices at one configuration have uniformly small tails on long necks.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Assembly
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.SliceTail
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Tails

/-!
# Uniform tails of increments in slices

Let growing parts of a manifold with a cylindrical end be identified with parts of closed
manifolds, and outside them let the configurations be the constant solution in a region of
parallel direction.  A slowly varying cut-off of the end, continued by `1` outside the
identified part, cuts an increment in the slice off to one bounded by the derivative of the
cut-off.  So increments small in square mean have uniformly small tails in `L²_1`.

## Main results

* `SeibergWitten.Cylinder.exists_extend_one`: cut-offs continued by `1`.
* `SeibergWitten.Cylinder.exists_setIntegral_tail_le`: the tails.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.FrameHodge

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The jet of the triple of a pair has the norm of the jet. -/
theorem norm_pairJetToTriple (J : C₇ × (Fin 3 → C₇)) : ‖pairJetToTriple J‖ = ‖J‖ := by
  have h : ‖fun i => pairToTriple (J.2 i)‖ = ‖J.2‖ := by
    simp only [Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ => NNReal.eq ?_
    exact norm_pairToTriple _
  rw [Prod.norm_def, Prod.norm_def]
  exact congrArg₂ max (norm_pairToTriple J.1) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- **A cut-off which is one off a compact part of the source, continued by one.** -/
theorem exists_extend_one {e : Fin 3 → (x : M) → TangentSpace I x}
    {e' : Fin 3 → (x : N) → TangentSpace I x} {j : OpenPartialHomeomorph N M}
    (hj : IsFrameIdentification e' e j) {θ : N → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) {K : Set N}
    (hK : IsCompact K) (hKs : K ⊆ j.source) (h1 : ∀ x ∉ K, θ x = 1) (habs : ∀ x, |θ x| ≤ 1)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ i x, |frameDeriv e' i θ x| ≤ d) :
    ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ζ ∧ (∀ x ∈ j.source, ζ (j x) = θ x) ∧
      (∀ y, y ∉ j '' K → ζ =ᶠ[𝓝 y] fun _ => 1) ∧ (∀ y, |ζ y| ≤ 1) ∧
      ∀ i y, |frameDeriv e i ζ y| ≤ d := by
  classical
  set ζ := j.target.piecewise (θ ∘ j.symm) fun _ => (1 : ℝ) with hζ
  have hin : ∀ y ∈ j.target, ζ =ᶠ[𝓝 y] θ ∘ j.symm := fun y hy =>
    eventually_of_mem (j.open_target.mem_nhds hy) fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hclosed : IsClosed (j '' K) :=
    (hK.image_of_continuousOn (j.continuousOn.mono hKs)).isClosed
  have hout : ∀ y, y ∉ j '' K → ζ =ᶠ[𝓝 y] fun _ => 1 := fun y hy =>
    eventually_of_mem (hclosed.isOpen_compl.mem_nhds hy) fun z hz => by
      by_cases hzt : z ∈ j.target
      · rw [hζ, piecewise_eq_of_mem _ _ _ hzt]
        exact h1 _ fun hk => hz ⟨_, hk, j.right_inv hzt⟩
      · rw [hζ, piecewise_eq_of_notMem _ _ _ hzt]
  have hnot : ∀ y, y ∉ j.target → y ∉ j '' K := fun y hy ⟨x, hx, hxy⟩ =>
    hy (hxy ▸ j.map_source (hKs hx))
  refine ⟨ζ, fun y => ?_, fun x hx => ?_, hout, fun y => ?_, fun i y => ?_⟩
  · by_cases hy : y ∈ j.target
    · exact (hθ.contMDiffAt.comp y (hj.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds hy))).congr_of_eventuallyEq (hin y hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hout y (hnot y hy))
  · rw [hζ, piecewise_eq_of_mem _ _ _ (j.map_source hx), Function.comp_apply, j.left_inv hx]
  · by_cases hy : y ∈ j.target
    · rw [(hin y hy).eq_of_nhds]
      exact habs _
    · rw [(hout y (hnot y hy)).eq_of_nhds, abs_one]
  · by_cases hy : y ∈ j.target
    · have h : frameDeriv e i ζ y = frameDeriv e i (θ ∘ j.symm) y :=
        congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (e i y))
          ((hin y hy).mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
      rw [h, hj.symm.frameDeriv_comp hy i (hθ.mdifferentiableAt (by simp))]
      exact hd i _
    · have h : frameDeriv e i ζ y = frameDeriv e i (fun _ => (1 : ℝ)) y :=
        congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (e i y))
          ((hout y (hnot y hy)).mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
      rw [h, frameDeriv_fun_const, abs_zero]
      exact hd0

section Tail

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {e : ℕ → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ k, IsLocalFrameOn I E ∞ (e k) univ}
  {u : ℕ → (x : M) → TangentSpace I x}
  {η : ℕ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u' : (x : N) → TangentSpace I x} {τ : N → ℝ} {j : ℕ → OpenPartialHomeomorph N M}

/-- **The tails of increments in the slices** are uniformly small in `L²_1`. -/
theorem exists_setIntegral_tail_le (hend : IsCylindricalEnd he' u' τ)
    (hj : ∀ k, IsFrameIdentification e' (e k) (j k))
    (hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ x ≤ m → x ∈ (j k).source)
    (hu : ∀ k, ContMDiff I I.tangent ∞ (fun x => (⟨x, u k x⟩ : TangentBundle I M)) ∧
      ∀ x, u k x ≠ 0)
    {c : ℕ → M → C₇} (hc : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (c k)) {R₁ b s : ℝ} (hs : s ≠ 0)
    (hV : ∀ k, ∃ V, IsParallelRegion (he k) (u k) V ∧ tailSet (j k) τ R₁ ⊆ V ∧
      ∀ x ∈ V, ∀ i l m, |structureFunction (he k) i l m x| ≤ b)
    (hneck : ∀ k, ∀ y ∈ tailSet (j k) τ R₁, c k y = ((s : ℍ[ℝ]), 0) ∧
      (∀ i, frameDeriv (e k) i (c k) y = 0) ∧
      seibergWittenAt (he k) (u k) (η k) y (((s : ℍ[ℝ]), 0), fun _ => 0) = 0)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ k (J : ↥(frameSobolevJets V₈ (he k))),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume (e k)) ≤ ENNReal.ofReal (S * ‖J‖))
    {h : ∀ k, Configuration (he k)}
    (hslice : ∀ k, IsInSlice (he k) (u k) (smoothJet (he k) (hc k)) (h k))
    (hmon : ∀ k, IsMonopole (he k) (u k) (η k) (smoothJet (he k) (hc k) + h k)) {B ε : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ k, ∀ᵐ x ∂frameVolume (e k), ‖((smoothJet (he k) (hc k) + h k).1 x).1.1‖ ≤ B)
    (hε : ∀ k, ‖jetValue (he k) C₇ (h k)‖ ≤ ε)
    (hsmall : sliceTailFactor s b S * √((B + |s|) * ε) ≤ 1 / 2) :
    ∀ δ > 0, ∃ m : ℝ, ∀ᶠ k in atTop,
      ∫ y in tailSet (j k) τ m, ‖(h k).1 y‖ ^ 2 ∂frameVolume (e k) ≤ δ := by
  intro δ hδ
  obtain ⟨θ, C, hC0, hθ⟩ := hend.exists_tailCutoff
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  set A : ℝ := 2 * neckConstant s b * ‖principalCLM‖
  have hlim : Tendsto (fun i : ℕ => (A * (C / ((i : ℝ) + 1)) * ε) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i : ℕ => C / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (((h0.const_mul A).mul_const ε).pow 2)
  obtain ⟨i, hi, hiR⟩ := ((hlim.eventually (ge_mem_nhds hδ)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R₁))).exists
  obtain ⟨hθi, hθc, hθv⟩ := hθ i
  set K := tsupport fun x => 1 - θ i x
  obtain ⟨m, hm⟩ := (hθc.isCompact.image hend.contMDiff.continuous).bddAbove
  refine ⟨max m i, (hexh (max m i)).mono fun k hk => ?_⟩
  have hKs : K ⊆ (j k).source := fun x hx =>
    hk x ((hm (mem_image_of_mem _ hx)).trans (le_max_left _ _))
  obtain ⟨ζ, hζs, hζj, hζ1, hζabs, hζd⟩ := exists_extend_one (hj k) hθi.contMDiff hθc.isCompact
    hKs (fun x hx => (sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport
      (f := fun x => 1 - θ i x) hx)).symm) (fun x => (hθv x).1)
    (d := C / ((i : ℝ) + 1)) (by positivity) fun l x => (hθv x).2.2 l
  have hζb : IsBoundedCutoff (e k) ζ := ⟨hζs, max 1 (C / ((i : ℝ) + 1)), fun y =>
    ⟨(hζabs y).trans (le_max_left _ _), fun l => (hζd l y).trans (le_max_right _ _)⟩⟩
  set O := (j k).source ∩ τ ⁻¹' Iio (i : ℝ)
  have hO : IsOpen O := (j k).open_source.inter (isOpen_Iio.preimage hend.contMDiff.continuous)
  have hsupp : tsupport ζ ⊆ tailSet (j k) τ R₁ := by
    refine (closure_minimal (fun y hy => ?_) ((j k).isOpen_image_of_subset_source hO
      inter_subset_left).isClosed_compl).trans fun y hy => ?_
    · rintro ⟨x, hx, rfl⟩
      exact hy (by rw [hζj x hx.1, (hθv x).2.1 (le_of_lt hx.2)])
    · by_cases hyt : y ∈ (j k).target
      · exact Or.inr ⟨hyt, hiR.trans_le (not_lt.1 fun hlt =>
          hy ⟨_, ⟨(j k).map_target hyt, hlt⟩, (j k).right_inv hyt⟩)⟩
      · exact Or.inl hyt
  obtain ⟨V, hVp, hVt, hVb⟩ := hV k
  obtain ⟨P, hP⟩ := SobolevEmbedding.exists_jetComp (he k) pairToTriple
  have hPK : ((P (h k)).1 : M → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume (e k)]
      fun x => pairJetToTriple ((h k).1 x) := hP (h k)
  have hZ := norm_jetSmul_le_of_slice (hu k) (hc k) hVp hVb hs hζb
    (d := C / ((i : ℝ) + 1)) (by positivity) hζd (hsupp.trans hVt)
    (fun y hy => ⟨(hneck k y (hsupp hy)).1, (hneck k y (hsupp hy)).2.1⟩)
    (fun y hy => (hneck k y (hsupp hy)).2.2) hS0 (hS k) (hslice k) (hmon k) hB0 (hB k) (hε k)
    hsmall hPK
  set Z := jetSmul (he k) hζb (P (h k))
  have hT := measurableSet_tailSet (j k) hend.contMDiff.continuous (max m i)
  have hI : ∫ y in tailSet (j k) τ (max m i), ‖(h k).1 y‖ ^ 2 ∂frameVolume (e k) ≤ ‖Z‖ ^ 2 := by
    rw [Submodule.coe_norm, norm_sq_lp]
    refine le_of_eq_of_le (setIntegral_congr_ae hT ?_) (setIntegral_le_integral
      (Lp.memLp Z.1).norm.integrable_sq (ae_of_all _ fun y => sq_nonneg _))
    filter_upwards [coeFn_jetSmul (he k) hζb (P (h k)), hPK] with y h1 h2 hy
    have hnot : y ∉ j k '' K := by
      rintro ⟨x, hxK, rfl⟩
      rcases hy with hy | ⟨-, hlt⟩
      · exact hy ((j k).map_source (hKs hxK))
      · simp only [mem_preimage, mem_ofPred_eq, (j k).left_inv (hKs hxK)] at hlt
        exact absurd ((hm (mem_image_of_mem _ hxK)).trans (le_max_left _ _)) (not_le.2 hlt)
    have hd0 : ∀ l, frameDeriv (e k) l ζ y = 0 := fun l => by
      refine (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (e k l y))
        ((hζ1 y hnot).mfderiv_eq (I := I) (I' := 𝓘(ℝ)))).trans ?_
      exact frameDeriv_fun_const (e k) l (1 : ℝ) y
    rw [h1, (hζ1 y hnot).eq_of_nhds]
    simp only [hd0, one_smul, zero_smul, add_zero, Prod.mk.eta, h2, norm_pairJetToTriple]
  exact (hI.trans (pow_le_pow_left₀ (norm_nonneg _) hZ 2)).trans hi

end Tail

end SeibergWitten.Cylinder

end

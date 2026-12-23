/-
The size of solutions of the linearised equation along the lines of a still set.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.InnerPart
import Canon.Lemmas.SeibergWitten.VortexEnd.LineInequality

/-!
# Solutions along lines

Beside a still set a surface contains lines that do not move. There the part of a solution of the
linearised equation across the surface is a complex function on a half plane. The norm in mean
square of the solution, defined by a section with zeros on the surface, is that of the function.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.normalMean_sq_eq_line`
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexLine SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
  {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {Ω G : Set (ℝ × Y)} {σ' P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {X : ℝ × Y → ℍ[ℝ]}

/-- **The norm along a line.** -/
theorem StillSet.HasSurface.normalMean_sq_eq_line (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
    (hN : N.IsSlow 1) (hS : IsCurveSetting he u v Ω σ' P B d foot R)
    (hX : IsNormalSolutionOver he (N.unitField v) (N.surface V Z) (N.offZeros T) X)
    (hM : ∃ M, ∀ p, ‖X p‖ ≤ M)
    (hG : IsSurfacePart v (N.unitField v) Ω σ' (N.surface V Z) (N.offZeros T) G)
    (hGV : ∀ p ∈ G, p.2 ∉ V) {j : J} {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g
      (univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}))
    (hgX : ∀ t x, ∃ c, (N.chart j).frame (c, g (t, x)) = X (t, (N.chart j).toFun (x, 0)))
    {χ : ℝ → Y → ℝ} (hχ : IsTestField G χ) (hχj : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2,
      p.2 ∈ (N.chart j).toFun '' (N.chart j).region) :
    let U := {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}
    let f (z : ℝ × ℝ) : ℝ := (χ z.1 ((N.chart j).toFun (z.2, 0)) * ‖g z‖) ^ 2
    IntegrableOn f (univ ×ˢ U) ∧ normalMean e σ' foot X χ ^ 2 = ∫ z in univ ×ˢ U, f z := by
  intro U φ
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_normalMean_sq_eq hS hX hG hM hχ
  have hf0 (t : ℝ) (y : Y) (h : f t y ≠ 0) : (t, y) ∈ tsupport fun p : ℝ × Y => χ p.1 p.2 :=
    subset_tsupport _ (mt (h1 t y) h)
  have hL := (N.chart j).isFlatLine
  have hc : Continuous (N.chart j).length := hL.contDiff.continuous
  let F (ζ : ℂ) : ℝ × Y := (ζ.re, (N.chart j).toFun (ζ.im, 0))
  have hF : F = fun ζ => (N.chart j).lineBox 0 0 1 (ζ, 0) := by
    ext ζ <;> simp [F, FlatChart.lineBox]
  let U' : Set ℂ := {ζ | ζ.im ∈ U ∧ F ζ ∈ G}
  let K : Set ℂ := {ζ | ζ.im ∈ U ∧ F ζ ∈ tsupport fun p : ℝ × Y => χ p.1 p.2}
  have hW : IsOpen {ζ : ℂ | (ζ.im, (0 : ℂ)) ∈ (N.chart j).source} :=
    hL.isFlatRegion.isOpen.preimage (by fun_prop)
  have hUW {ζ : ℂ} (hζ : ζ.im ∈ U) : (ζ.im, (0 : ℂ)) ∈ (N.chart j).source :=
    (N.chart j).closure_subset (subset_closure hζ.1)
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F
      {ζ : ℂ | (ζ.im, (0 : ℂ)) ∈ (N.chart j).source} :=
    reCLM.contDiff.contMDiff.contMDiffOn.prodMk (hL.isFlatRegion.contMDiffOn.comp
      (imCLM.contDiff.prodMk contDiff_const).contMDiff.contMDiffOn fun ζ hζ => hζ)
  have hUo : IsOpen {ζ : ℂ | ζ.im ∈ U} := ((N.chart j).isOpen_region.preimage
    (show Continuous fun ζ : ℂ => (ζ.im, (0 : ℂ)) by fun_prop)).inter
      (isOpen_lt continuous_const (hc.comp continuous_im))
  have hU' : IsOpen U' := (hFs.continuousOn.mono fun ζ (hζ : ζ ∈ {ζ : ℂ | ζ.im ∈ U}) =>
    hUW hζ).isOpen_inter_preimage hUo hG.isOpen
  have hK : IsCompact K := by
    have h4 : K = {ζ : ℂ | (ζ.im, (0 : ℂ)) ∈ closure (N.chart j).region ∧
        0 ≤ (N.chart j).length ζ.im} ∩ F ⁻¹' tsupport fun p : ℝ × Y => χ p.1 p.2 := by
      refine Set.ext fun ζ => ⟨fun h4 => ⟨⟨subset_closure h4.1.1, h4.1.2.le⟩, h4.2⟩, fun h4 => ?_⟩
      obtain ⟨q, hq, hqy⟩ := hχj _ h4.2
      obtain rfl := hL.injOn ((N.chart j).closure_subset (subset_closure hq))
        ((N.chart j).closure_subset h4.1.1) hqy
      refine ⟨⟨hq, h4.1.2.lt_of_ne' fun h5 => ?_⟩, h4.2⟩
      refine h.field_ne_zero (.inr (mem_iUnion.2 ⟨j, _, subset_closure hq, rfl⟩))
        (hGV _ (hχ.2.2 h4.2)) ?_
      rw [hL.field_apply _ ((N.chart j).closure_subset (subset_closure hq))]
      simp [h5, ZeroLine.acrossField]
    rw [h4]
    refine ((hχ.2.1.isCompact.image continuous_fst).reProdIm
      ((N.chart j).isCompact_closure.image continuous_fst)).of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hFs.continuousOn.mono fun ζ hζ =>
          (N.chart j).closure_subset hζ.1) ?_ (isClosed_tsupport _)) fun ζ hζ =>
            ⟨⟨F ζ, hζ.2, rfl⟩, ⟨_, hζ.1.1, rfl⟩⟩
    exact (isClosed_closure.preimage (show Continuous fun ζ : ℂ => (ζ.im, (0 : ℂ)) by
      fun_prop)).inter (isClosed_le continuous_const (hc.comp continuous_im))
  have hKU : K ⊆ U' := fun ζ hζ => ⟨hζ.1, hχ.2.2 hζ.2⟩
  have hFZ {ζ : ℂ} (hζ : ζ.im ∈ U) : F ζ ∈ N.surface V Z := .inr ⟨j, ζ.im, hζ.1, hζ.2, rfl⟩
  have hFb {ζ : ℂ} (hζ : (ζ.im, (0 : ℂ)) ∈ (N.chart j).source) :
      boxQuaternion he ((N.chart j).lineBox 0 0 1) (ζ, 0) = (N.chart j).frame :=
    ContinuousLinearMap.ext fun x => by
      rw [(N.chart j).boxQuaternion_lineBox (by simpa using hζ), smul_apply, one_smul]
  have hFm {ζ : ℂ} (hζ : (ζ.im, (0 : ℂ)) ∈ (N.chart j).source) :
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ((N.chart j).lineBox 0 0 1) (ζ, 0) := by
    have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (0 + 1 * p.1.im, ((1 : ℝ) : ℂ) * p.2) :=
      (contDiff_const.add (contDiff_const.mul (imCLM.contDiff.comp contDiff_fst))).prodMk
        (contDiff_const.mul contDiff_snd)
    have h5 : ContDiff ℝ ∞ fun p : ℂ × ℂ => 0 + 1 * p.1.re :=
      contDiff_const.add (contDiff_const.mul (reCLM.contDiff.comp contDiff_fst))
    exact (h5.contMDiff.contMDiffAt.prodMk ((hL.isFlatRegion.contMDiffAt (by simpa using hζ)).comp _
      h4.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
  have hFd {ζ : ℂ} (hζ : (ζ.im, (0 : ℂ)) ∈ (N.chart j).source) (c : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F ζ c =
        tangentVector e (F ζ) ((N.chart j).frame (c, 0)) := by
    rw [← hFb hζ, hF, tangentVector_boxQuaternion, boxDeriv_eq_mfderiv (hFm hζ)]
    exact DFunLike.congr_fun ((hFm hζ).hasMFDerivAt.comp ζ ((hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk
      (hasFDerivAt_const (0 : ℂ) ζ)).hasMFDerivAt).mfderiv c
  have hv {ζ : ℂ} (hζ : ζ.im ∈ U) (h4 : F ζ ∈ G) : v (F ζ).1 (F ζ).2 = (N.chart j).line := by
    rw [hG.field_eq _ h4]
    exact (N.unitField_eq (subset_closure hζ.1) v _).trans
      ((N.chart j).direction_line (hUW hζ) hζ.2)
  have key : normalMean e σ' foot X χ ^ 2 = ∫ ζ in K, φ (ζ.re, ζ.im) := by
    rw [h3, hS.curveIntegral_eq_of_inner_eq_zero hU' hK hKU (F := F) (h := fun _ => 1)
      (h' := fun _ => imQ (N.chart j).line) (hFs.mono fun ζ hζ => hUW hζ.1)
      (fun ζ hζ ζ' hζ' h4 => ?_) (fun ζ hζ => ⟨?_, ?_, one_ne_zero, ?_, ?_⟩) hf
      (fun ζ hζ _ => ⟨hG.subset hζ.2, (hG.mem_iff _ hζ.2).1 (hFZ hζ.1)⟩) fun t y h0 hy => ?_]
    · refine setIntegral_congr_fun hK.measurableSet fun ζ hζ => ?_
      have h4 := hχ.2.2 hζ.2
      have h5 := (hG.mem_iff _ h4).1 (hFZ hζ.1)
      have h6 : derivMap e σ' (F ζ) 1 = 0 := by
        have h7 := derivMap_boxQuaternion_eq_zero (he := he) (hFm (hUW hζ.1))
          hS.isNormalSection.contMDiff ((hU'.eventually_mem (hKU hζ)).mono fun z hz => by
            have h8 := (hG.mem_iff _ hz.2).1 (hFZ hz.1)
            rwa [hF] at h8) 1
        rw [hFb (hUW hζ.1)] at h7
        rw [hF]
        simpa [FlatChart.frame_apply] using h7
      obtain ⟨c, hc⟩ := hgX ζ.re ζ.im
      have h7 := norm_derivMap_eq hS.isNormalSection
        (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
        (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
        hS.dotProduct_self h5 (interior_subset (hG.subset h4)) h6 one_ne_zero (X (F ζ))
      have h8 : ‖derivMap e σ' (F ζ) (X (F ζ))‖ = ‖g (ζ.re, ζ.im)‖ := by
        rw [h7, hv hζ.1 h4, inv_one, mul_one, norm_one, mul_one, show X (F ζ) = _ from hc.symm,
          FlatChart.norm_frame_add]
        ring
      refine (congrArg (· * _) (h2 _ _ h5)).trans ?_
      rw [norm_one, one_pow, mul_one, ← mul_pow]
      exact congrArg (fun x => (χ (F ζ).1 (F ζ).2 * x) ^ 2) h8
    · have h5 := hL.injOn (hUW hζ.1) (hUW hζ'.1) (congrArg Prod.snd h4)
      exact Complex.ext (congrArg Prod.fst h4) (congrArg Prod.fst h5)
    · exact (hFd (hUW hζ.1) 1).trans (congrArg _ (by simp [FlatChart.frame_apply]))
    · exact (hFd (hUW hζ.1) I).trans (congrArg _ (by simp [FlatChart.frame_apply]))
    · rw [norm_one, norm_imQ hL.isFlatRegion.dotProduct_line]
    · have h4 := LargeField.inner_imQ_mul (N.chart j).line 1 1
      rw [mul_one, real_inner_comm] at h4
      linarith
    · have h4 := hf0 t y hy
      obtain ⟨q, hq, hqy⟩ := hχj _ h4
      have h5 := (hG.mem_iff _ (hχ.2.2 h4)).2 h0
      rw [show y = (N.chart j).toFun q from hqy.symm, h.mem_surface_iff hq
        (by simpa using (hN j).1 q.1)] at h5
      obtain ⟨x, z⟩ := q
      obtain rfl : z = 0 := h5.1
      have h6 : F ⟨t, x⟩ = (t, y) := Prod.ext rfl hqy
      exact ⟨⟨t, x⟩, ⟨⟨hq, h5.2⟩, h6 ▸ h4⟩, h6⟩
  have h4 : ∀ ζ ∈ {ζ : ℂ | ζ.im ∈ U} \ K, φ (ζ.re, ζ.im) = 0 := fun ζ hζ => by
    have h4 : χ ζ.re ((N.chart j).toFun (ζ.im, 0)) = 0 :=
      not_not.1 fun h4 => hζ.2 ⟨hζ.1, subset_tsupport (fun p : ℝ × Y => χ p.1 p.2) (a := F ζ) h4⟩
    simp [φ, h4]
  have h5 : ContinuousOn (fun ζ : ℂ => φ (ζ.re, ζ.im)) {ζ : ℂ | ζ.im ∈ U} :=
    ((hχ.1.continuous.comp_continuousOn (hFs.continuousOn.mono fun ζ hζ => hUW hζ)).mul
      (hg.comp (f := fun ζ : ℂ => (ζ.re, ζ.im)) (by fun_prop) fun ζ hζ => ⟨trivial, hζ⟩).norm).pow 2
  have h6 := (ContinuousOn.integrableOn_compact (μ := volume) hK (h5.mono fun ζ hζ =>
    hζ.1)).of_forall_sdiff_eq_zero hUo.measurableSet h4
  have h7 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hUo.measurableSet
    (fun ζ hζ => hζ.1) h4
  have h8 := Complex.volume_preserving_equiv_real_prod
  have h9 : {ζ : ℂ | ζ.im ∈ U} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ U) := by
    ext ζ
    simp [measurableEquivRealProd]
  rw [h9] at h6 h7
  exact ⟨(h8.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).1 h6,
    key.trans (h7.symm.trans (h8.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      φ _))⟩

end SeibergWitten.VortexEnd

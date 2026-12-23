import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Connect
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# Tubes with given ends

A map of space into an oriented three-manifold that is a positive local diffeomorphism along the
segment of the first axis is changed near the two ends of the segment into two given maps that
agree with it on the axis. The result is a positive embedding of a thin tube.

## Main results

* `exists_tube`: the changed map, on a neighbourhood of the segment;
* `slabBox`, `isPositiveEmbedding_comp_slabBox`: thin tubes as positive embeddings of space.
-/

noncomputable section

open Set Filter Metric Real Function
open scoped Manifold ContDiff Topology

namespace Canon.GraphSplitting

/-- The point of the first axis with the given coordinate. -/
def axisPoint (σ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[σ, 0, 0]

/-- The segment of the first axis of the given half length. -/
def axisSegment (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := axisPoint '' Icc (-r) r

/-- The axis is a smooth curve. -/
theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint :=
  (contDiff_piLp 2).2 fun l => by fin_cases l <;> simp [axisPoint] <;> fun_prop

/-- Segments of the axis are compact. -/
theorem isCompact_axisSegment (r : ℝ) : IsCompact (axisSegment r) :=
  isCompact_Icc.image contDiff_axisPoint.continuous

/-- Near a compact part of the axis an open set contains a cylinder. -/
theorem exists_cylinder_subset {J : Set ℝ} (hJ : IsCompact J) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hJU : axisPoint '' J ⊆ U) :
    ∃ η > 0, ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ∈ J → |y 1| ≤ η → |y 2| ≤ η → y ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (hJ.image contDiff_axisPoint.continuous).exists_thickening_subset_open hU hJU
  refine ⟨δ / 2, half_pos hδ, fun y h0 h1 h2 => hsub (mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ h0, ?_⟩)⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
  simp only [axisPoint, Real.dist_eq, sq_abs]
  simp
  nlinarith [abs_nonneg (y 1), abs_nonneg (y 2), sq_abs (y 1), sq_abs (y 2)]

/-- On space a map preserves the standard orientation exactly when the determinant of its
derivative is positive. -/
theorem preservesOrientationAt_iff_det_pos
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 3)} :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f y ↔
      0 < LinearMap.det (fderiv ℝ f y).toLinearMap := by
  rw [← Skein.Closure.differential_eq_fderiv]
  exact preservesOrientation_self_iff_det_pos _ _

/-- The determinant of a map fixing the first coordinate vector. -/
theorem det_eq_transDet (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : D (axisPoint 1) = axisPoint 1) :
    LinearMap.det D.toLinearMap =
      transDet (D (EuclideanSpace.single 1 1), D (EuclideanSpace.single 2 1)) := by
  have h0 : D (EuclideanSpace.single 0 1) = axisPoint 1 := by
    rw [show (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = axisPoint 1 by
      ext l; fin_cases l <;> simp [axisPoint]]
    exact h
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, transDet, h0, axisPoint]
  try ring

/-- The affine-in-the-fibre map with a given frame along the axis. -/
def frameTube (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint (y 0) + y 1 • (γ (y 0)).1 + y 2 • (γ (y 0)).2

/-- The linear map with the given two transverse columns. -/
def frameMap₂ (a : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (axisPoint 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight a.1 +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight a.2

/-- The axis as a multiple of the first coordinate vector. -/
theorem axisPoint_eq_smul (σ : ℝ) : axisPoint σ = σ • axisPoint 1 := by
  ext l; fin_cases l <;> simp [axisPoint]

/-- A linear map is determined by the first coordinate vector and its transverse columns. -/
theorem eq_frameMap₂ (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : D (axisPoint 1) = axisPoint 1) :
    D = frameMap₂ (D (EuclideanSpace.single 1 1), D (EuclideanSpace.single 2 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • axisPoint 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext l; fin_cases l <;> simp [axisPoint]
  conv_lhs => rw [hv]
  simp [frameMap₂, h]

/-- The determinant of the map with given columns. -/
theorem det_frameMap₂ (a : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (frameMap₂ a).toLinearMap = transDet a := by
  rw [det_eq_transDet] <;> simp [frameMap₂, axisPoint]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- A line in the first axis has the unit velocity. -/
theorem hasDerivAt_axisPoint (σ : ℝ) : HasDerivAt axisPoint (axisPoint 1) σ := by
  simpa [← axisPoint_eq_smul] using ((hasDerivAt_id σ).smul_const
    (axisPoint 1)).congr_of_eventuallyEq
    (.of_forall fun t => axisPoint_eq_smul t)

omit [T2Space M] in
/-- **End coordinates.** A map agreeing with an injective local diffeomorphism on a part of the
axis is read in it by coordinates fixing that part, with positive transverse columns. -/
theorem exists_endCoord {o : ManifoldOrientation I M} {G En : EuclideanSpace ℝ (Fin 3) → M}
    {W₀ : Set (EuclideanSpace ℝ (Fin 3))} (hW₀ : IsOpen W₀) (hG : ContMDiffOn (𝓡 3) I ∞ G W₀)
    (hinj : InjOn G W₀) (hpos : ∀ y ∈ W₀, PreservesOrientationAt (standardOrientation 3) o G y)
    (hE : ContMDiff (𝓡 3) I ∞ En)
    (hEpos : ∀ σ, PreservesOrientationAt (standardOrientation 3) o En (axisPoint σ))
    {J : Set ℝ} (hJ : IsOpen J) (hJW : ∀ σ ∈ J, axisPoint σ ∈ W₀)
    (hEeq : ∀ σ ∈ J, En (axisPoint σ) = G (axisPoint σ)) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 3))) (Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (cols : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      IsOpen D ∧ (∀ y ∈ D, y 0 ∈ J) ∧ ContDiffOn ℝ ∞ Ψ D ∧ ContDiffOn ℝ ∞ cols J ∧
      (∀ y ∈ D, G (Ψ y) = En y) ∧
      ∀ σ ∈ J, axisPoint σ ∈ D ∧ Ψ (axisPoint σ) = axisPoint σ ∧ cols σ ∈ positivePairs ∧
        HasFDerivAt Ψ (frameMap₂ (cols σ)) (axisPoint σ) := by
  have hinv : ∀ y ∈ W₀, map G (𝓝 y) = 𝓝 (G y) ∧
      ContMDiffAt I (𝓡 3) ∞ (invFunOn G W₀) (G y) := fun y hy =>
    map_nhds_and_contMDiffAt_invFunOn hW₀ hG hinj hy (hpos y hy).bijective
  have himo : IsOpen (G '' W₀) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [← (hinv y hy).1]
    exact image_mem_map (hW₀.mem_nhds hy)
  set Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := invFunOn G W₀ ∘ En
  set D : Set (EuclideanSpace ℝ (Fin 3)) := (fun y => y 0) ⁻¹' J ∩ En ⁻¹' (G '' W₀)
  have hDo : IsOpen D :=
    (hJ.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      (himo.preimage hE.continuous)
  have hΨ : ContDiffOn ℝ ∞ Ψ D := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hy.2
    exact (contMDiffAt_iff_contDiffAt.1 ((hzy ▸ (hinv z hz).2).comp y (hE y))).contDiffWithinAt
  have hax : ∀ σ ∈ J, axisPoint σ ∈ D ∧ Ψ (axisPoint σ) = axisPoint σ := fun σ hσ => by
    refine ⟨⟨by simpa [axisPoint] using hσ, ⟨_, hJW σ hσ, (hEeq σ hσ).symm⟩⟩, ?_⟩
    show invFunOn G W₀ (En (axisPoint σ)) = _
    rw [hEeq σ hσ]
    exact hinj.leftInvOn_invFunOn (hJW σ hσ)
  have hd : ∀ σ ∈ J, HasFDerivAt Ψ (fderiv ℝ Ψ (axisPoint σ)) (axisPoint σ) := fun σ hσ =>
    (((hΨ.contDiffAt (hDo.mem_nhds (hax σ hσ).1))).differentiableAt (by simp)).hasFDerivAt
  set cols : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun σ =>
    (fderiv ℝ Ψ (axisPoint σ) (EuclideanSpace.single 1 1),
      fderiv ℝ Ψ (axisPoint σ) (EuclideanSpace.single 2 1))
  have hfix : ∀ σ ∈ J, fderiv ℝ Ψ (axisPoint σ) (axisPoint 1) = axisPoint 1 := fun σ hσ => by
    refine (((hd σ hσ).comp_hasDerivAt σ (hasDerivAt_axisPoint σ)).congr_of_eventuallyEq ?_).unique
      (hasDerivAt_axisPoint σ)
    filter_upwards [hJ.mem_nhds hσ] with t ht using ((hax t ht).2).symm
  refine ⟨D, Ψ, cols, hDo, fun y hy => hy.1, hΨ, ?_, fun y hy => invFunOn_eq hy.2, fun σ hσ =>
    ⟨(hax σ hσ).1, (hax σ hσ).2, ?_, ?_⟩⟩
  · have hf := ((hΨ.fderiv_of_isOpen (m := ∞) hDo (by simp))).comp contDiff_axisPoint.contDiffOn
      fun σ hσ => (hax σ hσ).1
    exact (hf.clm_apply contDiffOn_const).prodMk (hf.clm_apply contDiffOn_const)
  · show 0 < transDet (cols σ)
    rw [← det_eq_transDet _ (hfix σ hσ), ← preservesOrientationAt_iff_det_pos]
    have hW := hJW σ hσ
    refine PreservesOrientationAt.of_comp_left (g := G) (by rw [(hax σ hσ).2]; exact hpos _ hW)
      ((hEpos σ).congr ?_) ?_ (hd σ hσ).differentiableAt.mdifferentiableAt
    · filter_upwards [hDo.mem_nhds (hax σ hσ).1] with y hy using invFunOn_eq hy.2
    · rw [(hax σ hσ).2]
      exact (hG.contMDiffAt (hW₀.mem_nhds hW)).mdifferentiableAt (by simp)
  · rw [← eq_frameMap₂ _ (hfix σ hσ)]
    exact hd σ hσ

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- The map with a given frame is smooth where the frame is, fixes the axis and has the frame as
its derivative there. -/
theorem frameTube_props {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} {J : Set ℝ}
    (hJ : IsOpen J) (hγ : ContDiffOn ℝ ∞ γ J) :
    ContDiffOn ℝ ∞ (frameTube γ) ((fun y => y 0) ⁻¹' J) ∧
      ∀ σ ∈ J, frameTube γ (axisPoint σ) = axisPoint σ ∧
        HasFDerivAt (frameTube γ) (frameMap₂ (γ σ)) (axisPoint σ) := by
  refine ⟨?_, fun σ hσ => ⟨by simp [frameTube, axisPoint], ?_⟩⟩
  · have h0 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => γ (y 0))
        ((fun y => y 0) ⁻¹' J) :=
      hγ.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).contDiffOn fun y hy => hy
    have hp : ∀ l : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y l := fun l =>
      contDiff_piLp_apply (p := 2) (i := l)
    have h1 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => axisPoint (y 0))
        ((fun y => y 0) ⁻¹' J) := (contDiff_axisPoint.comp (hp 0)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => (γ (y 0)).1)
        ((fun y => y 0) ⁻¹' J) := contDiff_fst.comp_contDiffOn h0
    have h3 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => (γ (y 0)).2)
        ((fun y => y 0) ⁻¹' J) := contDiff_snd.comp_contDiffOn h0
    exact (h1.add ((hp 1).contDiffOn.smul h2)).add ((hp 2).contDiffOn.smul h3)
  · have hj : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) (axisPoint σ) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hγd : DifferentiableAt ℝ γ ((axisPoint σ) 0) := by
      refine (hγ.contDiffAt ?_).differentiableAt (by simp)
      simpa [axisPoint] using hJ.mem_nhds hσ
    have hγy : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => γ (y 0))
        ((fderiv ℝ γ ((axisPoint σ) 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))
        (axisPoint σ) := HasFDerivAt.comp (axisPoint σ) hγd.hasFDerivAt (hj 0)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => axisPoint (y 0))
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (axisPoint 1)) (axisPoint σ) :=
      ((hj 0).smul_const (axisPoint 1)).congr_of_eventuallyEq
        (.of_forall fun y => axisPoint_eq_smul _)
    refine ((h1.add ((hj 1).smul hγy.fst)).add ((hj 2).smul hγy.snd)).congr_fderiv ?_
    ext v
    simp [frameMap₂, axisPoint]

/-- **Tubes with given ends.** A map that is a positive local diffeomorphism along the axis and
injective there can be changed, off the middle, to agree with given maps at both ends. -/
theorem exists_tube {o : ManifoldOrientation I M} {G : EuclideanSpace ℝ (Fin 3) → M}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (hG : ContMDiffOn (𝓡 3) I ∞ G Ω)
    (hseg : axisSegment (5 / 2) ⊆ Ω) (hinj : InjOn G (axisSegment (5 / 2)))
    (hpos : ∀ y ∈ axisSegment (5 / 2), PreservesOrientationAt (standardOrientation 3) o G y)
    {En : Bool → EuclideanSpace ℝ (Fin 3) → M} (hE : ∀ s, ContMDiff (𝓡 3) I ∞ (En s))
    (hEpos : ∀ s σ, PreservesOrientationAt (standardOrientation 3) o (En s) (axisPoint σ))
    (hEeq : ∀ s σ, 1 / 4 ≤ Skein.endSign s * σ → Skein.endSign s * σ ≤ 5 / 2 →
      En s (axisPoint σ) = G (axisPoint σ)) :
    ∃ T : EuclideanSpace ℝ (Fin 3) → M, ∃ W, IsOpen W ∧ axisSegment (12 / 5) ⊆ W ∧
      ContMDiffOn (𝓡 3) I ∞ T W ∧ InjOn T W ∧
      (∀ y ∈ W, PreservesOrientationAt (standardOrientation 3) o T y) ∧
      (∀ σ, |σ| ≤ 12 / 5 → T (axisPoint σ) = G (axisPoint σ)) ∧
      ∃ η > 0, ∀ s (y : EuclideanSpace ℝ (Fin 3)), 1 / 2 ≤ Skein.endSign s * y 0 →
        Skein.endSign s * y 0 ≤ 2 → |y 1| ≤ η → |y 2| ≤ η → T y = En s y := by
  obtain ⟨W₀, hW₀o, hsegW₀, hW₀Ω, hW₀inj, hW₀pos⟩ :=
    exists_isOpen_injOn_preservesOrientationAt (isCompact_axisSegment _) hΩ hseg
      (hG.of_le (by simp)) hinj hpos
  have hGW : ContMDiffOn (𝓡 3) I ∞ G W₀ := hG.mono hW₀Ω
  have hGat : ∀ y ∈ W₀, ContMDiffAt (𝓡 3) I ∞ G y := fun y hy => hGW.contMDiffAt (hW₀o.mem_nhds hy)
  have hin : ∀ σ, |σ| ≤ 5 / 2 → axisPoint σ ∈ W₀ := fun σ h => hsegW₀ ⟨σ, abs_le.1 h, rfl⟩
  set J : Bool → Set ℝ := fun s =>
    {σ | 1 / 4 < Skein.endSign s * σ ∧ Skein.endSign s * σ < 5 / 2}
  have hc0 : ∀ s, Continuous fun σ : ℝ => Skein.endSign s * σ := fun s => by fun_prop
  have hJo : ∀ s, IsOpen (J s) := fun s =>
    (isOpen_lt continuous_const (hc0 s)).inter (isOpen_lt (hc0 s) continuous_const)
  have habs : ∀ s, ∀ σ ∈ J s, |σ| ≤ 5 / 2 := fun s σ h => abs_le.2 (by
    obtain ⟨h, h'⟩ := h
    cases s <;> simp [Skein.endSign] at h h' <;> constructor <;> linarith)
  choose D Ψ cols hDo hDJ hΨ hcols hGΨ hax using fun s => exists_endCoord (J := J s) (En := En s)
    hW₀o hGW hW₀inj hW₀pos (hE s) (hEpos s) (hJo s) (fun σ hσ => hin σ (habs s σ hσ))
    fun σ hσ => hEeq s σ hσ.1.le hσ.2.le
  obtain ⟨γ, hγ, hγpos, hγl, hγr⟩ := exists_contDiff_join isOpen_positivePairs
    isPreconnected_positivePairs (f := cols false) (g := cols true) (l := -(5 / 2))
    (a' := -(3 / 10)) (a := -(1 / 4)) (b := 1 / 4) (b' := 3 / 10) (h := 5 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((hcols false).mono fun σ hσ => by
      simp [J, Skein.endSign]; constructor <;> linarith [hσ.1, hσ.2])
    (fun σ hσ => (hax false σ
      (by simp [J, Skein.endSign]; constructor <;> linarith [hσ.1, hσ.2])).2.2.1)
    ((hcols true).mono fun σ hσ => by simpa [J, Skein.endSign] using hσ)
    (fun σ hσ => (hax true σ (by simpa [J, Skein.endSign] using hσ)).2.2.1)
  -- The blend.
  set L := frameTube γ
  set χ : Bool → ℝ → ℝ := fun s σ => smoothTransition ((Skein.endSign s * σ - 7 / 20) * 10)
  set Φs : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun s y => L y + χ s (y 0) • (Ψ s y - L y)
  set Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    if 3 / 10 < y 0 then Φs true y else if y 0 < -(3 / 10) then Φs false y else L y
  set P : Set (EuclideanSpace ℝ (Fin 3)) := {y | -(5 / 2) < y 0 ∧ y 0 < 5 / 2}
  have hp0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 := by fun_prop
  have hPo : IsOpen P :=
    (isOpen_lt continuous_const hp0).inter (isOpen_lt hp0 continuous_const)
  obtain ⟨hL, hLd⟩ := frameTube_props isOpen_Ioo hγ
  have hLax : ∀ σ, L (axisPoint σ) = axisPoint σ := fun σ => by simp [L, frameTube, axisPoint]
  have hχ : ∀ s, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => χ s (y 0) := fun s =>
    smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_piLp_apply (p := 2))).sub contDiff_const).mul contDiff_const)
  have hχ0 : ∀ s σ, Skein.endSign s * σ ≤ 7 / 20 → χ s σ = 0 := fun s σ h =>
    smoothTransition.zero_of_nonpos (by linarith)
  have hΦmid : ∀ y : EuclideanSpace ℝ (Fin 3), |y 0| ≤ 7 / 20 → Φ y = L y := fun y hy => by
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    simp only [Φ, Φs]
    split_ifs with a b
    · simp [hχ0 true _ (by simpa [Skein.endSign] using h2)]
    · have e : χ false (y 0) = 0 := hχ0 false _ (by simp [Skein.endSign]; linarith [h1])
      simp [e]
    · rfl
  have hΦend : ∀ s (y : EuclideanSpace ℝ (Fin 3)), 3 / 10 < Skein.endSign s * y 0 →
      Φ y = Φs s y := fun s y hy => by
    cases s
    · simp [Skein.endSign] at hy
      simp [Φ, show y 0 < -(3 / 10) by linarith, show ¬ 3 / 10 < y 0 by linarith]
    · simp [Skein.endSign] at hy
      simp [Φ, show 3 / 10 < y 0 by linarith]
  set Z : Bool → Set (EuclideanSpace ℝ (Fin 3)) := fun s =>
    {y | 3 / 10 < Skein.endSign s * y 0} ∩ D s ∩ P
  set WΦ : Set (EuclideanSpace ℝ (Fin 3)) := {y | |y 0| < 7 / 20} ∪ Z true ∪ Z false
  have hWΦo : IsOpen WΦ :=
    ((isOpen_lt (by fun_prop) continuous_const).union
      (((isOpen_lt continuous_const (by fun_prop)).inter (hDo true)).inter hPo)).union
      (((isOpen_lt continuous_const (by fun_prop)).inter (hDo false)).inter hPo)
  have hZ : ∀ s, ∀ y ∈ Z s, Φ =ᶠ[𝓝 y] Φs s := fun s y hy => by
    filter_upwards [(isOpen_lt continuous_const
      (show Continuous fun z : EuclideanSpace ℝ
        (Fin 3) => Skein.endSign s * z 0 by fun_prop)).mem_nhds
        hy.1.1] with z hz using hΦend s z hz
  have hM : ∀ y : EuclideanSpace ℝ (Fin 3), |y 0| < 7 / 20 → Φ =ᶠ[𝓝 y] L := fun y hy => by
    filter_upwards
      [(isOpen_lt (show Continuous fun z : EuclideanSpace ℝ (Fin 3) => |z 0| by fun_prop)
      continuous_const).mem_nhds hy] with z hz using hΦmid z (le_of_lt hz)
  have hΦs : ∀ s, ∀ y ∈ Z s, ContDiffAt ℝ ∞ (Φs s) y := fun s y hy => by
    have hLy := hL.contDiffAt (hPo.mem_nhds hy.2)
    exact hLy.add ((hχ s).contDiffAt.smul
      (((hΨ s).contDiffAt ((hDo s).mem_nhds hy.1.2)).sub hLy))
  have hΦ : ContDiffOn ℝ ∞ Φ WΦ := by
    rintro y ((hy | hy) | hy) <;> refine ContDiffAt.contDiffWithinAt ?_
    · have hy' : |y 0| < 7 / 20 := hy
      have : y ∈ P := ⟨by linarith [(abs_lt.1 hy').1], by linarith [(abs_lt.1 hy').2]⟩
      exact (hL.contDiffAt (hPo.mem_nhds this)).congr_of_eventuallyEq (hM y hy')
    · exact (hΦs _ y hy).congr_of_eventuallyEq (hZ _ y hy)
    · exact (hΦs _ y hy).congr_of_eventuallyEq (hZ _ y hy)
  have haxW : ∀ σ, |σ| ≤ 12 / 5 → axisPoint σ ∈ WΦ := fun σ hσ => by
    obtain ⟨h1, h2⟩ := abs_le.1 hσ
    rcases lt_or_ge |σ| (7 / 20) with h | h
    · exact .inl (.inl (by simpa [axisPoint] using h))
    rcases le_or_gt 0 σ with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact .inl (.inr ⟨⟨by simp [axisPoint, Skein.endSign]; linarith,
        (hax true σ (by simp [J, Skein.endSign]; constructor <;> linarith)).1⟩,
        by simp [P, axisPoint]; constructor <;> linarith⟩)
    · rw [abs_of_neg h0] at h
      exact .inr ⟨⟨by simp [axisPoint, Skein.endSign]; linarith,
        (hax false σ (by simp [J, Skein.endSign]; constructor <;> linarith)).1⟩,
        by simp [P, axisPoint]; constructor <;> linarith⟩
  have hΦd : ∀ σ, |σ| ≤ 12 / 5 →
      Φ (axisPoint σ) = axisPoint σ ∧ HasFDerivAt Φ (frameMap₂ (γ σ)) (axisPoint σ) := by
    intro σ hσ
    have hσ' : |σ| < 5 / 2 := by linarith
    rcases lt_or_ge |σ| (7 / 20) with h | h
    · have h' : |(axisPoint σ) 0| < 7 / 20 := by simpa [axisPoint] using h
      exact ⟨(hΦmid _ h'.le).trans (hLax σ), (hLd σ (abs_lt.1 hσ')).2.congr_of_eventuallyEq
        (hM _ h')⟩
    obtain ⟨s, hs, hs'⟩ : ∃ s, 7 / 20 ≤ Skein.endSign s * σ ∧ Skein.endSign s * σ ≤ 12 / 5 := by
      rcases le_or_gt 0 σ with h0 | h0
      · exact ⟨true, by rw [abs_of_nonneg h0] at h hσ; simp [Skein.endSign]; exact ⟨h, hσ⟩⟩
      · exact ⟨false, by rw [abs_of_neg h0] at h hσ; simp [Skein.endSign]; constructor <;> linarith⟩
    have h4 : 1 / 4 < Skein.endSign s * σ := by linarith
    have h5 : Skein.endSign s * σ < 5 / 2 := by linarith
    obtain ⟨hmem, hfix, -, hΨd⟩ := hax s σ ⟨h4, h5⟩
    have hZs : axisPoint σ ∈ Z s := ⟨⟨by simp [axisPoint]; linarith, hmem⟩,
      by simp [P, axisPoint]; exact abs_lt.1 hσ'⟩
    refine ⟨?_, HasFDerivAt.congr_of_eventuallyEq ?_ (hZ s _ hZs)⟩
    · rw [hΦend s _ (by simp [axisPoint]; linarith)]
      simp [Φs, hfix, hLax]
    have hγeq : cols s σ = γ σ := by
      cases s
      · exact (hγl σ (by simp [Skein.endSign] at hs; linarith)).symm
      · exact (hγr σ (by simp [Skein.endSign] at hs; linarith)).symm
    have hsub := hΨd.sub (hLd σ (abs_lt.1 hσ')).2
    rw [hγeq, sub_self] at hsub
    refine ((hLd σ (abs_lt.1 hσ')).2.add
      ((((hχ s).differentiable (by simp)) (axisPoint σ)).hasFDerivAt.smul
      hsub)).congr_fderiv ?_
    ext v
    simp [hfix, (frameTube_props isOpen_Ioo hγ).2 σ (abs_lt.1 hσ')]
  have hT : ContMDiffOn (𝓡 3) I ∞ (G ∘ Φ) (WΦ ∩ Φ ⁻¹' W₀) :=
    hGW.comp ((contMDiffOn_iff_contDiffOn.2 hΦ).mono inter_subset_left) inter_subset_right
  have hT'o : IsOpen (WΦ ∩ Φ ⁻¹' W₀) := hΦ.continuousOn.isOpen_inter_preimage hWΦo hW₀o
  have hsegT : axisSegment (12 / 5) ⊆ WΦ ∩ Φ ⁻¹' W₀ := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨haxW σ (abs_le.2 hσ), ?_⟩
    rw [mem_preimage, (hΦd σ (abs_le.2 hσ)).1]
    exact hin σ ((abs_le.2 hσ).trans (by norm_num))
  have hTinj : InjOn (G ∘ Φ) (axisSegment (12 / 5)) := by
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩ he
    simp only [comp_apply, (hΦd σ (abs_le.2 hσ)).1, (hΦd τ (abs_le.2 hτ)).1] at he
    exact hW₀inj (hin σ ((abs_le.2 hσ).trans (by norm_num)))
      (hin τ ((abs_le.2 hτ).trans (by norm_num))) he
  have hTpos : ∀ y ∈ axisSegment (12 / 5),
      PreservesOrientationAt (standardOrientation 3) o (G ∘ Φ) y := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨hfix, hd⟩ := hΦd σ (abs_le.2 hσ)
    have hW := hin σ ((abs_le.2 hσ).trans (by norm_num))
    refine PreservesOrientationAt.comp (by rw [hfix]; exact hW₀pos _ hW) ?_
      (by rw [hfix]; exact (hGat _ hW).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt
    rw [preservesOrientationAt_iff_det_pos, hd.fderiv, det_frameMap₂]
    exact hγpos ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨W, hWo, hsegW, hWsub, hWinj, hWpos⟩ := exists_isOpen_injOn_preservesOrientationAt
    (isCompact_axisSegment _) hT'o hsegT (hT.of_le (by simp)) hTinj hTpos
  obtain ⟨η₁, hη₁, hη₁U⟩ := exists_cylinder_subset (J := Icc (1 / 2) 2) isCompact_Icc (hDo true)
    (by rintro _ ⟨σ, hσ, rfl⟩
        exact (hax true σ (by simp [J, Skein.endSign]; constructor <;> linarith [hσ.1, hσ.2])).1)
  obtain ⟨η₂, hη₂, hη₂U⟩ := exists_cylinder_subset (J := Icc (-2) (-(1 / 2))) isCompact_Icc
    (hDo false)
    (by rintro _ ⟨σ, hσ, rfl⟩
        exact (hax false σ (by simp [J, Skein.endSign]; constructor <;> linarith [hσ.1, hσ.2])).1)
  refine ⟨G ∘ Φ, W, hWo, hsegW, hT.mono hWsub, hWinj, hWpos, fun σ hσ => by
    rw [comp_apply, (hΦd σ hσ).1], min η₁ η₂, lt_min hη₁ hη₂, fun s y hs hs' h1 h2 => ?_⟩
  have hyD : y ∈ D s := by
    cases s
    · simp [Skein.endSign] at hs hs'
      exact hη₂U y ⟨by linarith, by linarith⟩ (h1.trans (min_le_right _ _))
        (h2.trans (min_le_right _ _))
    · simp [Skein.endSign] at hs hs'
      exact hη₁U y ⟨by linarith, by linarith⟩ (h1.trans (min_le_left _ _))
        (h2.trans (min_le_left _ _))
  have hone : χ s (y 0) = 1 := smoothTransition.one_of_one_le (by linarith)
  rw [comp_apply, hΦend s y (by linarith)]
  simp only [Φs, hone, one_smul, add_sub_cancel]
  exact hGΨ s y hyD

/-- A map acting on each coordinate by itself. -/
def coordMap (f : Fin 3 → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun l => f l (y l)

/-- A coordinate of `coordMap`. -/
@[simp]
theorem coordMap_apply (f : Fin 3 → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 3) :
    coordMap f y l = f l (y l) := rfl

/-- A coordinatewise map is smooth when its components are. -/
theorem contDiff_coordMap {f : Fin 3 → ℝ → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l)) :
    ContDiff ℝ ∞ (coordMap f) :=
  (contDiff_piLp 2).2 fun l => (hf l).comp (contDiff_piLp_apply (p := 2) (i := l))

/-- A coordinatewise map is injective when its components are. -/
theorem injective_coordMap {f : Fin 3 → ℝ → ℝ} (hf : ∀ l, Injective (f l)) :
    Injective (coordMap f) := fun y z h => by
  ext l
  exact hf l (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v l) h)

/-- A coordinatewise map with increasing components preserves the orientation. -/
theorem preservesOrientationAt_coordMap {f : Fin 3 → ℝ → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ∀ l, 0 < deriv (f l) (y l)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (coordMap f) y := by
  rw [preservesOrientationAt_iff_det_pos]
  have h : ∀ v l, fderiv ℝ (coordMap f) y v l = deriv (f l) (y l) * v l := fun v l => by
    have hd := ((contDiff_coordMap hf).differentiable (by simp) y).hasFDerivAt
    have h1 : HasFDerivAt (fun z => coordMap f z l)
        ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (fderiv ℝ (coordMap f) y)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp y hd
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => f l (z l))
        (deriv (f l) (y l) • EuclideanSpace.proj (𝕜 := ℝ) l) y :=
      (((hf l).differentiable (by simp)) (y l)).hasDerivAt.comp_hasFDerivAt
        (f := fun z : EuclideanSpace ℝ (Fin 3) => z l) y
        (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt
    simpa using DFunLike.congr_fun (h1.unique h2) v
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, h]
  exact mul_pos (mul_pos (hy 0) (hy 1)) (hy 2)

/-- Space squashed into a thin slab around the segment, affinely on the closed slab. -/
def slabBox (w : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  coordMap ![squashTo 2 (1 / 8), fun x => w * squashTo 1 1 x, fun x => w * squashTo 1 1 x]

/-- On the closed slab `slabBox` scales the transverse coordinates. -/
theorem slabBox_of_mem (w : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Skein.closedSlab) :
    slabBox w p = !₂[p 0, w * p 1, w * p 2] := by
  obtain ⟨h0, h1, h2⟩ := hp
  ext l
  fin_cases l <;> simp [slabBox, squashTo_eq_self, h0, h1, h2]

/-- The thin slab is short and thin. -/
theorem abs_slabBox_le {w : ℝ} (hw : 0 ≤ w) (p : EuclideanSpace ℝ (Fin 3)) :
    |slabBox w p 0| ≤ 12 / 5 ∧ |slabBox w p 1| ≤ 4 * w ∧ |slabBox w p 2| ≤ 4 * w := by
  have h : ∀ x, |w * squashTo 1 1 x| ≤ 4 * w := fun x => by
    rw [abs_mul, abs_of_nonneg hw]
    nlinarith [abs_squashTo_lt (a := 1) zero_le_one one_pos x]
  refine ⟨?_, by simpa [slabBox] using h _, by simpa [slabBox] using h _⟩
  have := abs_squashTo_lt (a := 2) (δ := 1 / 8) zero_le_two (by norm_num) (p 0)
  simp [slabBox]
  linarith

/-- An open set containing a compact part of the axis contains the corresponding part of every
thin enough slab. -/
theorem eventually_slabBox_mem {J : Set ℝ} (hJ : IsCompact J)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hJU : axisPoint '' J ⊆ U) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ p, slabBox w p 0 ∈ J → slabBox w p ∈ U := by
  obtain ⟨η, hη, h⟩ := exists_cylinder_subset hJ hU hJU
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η / 4 by linarith)] with w hw p hp
  obtain ⟨-, h1, h2⟩ := abs_slabBox_le hw.1.le p
  exact h _ hp (by linarith [hw.2]) (by linarith [hw.2])

omit [I.Boundaryless] [T2Space M] in
/-- A map that is injective with positive differential on a neighbourhood of the segment gives
positive embeddings of space by thin slabs. -/
theorem isPositiveEmbedding_comp_slabBox {o : ManifoldOrientation I M}
    {T : EuclideanSpace ℝ (Fin 3) → M} {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hseg : axisSegment (12 / 5) ⊆ W) (hT : ContMDiffOn (𝓡 3) I ∞ T W) (hinj : InjOn T W)
    (hpos : ∀ y ∈ W, PreservesOrientationAt (standardOrientation 3) o T y) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), Skein.IsPositiveEmbedding o (T ∘ slabBox w) := by
  filter_upwards [eventually_slabBox_mem isCompact_Icc hW hseg, self_mem_nhdsWithin] with w hw hw0
  have hmem : ∀ p, slabBox w p ∈ W := fun p =>
    hw p (abs_le.1 (abs_slabBox_le (le_of_lt hw0) p).1)
  have hs : ∀ l, ContDiff ℝ ∞
      (![squashTo 2 (1 / 8), fun x => w * squashTo 1 1 x, fun x => w * squashTo 1 1 x] l) := by
    intro l
    fin_cases l <;> simp <;> first | exact contDiff_squashTo | exact contDiff_const.mul contDiff_squashTo
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (hT.comp_contMDiff (contDiff_coordMap hs).contMDiff hmem)
    (fun p q h => injective_coordMap (fun l => ?_) (hinj (hmem p) (hmem q) h)) fun p => ?_
  · fin_cases l
    · exact squashTo_injective (by norm_num)
    all_goals exact fun x y e => squashTo_injective one_pos (mul_left_cancel₀ (ne_of_gt hw0) e)
  refine PreservesOrientationAt.comp (hpos _ (hmem p))
    (preservesOrientationAt_coordMap hs fun l => ?_)
    ((hT.contMDiffAt (hW.mem_nhds (hmem p))).mdifferentiableAt (by simp))
    ((contDiff_coordMap hs).contMDiff.mdifferentiable (by simp) p)
  fin_cases l
  · simpa using deriv_squashTo_pos (by norm_num) (p 0)
  all_goals
    simp only [Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [deriv_const_mul _ ((contDiff_squashTo (a := 1) (δ := 1)).differentiable (by simp) _)]
    exact mul_pos hw0 (deriv_squashTo_pos one_pos _)

end Canon.GraphSplitting

/-
The scale on the Coulomb slice and the smooth topology of configurations.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Convergence
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Smooth
import Canon.Lemmas.Manifold.SpincFour.Operator.FormReadings
import Canon.Lemmas.SeibergWitten.Four.Slice.Equation
import Canon.Lemmas.SeibergWitten.Four.SmoothFamily.Local

/-!
# Sections on the slice as configurations

A spinor `φ` and a one-form `a` are a section of the unknowns, and with a base connection `A`
the configuration `(A + a, φ)`.  Convergence in every order of the scale is convergence of the
configurations in the smooth topology, and families smooth into every order are the smooth
families.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.tendsto_embed_slicePoint_iff`: convergence.
* `Manifold.SpincStructureFour.DeterminantConnection.contDiffOn_embed_slicePoint_iff`: families.
-/

open Module Set Filter Matrix MeasureTheory Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix
open SmoothConvergence (TendstoNear tendstoNear_const)

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

private abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

/-- Convergence near a point passes through a smooth map of the point and the value. -/
theorem tendstoNear_of_change {α : Type*} {l : Filter α} {G H : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Set E4} (hD : IsOpen D) {x : E4} (hx : x ∈ D) {F : E4 × G → H}
    (hF : ContDiffOn ℝ ∞ F (D ×ˢ univ)) {f : α → E4 → G} {w : E4 → G}
    (h : TendstoNear l f w x) {f' : α → E4 → H} {w' : E4 → H}
    (hf : ∀ n, ∀ y ∈ D, F (y, f n y) = f' n y) (hw : ∀ y ∈ D, F (y, w y) = w' y) :
    TendstoNear l f' w' x := by
  have h1 := ((tendstoNear_const (l := l) hD hx contDiffOn_id).prodMk h).comp
    (hD.prod isOpen_univ) hF ⟨hx, mem_univ _⟩
  exact h1.congr (hD.mem_nhds hx) (Eventually.of_forall fun n y hy => (hf n y hy).symm)
    fun y hy => (hw y hy).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The values of the readings of sections of the unknowns and the equations. -/
private abbrev ReadingValue : Type :=
  WithLp 2 (WithLp 2 (C2 × E4) × WithLp 2 (C2 × E4))

/-- The reading of a spinor and a one-form on the slice. -/
theorem reading_slicePoint (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    (c : S.Cover) (y : E4) :
    (S.sliceCharts.reading c (S.slicePoint φ ha).1 y : ReadingValue) =
      WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2
        (S.plusCoord (S.indexAt c.base) φ.1 ((extChartAt (𝓡 4) c.base).symm y)),
          S.oneFormCharts.reading c (fun x => a x.base) y), 0) := by
  have h2 : S.codomainCharts.reading c
      (fun x => ((S.slicePoint φ ha).1 x).2) y = 0 := map_zero _
  show WithLp.toLp 2 (S.domainCharts.reading c (fun x => ((S.slicePoint φ ha).1 x).1) y,
    S.codomainCharts.reading c (fun x => ((S.slicePoint φ ha).1 x).2) y) = _
  rw [h2]
  rfl

variable {S} in
/-- The readings of converging configurations converge with all derivatives near every point. -/
theorem Configuration.tendstoNear_readings {α : Type*} {l : Filter α}
    {F : α → Configuration S} {c : Configuration S} (h : Tendsto F l (𝓝 c)) (i : S.Index)
    {x₀ : M} {y : E4} (hy : y ∈ S.chartDomain i x₀) :
    TendstoNear l (fun n => (F n).formRead i x₀) (c.formRead i x₀) y ∧
      TendstoNear l (fun n => (F n).spinorRead i x₀) (c.spinorRead i x₀) y := by
  have hDo := S.isOpen_chartDomain i x₀
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hy)
  have hsub : Metric.ball y r ⊆ S.chartDomain i x₀ := Metric.ball_subset_closedBall.trans hrD
  have hj := fun j => Configuration.tendsto_nhds_iff_readings.1 h i x₀ j _
    (isCompact_closedBall y r) hrD
  exact ⟨Configuration.tendstoNear_of_tendstoUniformlyOn hDo Metric.isOpen_ball hsub
      (fun n => (F n).contDiffOn_formRead i x₀) (c.contDiffOn_formRead i x₀)
      (fun j => (hj j).1.mono Metric.ball_subset_closedBall) (Metric.mem_ball_self hr),
    Configuration.tendstoNear_of_tendstoUniformlyOn hDo Metric.isOpen_ball hsub
      (fun n => (F n).contDiffOn_spinorRead i x₀) (c.contDiffOn_spinorRead i x₀)
      (fun j => (hj j).2.mono Metric.ball_subset_closedBall) (Metric.mem_ball_self hr)⟩

variable [T2Space M] [CompactSpace M]

/-- Every point lies in one of the finitely many charts of the readings. -/
theorem exists_mem_chartIndex (x : M) :
    ∃ c : DiracSystem.SectionCharts.chartIndex (𝓡 4) S.Cover,
      x ∈ (extChartAt (𝓡 4) (c : S.Cover).base).source ∧
        x ∈ S.baseSet (S.indexAt (c : S.Cover).base) := by
  set x' : S.Cover := Refined.toBase.symm x
  obtain ⟨c, hc⟩ : ∃ c, (Manifold.chartPartition (𝓡 4) S.Cover).1 c x' ≠ 0 := by
    by_contra! h
    have h1 := (Manifold.chartPartition (𝓡 4) S.Cover).1.sum_eq_one (mem_univ x')
    simp [finsum_eq_zero_of_forall_eq_zero h] at h1
  have hc' : c ∈ DiracSystem.SectionCharts.chartIndex (𝓡 4) S.Cover := by
    by_contra h
    exact hc (DiracSystem.SectionCharts.chartPartition_eq_zero h x')
  have hs : x' ∈ (extChartAt (𝓡 4) c).source :=
    DiracSystem.SectionCharts.tsupport_chartPartition c (subset_tsupport _ hc)
  exact ⟨⟨c, hc'⟩, ((Refined.extChartAt_source c).subset hs).1, Cover.mem_baseSet hs⟩

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

omit [T2Space M] [CompactSpace M] in
/-- The connection forms of `A + a` read in a chart. -/
theorem formRead_addForm (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    (i : S.Index) (x₀ : M) :
    (⟨A.addForm a ha, φ⟩ : Configuration S).formRead i x₀ =
      formInChartB (𝓡 4) x₀ (A.form i) + formInChartB (𝓡 4) x₀ a :=
  formInChart_add x₀ (A.form i) a

omit [T2Space M] [CompactSpace M] in
/-- From the readings on the slice to those of configurations and back, over each chart by
smooth maps of the point and the values. -/
theorem exists_ofReading_change (c : S.Cover) :
    ∃ (F : E4 × ReadingValue → (E4 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 2 → ℂ))
      (G : E4 × ((E4 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 2 → ℂ)) → ReadingValue),
      ContDiffOn ℝ ∞ F (S.chartDomain (S.indexAt c.base) c.base ×ˢ univ) ∧
      ContDiffOn ℝ ∞ G (S.chartDomain (S.indexAt c.base) c.base ×ˢ univ) ∧
      ∀ (φ : S.plusSections) {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
        (ha : IsSmoothForm (𝓡 4) a), ∀ y ∈ S.chartDomain (S.indexAt c.base) c.base,
        (F (y, S.sliceCharts.reading c (S.slicePoint φ ha).1 y)).1 =
            (⟨A.addForm a ha, φ⟩ : Configuration S).formRead (S.indexAt c.base) c.base y ∧
          (F (y, S.sliceCharts.reading c (S.slicePoint φ ha).1 y)).2 =
            (⟨A.addForm a ha, φ⟩ : Configuration S).spinorRead (S.indexAt c.base) c.base y ∧
          G (y, (⟨A.addForm a ha, φ⟩ : Configuration S).formRead (S.indexAt c.base) c.base y,
              (⟨A.addForm a ha, φ⟩ : Configuration S).spinorRead (S.indexAt c.base) c.base y) =
            S.sliceCharts.reading c (S.slicePoint φ ha).1 y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := exists_oneFormReading_change c
  rw [Cover.extChartAt_target_eq] at hΦ hΨ h
  set D := S.chartDomain (S.indexAt c.base) c.base
  set θ : E4 → E4 [⋀^Fin 1]→L[ℝ] ℝ := formInChartB (𝓡 4) c.base (A.form (S.indexAt c.base))
  have hθ : ContDiffOn ℝ ∞ (fun q : E4 × ((E4 [⋀^Fin 1]→L[ℝ] ℝ) × (Fin 2 → ℂ)) => θ q.1)
      (D ×ˢ univ) := ContDiffOn.comp (A.contDiffOn_form _ _) contDiffOn_fst fun q hq => hq.1
  have hθ' : ContDiffOn ℝ ∞ (fun q : E4 × ReadingValue => θ q.1) (D ×ˢ univ) :=
    ContDiffOn.comp (A.contDiffOn_form _ _) contDiffOn_fst fun q hq => hq.1
  let e : C2 ≃L[ℝ] (Fin 2 → ℂ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)
  let f : ReadingValue →L[ℝ] WithLp 2 (C2 × E4) := WithLp.fstL 2 ℝ _ _
  let k : ((Fin 2 → ℂ) × E4) →L[ℝ] ReadingValue :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (C2 × E4))
        (WithLp 2 (C2 × E4))).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.inl ℝ (WithLp 2 (C2 × E4)) (WithLp 2 (C2 × E4))) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ C2 E4).symm.toContinuousLinearMap ∘L
          e.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ E4)
  refine ⟨fun q => (θ q.1 + Ψ q.1 (((WithLp.sndL 2 ℝ C2 E4).comp f) q.2),
      (e.toContinuousLinearMap.comp ((WithLp.fstL 2 ℝ C2 E4).comp f)) q.2),
    fun q => k (q.2.2, Φ q.1 (q.2.1 - θ q.1)), ?_, ?_, fun φ a ha y hy => ?_⟩
  · exact (hθ'.add ((hΨ.comp contDiffOn_fst fun q hq => hq.1).clm_apply
      (((WithLp.sndL 2 ℝ C2 E4).comp f).contDiff.comp contDiff_snd).contDiffOn)).prodMk
      ((e.toContinuousLinearMap.comp ((WithLp.fstL 2 ℝ C2 E4).comp f)).contDiff.comp
        contDiff_snd).contDiffOn
  · exact k.contDiff.comp_contDiffOn ((contDiff_snd.comp contDiff_snd).contDiffOn.prodMk
      ((hΦ.comp contDiffOn_fst fun q hq => hq.1).clm_apply
        ((contDiff_fst.comp contDiff_snd).contDiffOn.sub hθ)))
  have h1 := h a y hy
  rw [S.reading_slicePoint φ ha c y, A.formRead_addForm φ ha]
  refine ⟨?_, rfl, ?_⟩
  · exact congrArg (θ y + ·) h1.2
  · simp only [Pi.add_apply, θ, add_sub_cancel_left, h1.1]
    rfl

/-- Configurations converge when their sections on the slice converge in every order. -/
theorem tendsto_addForm_of_embed {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → S.plusSections} {a : α → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ∀ n, IsSmoothForm (𝓡 4) (a n)) {φ₀ : S.plusSections}
    {a₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha₀ : IsSmoothForm (𝓡 4) a₀)
    (h : ∀ m, Tendsto (fun n => A.solvable_sliceOperator.embed m (S.slicePoint (φ n) (ha n))) l
      (𝓝 (A.solvable_sliceOperator.embed m (S.slicePoint φ₀ ha₀)))) :
    Tendsto (fun n => (⟨A.addForm (a n) (ha n), φ n⟩ : Configuration S)) l
        (𝓝 ⟨A.addForm a₀ ha₀, φ₀⟩) := by
  refine Configuration.tendsto_nhds_of_local fun x => ?_
  obtain ⟨c, hx, hi⟩ := S.exists_mem_chartIndex x
  obtain ⟨F, G, hF, -, hFG⟩ := A.exists_ofReading_change (c : S.Cover)
  have hyD : extChartAt (𝓡 4) (c : S.Cover).base x ∈
      S.chartDomain (S.indexAt (c : S.Cover).base) (c : S.Cover).base :=
    extChartAt_mem_chartDomain hx hi
  have hDo := S.isOpen_chartDomain (S.indexAt (c : S.Cover).base) (c : S.Cover).base
  have h0 := A.isDirac_sliceOperator.tendstoNear_read h c (x := extChartAt (𝓡 4) (c : S.Cover).base x)
    (show _ ∈ (extChartAt (𝓡 4) (c : S.Cover)).target by rwa [Cover.extChartAt_target_eq])
  refine ⟨_, _, hi, hx, ?_, ?_⟩
  · exact tendstoNear_of_change hDo hyD hF.fst h0
      (fun n y hy => (hFG (φ n) (ha n) y hy).1)
      fun y hy => (hFG φ₀ ha₀ y hy).1
  · exact tendstoNear_of_change hDo hyD hF.snd h0
      (fun n y hy => (hFG (φ n) (ha n) y hy).2.1)
      fun y hy => (hFG φ₀ ha₀ y hy).2.1

/-- The sections on the slice of converging configurations converge in every order. -/
theorem tendsto_embed_of_addForm {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → S.plusSections} {a : α → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ∀ n, IsSmoothForm (𝓡 4) (a n)) {φ₀ : S.plusSections}
    {a₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha₀ : IsSmoothForm (𝓡 4) a₀)
    (h : Tendsto (fun n => (⟨A.addForm (a n) (ha n), φ n⟩ : Configuration S)) l
        (𝓝 ⟨A.addForm a₀ ha₀, φ₀⟩)) (m : ℕ) :
    Tendsto (fun n => A.solvable_sliceOperator.embed m (S.slicePoint (φ n) (ha n))) l
      (𝓝 (A.solvable_sliceOperator.embed m (S.slicePoint φ₀ ha₀))) := by
  choose F G hF hG hFG using fun c : S.Cover => A.exists_ofReading_change c
  refine A.isDirac_sliceOperator.tendsto_embed_of_read (fun c y hy => ?_) m
  replace hy : y ∈ (extChartAt (𝓡 4) (c : S.Cover)).target := hy
  rw [Cover.extChartAt_target_eq] at hy
  have hDo := S.isOpen_chartDomain (S.indexAt (c : S.Cover).base) (c : S.Cover).base
  have h12 := Configuration.tendstoNear_readings h (S.indexAt (c : S.Cover).base) hy
  have : FiniteDimensional ℝ (E4 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
      (0 : Fin 1)).toLinearEquiv.finiteDimensional
  exact tendstoNear_of_change hDo hy (hG c.1) (h12.1.prodMk h12.2)
    (fun n z hz => (hFG c.1 (φ n) (ha n) z hz).2.2) fun z hz => (hFG c.1 φ₀ ha₀ z hz).2.2

/-- **Convergence in every order on the slice is convergence of configurations.** -/
theorem tendsto_embed_slicePoint_iff {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → S.plusSections} {a : α → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ∀ n, IsSmoothForm (𝓡 4) (a n)) {φ₀ : S.plusSections}
    {a₀ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha₀ : IsSmoothForm (𝓡 4) a₀) :
    (∀ m, Tendsto (fun n => A.solvable_sliceOperator.embed m (S.slicePoint (φ n) (ha n))) l
        (𝓝 (A.solvable_sliceOperator.embed m (S.slicePoint φ₀ ha₀)))) ↔
      Tendsto (fun n => (⟨A.addForm (a n) (ha n), φ n⟩ : Configuration S)) l
        (𝓝 ⟨A.addForm a₀ ha₀, φ₀⟩) :=
  ⟨A.tendsto_addForm_of_embed ha ha₀, A.tendsto_embed_of_addForm ha ha₀⟩

/-- **Families smooth into every order on the slice are smooth families of configurations.** -/
theorem contDiffOn_embed_slicePoint_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {V : Set P} (hV : IsOpen V) {φ : P → S.plusSections}
    {a : P → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ∀ p, IsSmoothForm (𝓡 4) (a p)) :
    (∀ m, ContDiffOn ℝ ∞
        (fun p => A.solvable_sliceOperator.embed m (S.slicePoint (φ p) (ha p))) V) ↔
      IsSmoothFamily 𝓘(ℝ, P) (fun p => (⟨A.addForm (a p) (ha p), φ p⟩ : Configuration S)) V := by
  refine (A.isDirac_sliceOperator.contDiffOn_embed_iff_read hV).trans ⟨fun h => ?_, fun h c => ?_⟩
  · refine isSmoothFamily_of_local fun p hp x => ?_
    obtain ⟨c, hx, hi⟩ := S.exists_mem_chartIndex x
    obtain ⟨F, G, hF, -, hFG⟩ := A.exists_ofReading_change (c : S.Cover)
    have hc := h c
    change ContDiffOn ℝ ∞ _ (V ×ˢ (extChartAt (𝓡 4) (c : S.Cover)).target) at hc
    rw [Cover.extChartAt_target_eq] at hc
    have h1 := hF.comp (contDiffOn_snd.prodMk hc) fun q hq => ⟨hq.2, mem_univ _⟩
    refine ⟨_, _, hi, hx, ?_, ?_⟩
    · exact (contMDiffOn_prod_self_iff.2 (h1.fst.congr fun q hq =>
        (hFG (φ q.1) (ha q.1) q.2 hq.2).1.symm))
        (p, _) ⟨hp, extChartAt_mem_chartDomain hx hi⟩
    · exact (contMDiffOn_prod_self_iff.2 (h1.snd.congr fun q hq =>
        (hFG (φ q.1) (ha q.1) q.2 hq.2).2.1.symm))
        (p, _) ⟨hp, extChartAt_mem_chartDomain hx hi⟩
  · obtain ⟨F, G, -, hG, hFG⟩ := A.exists_ofReading_change (c : S.Cover)
    change ContDiffOn ℝ ∞ _ (V ×ˢ (extChartAt (𝓡 4) (c : S.Cover)).target)
    rw [Cover.extChartAt_target_eq]
    have h1 := contMDiffOn_prod_self_iff.1
      (h.1 (S.indexAt (c : S.Cover).base) (c : S.Cover).base)
    have h2 := contMDiffOn_prod_self_iff.1 ((h.2 (S.indexAt (c : S.Cover).base)).comp
      (contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm (c : S.Cover).base).comp
        contMDiffOn_snd fun (q : P × E4)
          (hq : q ∈ V ×ˢ S.chartDomain (S.indexAt (c : S.Cover).base) (c : S.Cover).base) =>
            hq.2.1)) fun q hq => ⟨hq.1, hq.2.2⟩)
    exact (hG.comp (contDiffOn_snd.prodMk (h1.prodMk h2)) fun q hq => ⟨hq.2, mem_univ _⟩).congr
      fun q hq => (hFG (φ q.1) (ha q.1) q.2 hq.2).2.2.symm

end DeterminantConnection

end Manifold.SpincStructureFour

/-
The Dirac operator of a bundle over the cover of a spin-c structure, read in the charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Canon.Lemmas.Analysis.DiracSystem.SubCharts
import Canon.Lemmas.Manifold.HodgeDecomposition.Symmetry
import Canon.Lemmas.Manifold.SpincFour.DiracBundleChart
import Canon.Lemmas.Manifold.SpincFour.Operator.Cover
import Canon.Lemmas.Riemannian.Weitzenbock.FormalSymmetry

/-!
# The Dirac operator of a bundle as an operator of Dirac type

A Dirac bundle over the cover of a spin-c structure is read over the charts cut down to the
frames, in the chosen frame of each centre, with the Riemannian volume as density.  There its
Dirac operator is the system of an orthonormal chart, which is formally symmetric; on a closed
manifold it is an operator of Dirac type and hence regular.

## Main definitions

* `Manifold.SpincStructureFour.coverChart S c`: the orthonormal chart at `c`.
* `Manifold.SpincStructureFour.bundleCharts B`, `diracEnd B`: the readings, the operator.

## Main results

* `mem_bundleCharts_sections_iff`: the sections are those of the bundle.
* `isDirac_diracEnd`, `regularOperator_diracEnd`.
-/

open Bundle Matrix Module Set Filter MeasureTheory
open scoped Manifold ContDiff Matrix Topology RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The chart at a point of the cover with the frame of its centre and its positive orthonormal
frame of tangent vectors. -/
def coverChart (c : S.Cover) : OrthonormalChart S where
  index := S.indexAt c.base
  center := c.base
  domain := (extChartAt (𝓡 4) c).target
  isOpen := isOpen_extChartAt_target c
  subset z hz := ⟨by simpa using Refined.extChartAt_target_subset c hz,
    Refined.toBase_symm_mem c hz⟩
  frame a z := positiveFrameInChart g o c.base z (FormCoeff.stdBasis 4 a)
  contDiffOn_frame a := (((contDiffOn_positiveFrameInChart c.base).mono
    (Refined.extChartAt_target_subset c)).clm_apply contDiffOn_const)
  orthonormal z hz a b := by
    have hz' := Refined.extChartAt_target_subset c hz
    have hx := (extChartAt (𝓡 4) c.base).map_target hz'
    obtain ⟨B, hLB, hon, -⟩ := isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx
    rw [← hon a b, ← hLB a, ← hLB b, positiveFrameMap_eq hx,
      (extChartAt (𝓡 4) c.base).right_inv hz']
    rfl

variable {S} {κ : Type} [Fintype κ] [DecidableEq κ] (B : DiracBundle g S.frameCover κ)

/-- A unitary matrix keeps the inner product of the coordinates. -/
theorem inner_toLp_mulVec {P : Matrix κ κ ℂ} (hP : Pᴴ * P = 1) (v w : κ → ℂ) :
    ⟪(WithLp.toLp 2 (P *ᵥ v) : EuclideanSpace ℂ κ), WithLp.toLp 2 (P *ᵥ w)⟫ =
      ⟪(WithLp.toLp 2 v : EuclideanSpace ℂ κ), WithLp.toLp 2 w⟫ := by
  have h : inner ℂ (WithLp.toLp 2 (P *ᵥ v) : EuclideanSpace ℂ κ) (WithLp.toLp 2 (P *ᵥ w)) =
      inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ κ) (WithLp.toLp 2 w) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_mulVec]
    rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, hP, one_mulVec, dotProduct_comm]
  exact congrArg Complex.re h |> fun h' => by
    simpa [PiLp.inner_apply, RCLike.inner_apply, Complex.inner, Complex.re_sum] using h'

/-- The coordinates in the frame of `c` of a vector given in the chosen frame. -/
def bundleCoord (c x : S.Cover) : (κ → ℂ) →ₗ[ℝ] EuclideanSpace ℂ κ :=
  (WithLp.linearEquiv 2 ℝ (κ → ℂ)).symm.toLinearMap ∘ₗ
    (B.coord (S.indexAt c.base) (S.indexAt x.base) x.base).mulVecLin.restrictScalars ℝ

/-- The value of the coordinates. -/
theorem bundleCoord_apply (c x : S.Cover) (w : κ → ℂ) :
    bundleCoord B c x w =
      WithLp.toLp 2 (B.coord (S.indexAt c.base) (S.indexAt x.base) x.base *ᵥ w) :=
  rfl

/-- **The readings of a Dirac bundle over the cover.** -/
def bundleCharts : DiracSystem.SectionCharts (𝓡 4) S.Cover (fun _ => κ → ℂ)
    (EuclideanSpace ℂ κ) where
  fibre _ := ⊤
  coord := bundleCoord B
  vector c x := (B.coord (S.indexAt x.base) (S.indexAt c.base) x.base).mulVecLin.restrictScalars ℝ
    ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → ℂ)).toLinearMap
  vector_mem _ _ _ _ := Submodule.mem_top
  coord_vector c x hx p := by
    have hc := Cover.mem_baseSet hx
    show WithLp.toLp 2 (B.coord _ _ x.base *ᵥ (B.coord _ _ x.base *ᵥ WithLp.ofLp p)) = p
    rw [mulVec_mulVec, B.coord_mul _ _ _ x.base ⟨⟨hc, S.mem_baseSet_at _⟩, hc⟩, B.coord_self hc,
      one_mulVec]
  vector_coord c x hx w _ := by
    have hc := Cover.mem_baseSet hx
    show B.coord _ _ x.base *ᵥ (B.coord _ _ x.base *ᵥ w) = w
    rw [mulVec_mulVec, B.coord_mul _ _ _ x.base ⟨⟨S.mem_baseSet_at _, hc⟩, S.mem_baseSet_at _⟩,
      B.coord_self (S.mem_baseSet_at _), one_mulVec]
  inner_coord c d x hc hd w _ w' _ := by
    rw [bundleCoord_apply, bundleCoord_apply, bundleCoord_apply, bundleCoord_apply,
      inner_toLp_mulVec (Unitary.star_mul_self_of_mem (B.coord_mem_unitaryGroup _ _ x.base
        ⟨Cover.mem_baseSet hc, S.mem_baseSet_at _⟩)),
      inner_toLp_mulVec (Unitary.star_mul_self_of_mem (B.coord_mem_unitaryGroup _ _ x.base
        ⟨Cover.mem_baseSet hd, S.mem_baseSet_at _⟩))]
  contDiffOn_transition c d f O hO hOd hf := by
    have hP : ∀ r s, ContDiffOn ℝ ∞ (fun y => B.coord (S.indexAt c.base) (S.indexAt d.base)
        ((extChartAt (𝓡 4) c.base).symm y) r s) O := fun r s =>
      ((B.contMDiffOn_coord _ _ r s).comp
        ((contMDiffOn_extChartAt_symm c.base).mono (hO.trans (Refined.extChartAt_target_subset c)))
        fun y hy => ⟨Refined.toBase_symm_mem c (hO hy),
          ((Refined.extChartAt_source d).subset (hOd y hy)).2⟩).contDiffOn
    have hg : ContDiffOn ℝ ∞ (fun y => WithLp.toLp 2 (B.coord (S.indexAt c.base)
        (S.indexAt d.base) ((extChartAt (𝓡 4) c.base).symm y) *ᵥ WithLp.ofLp (f y)) :
          _ → EuclideanSpace ℂ κ) O := by
      refine ((((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => ℂ)).symm :
        (κ → ℂ) →L[ℂ] EuclideanSpace ℂ κ).restrictScalars ℝ).contDiff).comp_contDiffOn
          (contDiffOn_pi.2 fun r => ?_)
      simp only [mulVec, dotProduct]
      exact ContDiffOn.sum fun s _ => (hP r s).mul (contDiffOn_pi.1
        ((((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => ℂ)) :
          EuclideanSpace ℂ κ →L[ℂ] (κ → ℂ)).restrictScalars ℝ).contDiff.comp_contDiffOn hf) s)
    refine hg.congr fun y hy => ?_
    show WithLp.toLp 2 (B.coord _ _ _ *ᵥ (B.coord _ _ _ *ᵥ WithLp.ofLp (f y))) = _
    rw [mulVec_mulVec]
    exact congrArg (fun P : Matrix κ κ ℂ => WithLp.toLp 2 (P *ᵥ WithLp.ofLp (f y)))
      (B.coord_mul _ _ _ _ ⟨⟨Refined.toBase_symm_mem c (hO hy), S.mem_baseSet_at _⟩,
        ((Refined.extChartAt_source d).subset (hOd y hy)).2⟩)
  density := ((formCharts g o).refine S.frameNhds).density
  contDiffOn_density := ((formCharts g o).refine S.frameNhds).contDiffOn_density
  density_pos := ((formCharts g o).refine S.frameNhds).density_pos

/-- The reading of a family of vectors is its coordinates in the frame of the centre. -/
theorem reading_bundleCharts (c : S.Cover) (ψ : M → κ → ℂ) :
    (bundleCharts B).reading c (fun x => ψ x.base) =
      fun y => WithLp.toLp 2 (B.coordIn (S.indexAt c.base) ψ ((S.coverChart c).point y)) :=
  rfl

/-- **The sections of the readings are those of the bundle.** -/
theorem mem_bundleCharts_sections_iff (ψ : M → κ → ℂ) :
    (fun x : S.Cover => ψ x.base) ∈ (bundleCharts B).sections ↔ ψ ∈ B.sections := by
  let L : (κ → ℂ) →L[ℝ] EuclideanSpace ℂ κ :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => ℂ)).symm :
      (κ → ℂ) →L[ℂ] EuclideanSpace ℂ κ).restrictScalars ℝ
  let L' : EuclideanSpace ℂ κ →L[ℝ] (κ → ℂ) :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => ℂ)) :
      EuclideanSpace ℂ κ →L[ℂ] (κ → ℂ)).restrictScalars ℝ
  constructor
  · intro h i x hx
    set j := S.indexAt x
    have hj := S.mem_baseSet_at x
    set c : S.Cover := Refined.toBase.symm x
    have hxs : c ∈ (extChartAt (𝓡 4) c).source := mem_extChartAt_source c
    have hread : ContMDiffAt (𝓡 4) 𝓘(ℝ, κ → ℂ) ∞
        (fun y => L' ((bundleCharts B).reading c (fun z => ψ z.base) (extChartAt (𝓡 4) x y))) x :=
      L'.contMDiff.contMDiffAt.comp x (((h.2 c).contDiffAt
        ((isOpen_extChartAt_target c).mem_nhds ((extChartAt (𝓡 4) c).map_source hxs))).contMDiffAt.comp
          x contMDiffAt_extChartAt)
    have hj' : ContMDiffAt (𝓡 4) 𝓘(ℝ, κ → ℂ) ∞ (B.coordIn j ψ) x := by
      refine hread.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) x).mem_nhds (mem_extChartAt_source x)]
        with y hy
      rw [reading_bundleCharts]
      show B.coordIn j ψ y = B.coordIn j ψ ((extChartAt (𝓡 4) x).symm (extChartAt (𝓡 4) x y))
      rw [(extChartAt (𝓡 4) x).left_inv hy]
    refine (ContMDiffAt.congr_of_eventuallyEq (f := fun y => B.coord i j y *ᵥ B.coordIn j ψ y)
      ?_ ?_).contMDiffWithinAt
    · refine contMDiffAt_pi_space.2 fun r => ?_
      simp only [mulVec, dotProduct]
      exact ContMDiffAt.sum fun s _ => ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp x
        (((B.contMDiffOn_coord i j r s).contMDiffAt (((S.isOpen_baseSet i).inter
          (S.isOpen_baseSet j)).mem_nhds ⟨hx, hj⟩)).prodMk_space (contMDiffAt_pi_space.1 hj' s))
    · filter_upwards [((S.isOpen_baseSet i).inter (S.isOpen_baseSet j)).mem_nhds ⟨hx, hj⟩]
        with y hy using B.coordIn_eq_mulVec hy.1 hy.2 ψ
  · intro h
    refine ⟨fun _ => Submodule.mem_top, fun c => ?_⟩
    rw [reading_bundleCharts]
    exact L.contDiff.comp_contDiffOn (((h (S.indexAt c.base)).comp
      ((contMDiffOn_extChartAt_symm c.base).mono (Refined.extChartAt_target_subset c))
      fun y hy => Refined.toBase_symm_mem c hy).contDiffOn)

/-- The sections of the bundle as sections of the readings. -/
def sectionsEquiv : B.sections ≃ₗ[ℝ] (bundleCharts B).sections where
  toFun ψ := ⟨fun x => ψ.1 x.base, (mem_bundleCharts_sections_iff B ψ.1).2 ψ.2⟩
  invFun p := ⟨fun x => p.1 (Refined.toBase.symm x),
    (mem_bundleCharts_sections_iff B _).1 p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Dirac operator of the bundle on the sections of the readings. -/
def diracEnd : End ℝ (bundleCharts B).sections :=
  (sectionsEquiv B).toLinearMap ∘ₗ B.diracOperator.restrictScalars ℝ ∘ₗ
    (sectionsEquiv B).symm.toLinearMap

/-- The symbol of the operator in the chart at a point of the cover. -/
def diracSymbol (c : S.Cover) : Fin 4 → E4 → EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ κ :=
  ((S.coverChart c).bundleFrame B).symbol (FormCoeff.stdBasis 4)

/-- The term of order zero of the operator in the chart at a point of the cover. -/
def diracZero (c : S.Cover) : E4 → EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ κ :=
  ((S.coverChart c).bundleFrame B).zeroOrder

/-- The operator in a chart is the system of the chart. -/
theorem reading_diracEnd (c : S.Cover) (p : (bundleCharts B).sections) {y : E4}
    (hy : y ∈ (extChartAt (𝓡 4) c).target) :
    (bundleCharts B).reading c (diracEnd B p).1 y =
      (∑ i, diracSymbol B c i y (fderiv ℝ ((bundleCharts B).reading c p.1) y
        (FormCoeff.stdBasis 4 i))) + diracZero B c y ((bundleCharts B).reading c p.1 y) := by
  obtain ⟨ψ, rfl⟩ := (sectionsEquiv B).surjective p
  rw [diracSymbol, diracZero, ← Riemannian.Weitzenbock.DiracFrame.dirac_eq_system]
  have h := OrthonormalChart.diracAt_point (C := S.coverChart c) B ψ.2 (z := y) hy
  refine Eq.trans ?_ h
  show WithLp.toLp 2 (B.coordIn _ (B.dirac ψ.1) _) = _
  exact congrArg (WithLp.toLp 2) (B.coordIn_dirac (Refined.toBase_symm_mem c hy) ψ.2)

/-- The coefficients of the operator in a chart are smooth. -/
theorem contDiffOn_diracSymbol (c : S.Cover) :
    (∀ i, ContDiffOn ℝ ∞ (diracSymbol B c i) (extChartAt (𝓡 4) c).target) ∧
      ContDiffOn ℝ ∞ (diracZero B c) (extChartAt (𝓡 4) c).target := by
  have hc : ∀ a, ContDiffOn ℝ ∞ (((S.coverChart c).bundleFrame B).cliff a)
      (extChartAt (𝓡 4) c).target := fun a =>
    OrthonormalChart.contDiffOn_matrixOp_field a B.contMDiffAt_clifford
  have hn : ∀ a, ContDiffOn ℝ ∞ (((S.coverChart c).bundleFrame B).conn a)
      (extChartAt (𝓡 4) c).target := fun a =>
    OrthonormalChart.contDiffOn_matrixOp_field a B.contMDiffAt_form
  refine ⟨fun i => ((ContDiffOn.sum fun k _ => ?_) : ContDiffOn ℝ ∞
      (fun y => ∑ k, (FormCoeff.stdBasis 4).coord i (((S.coverChart c).bundleFrame B).vec k y) •
        ((S.coverChart c).bundleFrame B).cliff k y) (extChartAt (𝓡 4) c).target),
    (ContDiffOn.sum fun k _ => (hc k).clm_comp (hn k) : ContDiffOn ℝ ∞
      (fun y => ∑ k, ((S.coverChart c).bundleFrame B).cliff k y ∘L
        ((S.coverChart c).bundleFrame B).conn k y) (extChartAt (𝓡 4) c).target)⟩
  exact ((((FormCoeff.stdBasis 4).coord i).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((S.coverChart c).contDiffOn_frame k))).smul (hc k)

/-- The density in a chart is that of the frame. -/
theorem chartDensity_bundleCharts [T2Space M] (c : S.Cover) {y : E4}
    (hy : y ∈ ((S.coverChart c).bundleFrame B).domain) :
    (bundleCharts B).chartDensity c y = |(FormCoeff.stdBasis 4).det
      fun k => ((S.coverChart c).bundleFrame B).vec k y|⁻¹ := by
  refine (chartDensity_formCharts (g := g) (o := o) c.base
    (Refined.extChartAt_target_subset c hy)).trans ?_
  refine congrArg (fun r : ℝ => |r|⁻¹) ?_
  show _ = (FormCoeff.stdBasis 4).det
    ((positiveFrameInChart g o c.base y).toLinearMap ∘ FormCoeff.stdBasis 4)
  rw [Basis.det_comp, Basis.det_self, mul_one]

variable [T2Space M] [CompactSpace M] [MeasurableSpace E4] [BorelSpace E4]
  (μ : Measure E4) [μ.IsAddHaarMeasure]

/-- **The Dirac operator of the bundle is of Dirac type.** -/
theorem isDirac_diracEnd :
    letI := (bundleCharts B).normedAddCommGroup μ
    letI := (bundleCharts B).innerProductSpace μ
    ((bundleCharts B).readings μ).IsDirac (FormCoeff.stdBasis 4)
      (diracEnd B : End ℝ (bundleCharts B).SmoothSection)
      (fun c => diracSymbol B (c : S.Cover)) (fun c => diracZero B (c : S.Cover)) := by
  let _ := (bundleCharts B).normedAddCommGroup μ
  let _ := (bundleCharts B).innerProductSpace μ
  have hF := fun c : S.Cover => OrthonormalChart.isDiracFrame_bundleFrame (C := S.coverChart c) B
  have hskew : ∀ (c : S.Cover) a, ∀ z ∈ ((S.coverChart c).bundleFrame B).domain, ∀ p q,
      ⟪((S.coverChart c).bundleFrame B).cliff a z p, q⟫ =
        -⟪p, ((S.coverChart c).bundleFrame B).cliff a z q⟫ := fun c a z hz p q =>
    OrthonormalChart.inner_cliff_bundleFrame B hz a p q
  refine
    { isSymmetric := fun p q => DiracSystem.SectionCharts.sectionInner_apply_eq (bundleCharts B) μ
        (fun i => FormCoeff.stdBasis 4 i) (diracEnd B) (a := diracSymbol B) (b := diracZero B)
        (fun c p y hy => reading_diracEnd B c p hy) ?_ p q
      contDiffOn_symbol := fun c => (contDiffOn_diracSymbol B (c : S.Cover)).1
      contDiffOn_zeroOrder := fun c => (contDiffOn_diracSymbol B (c : S.Cover)).2
      read_apply := fun c p y hy => reading_diracEnd B c p hy
      exists_gram := fun c => ⟨fun i j y => ∑ k,
        (FormCoeff.stdBasis 4).coord i (((S.coverChart (c : S.Cover)).bundleFrame B).vec k y) *
          (FormCoeff.stdBasis 4).coord j (((S.coverChart (c : S.Cover)).bundleFrame B).vec k y),
        fun i j => ContDiffOn.sum fun k _ =>
          ((((FormCoeff.stdBasis 4).coord i).toContinuousLinearMap.contDiff.comp_contDiffOn
            ((S.coverChart (c : S.Cover)).contDiffOn_frame k))).mul
          ((((FormCoeff.stdBasis 4).coord j).toContinuousLinearMap.contDiff.comp_contDiffOn
            ((S.coverChart (c : S.Cover)).contDiffOn_frame k))),
        fun i j y hy => (hF c).inner_symbol_add hy (hskew c) i j,
        fun y hy p hp => (hF c).sum_coord_mul_inner_pos hy hp⟩ }
  intro c f w hf hw hws hwU
  have hsm := contDiffOn_diracSymbol B c
  have hne : ∀ z ∈ (extChartAt (𝓡 4) c).target, (bundleCharts B).chartDensity c z ≠ 0 :=
    fun z hz => ((bundleCharts B).density_pos c _ ((extChartAt (𝓡 4) c).map_target hz)).ne'
  refine (DiracSystem.integral_inner_formalAdjoint (μ := μ) (isOpen_extChartAt_target c) hws hwU
    (fun i => FormCoeff.stdBasis 4 i) (((bundleCharts B).contDiffOn_density c).of_le (by simp)) hne
    (fun i => (hsm.1 i).of_le (by simp)) hsm.2.continuousOn (hf.of_le (by simp))
    (hw.contDiffOn.of_le (by simp))
    (.inr fun x hx => image_eq_zero_of_notMem_tsupport hx)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ (extChartAt (𝓡 4) c).target
  · refine congrArg (fun r => (bundleCharts B).chartDensity c y * ⟪f y, r⟫) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => ?_) ?_)
    · rw [diracSymbol, Riemannian.Weitzenbock.IsDiracFrame.adjoint_symbol hy (hskew c)]
    · exact congrArg (fun A : EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ κ => A (w y))
        ((hF c).formalAdjointZero_eq hy (fun z hz => chartDensity_bundleCharts B c hz) (hskew c))
  · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hwU h),
      fderiv_of_notMem_tsupport ℝ fun h => hy (hwU h)]

/-- **The Dirac operator of the bundle is regular.** -/
theorem regularOperator_diracEnd :
    letI := (bundleCharts B).normedAddCommGroup μ
    letI := (bundleCharts B).innerProductSpace μ
    SpectralFlow.RegularOperator (diracEnd B : End ℝ (bundleCharts B).SmoothSection) :=
  letI := (bundleCharts B).normedAddCommGroup μ
  letI := (bundleCharts B).innerProductSpace μ
  (isDirac_diracEnd B μ).regularOperator

end Manifold.SpincStructureFour

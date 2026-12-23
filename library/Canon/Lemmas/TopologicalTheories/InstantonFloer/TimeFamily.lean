/-
Functions of a time and a point of a manifold with a frame: derivatives in time and along the
frame.
-/
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Families in time

For `F : ℝ → M → V` smooth in time and point together the derivative in time and the derivatives
along a frame are smooth in the same sense and commute, and on a compact manifold one may
differentiate under the integral sign.

## Main results

* `FarTopology.InstantonClosed.contMDiff_timeDeriv`, `contMDiff_deriv_family`: smoothness.
* `FarTopology.InstantonClosed.hasDerivAt_deriv_family`: the two derivatives commute.
* `FarTopology.InstantonClosed.hasDerivAt_integral_family`: differentiation under the integral.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The function `F` of a time and a point is smooth in both together. -/
abbrev IsSmoothFamily {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : ℝ → M → V) :
    Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × M => F p.1 p.2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ → M → V}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Each slice of a smooth family is smooth. -/
theorem contMDiff_slice (hF : IsSmoothFamily F) (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (F t) :=
  hF.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold (𝓡 3) ∞ M] in
/-- At each point a smooth family is smooth in the time. -/
theorem contDiff_time (hF : IsSmoothFamily F) (x : M) : ContDiff ℝ ∞ fun t => F t x :=
  (hF.comp (contMDiff_id.prodMk (contMDiff_const (c := x)))).contDiff

/-- A smooth family read in a chart is smooth. -/
theorem contDiffOn_chartFamily (hF : IsSmoothFamily F) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        F q.1 ((extChartAt (𝓡 3) x₀).symm q.2))
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hF.comp_contMDiffOn (contMDiffOn_fst.prodMk
    ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun q hq => hq.2))

/-- A family that is smooth in each chart is smooth. -/
theorem isSmoothFamily_of_chart
    (h : ∀ x₀ : M, ∃ G : ℝ × EuclideanSpace ℝ (Fin 3) → V,
      ContDiffOn ℝ ∞ G (univ ×ˢ (extChartAt (𝓡 3) x₀).target) ∧
      ∀ t, ∀ y ∈ (extChartAt (𝓡 3) x₀).source, F t y = G (t, extChartAt (𝓡 3) x₀ y)) :
    IsSmoothFamily F := by
  intro p
  obtain ⟨G, hG, hFG⟩ := h p.2
  have hs : IsOpen (univ ×ˢ (extChartAt (𝓡 3) p.2).source : Set (ℝ × M)) :=
    isOpen_univ.prod (isOpen_extChartAt_source p.2)
  have hG' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, V) ∞ G
      (univ ×ˢ (extChartAt (𝓡 3) p.2).target) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hG.contMDiffOn
  have hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (extChartAt (𝓡 3) p.2)
      (extChartAt (𝓡 3) p.2).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hc := hG'.comp (contMDiffOn_fst.prodMk
    (hφ.comp (t := (extChartAt (𝓡 3) p.2).source)
      (contMDiffOn_snd (I := 𝓘(ℝ, ℝ)) (s := (univ ×ˢ (extChartAt (𝓡 3) p.2).source : Set (ℝ × M))))
      fun q hq => hq.2))
    fun q hq => ⟨trivial, (extChartAt (𝓡 3) p.2).map_source hq.2⟩
  refine ((hc.congr fun q hq => hFG q.1 q.2 hq.2).contMDiffAt (hs.mem_nhds ?_))
  exact ⟨trivial, mem_extChartAt_source p.2⟩

/-- The derivative in time of a smooth family is smooth. -/
theorem contMDiff_timeDeriv (hF : IsSmoothFamily F) :
    IsSmoothFamily fun t x => deriv (fun s => F s x) t := by
  refine isSmoothFamily_of_chart fun x₀ => ?_
  set S : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := univ ×ˢ (extChartAt (𝓡 3) x₀).target with hS
  have hSo : IsOpen S := isOpen_univ.prod (isOpen_extChartAt_target x₀)
  set G : ℝ × EuclideanSpace ℝ (Fin 3) → V := fun q => F q.1 ((extChartAt (𝓡 3) x₀).symm q.2)
  have hG := contDiffOn_chartFamily hF x₀
  refine ⟨fun q => fderiv ℝ G q (1, 0),
    (hG.fderiv_of_isOpen hSo (by simp)).clm_apply contDiffOn_const, fun t y hy => ?_⟩
  have hy' := (extChartAt (𝓡 3) x₀).map_source hy
  have hd : DifferentiableAt ℝ G (t, extChartAt (𝓡 3) x₀ y) :=
    (hG.contDiffAt (hSo.mem_nhds ⟨trivial, hy'⟩)).differentiableAt (by simp)
  have hc : HasDerivAt (fun s : ℝ => (s, extChartAt (𝓡 3) x₀ y))
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t _)
  have := hd.hasFDerivAt.comp_hasDerivAt t hc
  refine (this.congr_of_eventuallyEq (.of_forall fun s => ?_)).deriv
  show F s y = F s ((extChartAt (𝓡 3) x₀).symm (extChartAt (𝓡 3) x₀ y))
  rw [(extChartAt (𝓡 3) x₀).left_inv hy]

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative along the frame, read in a chart. -/
theorem frameDeriv_eq_fderiv_chart {f : M → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (a : Fin 3)
    (x₀ : M) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    Manifold.frameDeriv e.toFun a f ((extChartAt (𝓡 3) x₀).symm y) =
      fderiv ℝ (fun z => f ((extChartAt (𝓡 3) x₀).symm z)) y
        (Manifold.chartVectorField (e.toFun a) x₀ y) := by
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
      (extChartAt (𝓡 3) x₀).symm y :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 3) (x := x₀)).mdifferentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)
  rw [← mfderiv_eq_fderiv, Manifold.frameDeriv,
    show (fun z => f ((extChartAt (𝓡 3) x₀).symm z)) = f ∘ (extChartAt (𝓡 3) x₀).symm from rfl,
    mfderiv_comp y ((hf _).mdifferentiableAt (by simp)) hs]
  exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) f ((extChartAt (𝓡 3) x₀).symm y))
    (Manifold.mfderiv_extChartAt_symm_chartVectorField (e.toFun a) x₀ hy).symm

/-- The derivative along the frame of a slice is the derivative of the family in the chart in a
spatial direction. -/
theorem frameDeriv_slice_eq (hF : IsSmoothFamily F) (a : Fin 3) (x₀ : M) (t : ℝ) {y : M}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).source) :
    Manifold.frameDeriv e.toFun a (F t) y =
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => F q.1 ((extChartAt (𝓡 3) x₀).symm q.2))
        (t, extChartAt (𝓡 3) x₀ y)
        (0, Manifold.chartVectorField (e.toFun a) x₀ (extChartAt (𝓡 3) x₀ y)) := by
  have hy' := (extChartAt (𝓡 3) x₀).map_source hy
  have h := frameDeriv_eq_fderiv_chart e (contMDiff_slice hF t) a x₀ hy'
  rw [(extChartAt (𝓡 3) x₀).left_inv hy] at h
  refine h.trans ?_
  have hd : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => F q.1 ((extChartAt (𝓡 3) x₀).symm q.2))
      (t, extChartAt (𝓡 3) x₀ y) :=
    ((contDiffOn_chartFamily hF x₀).contDiffAt
      ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨trivial, hy'⟩)).differentiableAt
      (by simp)
  have hc := hd.hasFDerivAt.comp (extChartAt (𝓡 3) x₀ y)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (e₀ := t) (f₀ := extChartAt (𝓡 3) x₀ y))
  rw [show (fun z => F t ((extChartAt (𝓡 3) x₀).symm z)) =
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => F q.1 ((extChartAt (𝓡 3) x₀).symm q.2)) ∘
        fun z => (t, z) from rfl, hc.fderiv]
  rfl

/-- The derivative along the frame of a smooth family is a smooth family. -/
theorem contMDiff_deriv_family (hF : IsSmoothFamily F) (a : Fin 3) :
    IsSmoothFamily fun t => Manifold.frameDeriv e.toFun a (F t) := by
  refine isSmoothFamily_of_chart fun x₀ => ?_
  have hSo : IsOpen (univ ×ˢ (extChartAt (𝓡 3) x₀).target :
      Set (ℝ × EuclideanSpace ℝ (Fin 3))) := isOpen_univ.prod (isOpen_extChartAt_target x₀)
  have hv := Manifold.contDiffOn_chartVectorField (e.contMDiff_toFun a) x₀
  exact ⟨fun q => fderiv ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => F q.1 ((extChartAt (𝓡 3) x₀).symm q.2)) q
      (0, Manifold.chartVectorField (e.toFun a) x₀ q.2),
    ((contDiffOn_chartFamily hF x₀).fderiv_of_isOpen hSo (by simp)).clm_apply
      (contDiffOn_const.prodMk (hv.comp contDiffOn_snd fun q hq => hq.2)),
    fun t y hy => frameDeriv_slice_eq e hF a x₀ t hy⟩

/-- **The derivative in time commutes with the derivative along the frame.** -/
theorem hasDerivAt_deriv_family (hF : IsSmoothFamily F) (a : Fin 3) (t : ℝ) (x : M) :
    HasDerivAt (fun s => Manifold.frameDeriv e.toFun a (F s) x)
      (Manifold.frameDeriv e.toFun a (fun y => deriv (fun s => F s y) t) x) t := by
  set φ := extChartAt (𝓡 3) x
  set G : ℝ × EuclideanSpace ℝ (Fin 3) → V := fun q => F q.1 (φ.symm q.2) with hGdef
  set v := Manifold.chartVectorField (e.toFun a) x (φ x)
  have hSo : IsOpen (univ ×ˢ φ.target : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :=
    isOpen_univ.prod (isOpen_extChartAt_target x)
  have hx : φ x ∈ φ.target := φ.map_source (mem_extChartAt_source x)
  have hG : ContDiffAt ℝ ∞ G (t, φ x) :=
    (contDiffOn_chartFamily hF x).contDiffAt (hSo.mem_nhds ⟨trivial, hx⟩)
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) (t, φ x) :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s => fderiv ℝ G (s, φ x) (0, v))
      (fderiv ℝ (fderiv ℝ G) (t, φ x) (1, 0) (0, v)) t :=
    (ContinuousLinearMap.apply ℝ V ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt t
      (hG'.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (φ x))))
  refine (h1.congr_of_eventuallyEq (.of_forall fun s =>
    frameDeriv_slice_eq e hF a x s (mem_extChartAt_source x))).congr_deriv ?_
  have h2 := frameDeriv_eq_fderiv_chart e (contMDiff_slice (contMDiff_timeDeriv hF) t) a x hx
  rw [φ.left_inv (mem_extChartAt_source x)] at h2
  refine Eq.trans ?_ h2.symm
  have heq : (fun z => deriv (fun s => F s (φ.symm z)) t) =ᶠ[𝓝 (φ x)]
      fun z => fderiv ℝ G (t, z) (1, 0) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hx] with z hz
    have hd : DifferentiableAt ℝ G (t, z) :=
      ((contDiffOn_chartFamily hF x).contDiffAt
        (hSo.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))).deriv
  have h3 : HasFDerivAt (fun z => fderiv ℝ G (t, z) (1, 0))
      ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))).comp
        ((fderiv ℝ (fderiv ℝ G) (t, φ x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))))) (φ x) :=
    (ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))).hasFDerivAt.comp _
      (hG'.hasFDerivAt.comp (φ x)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (e₀ := t) (f₀ := φ x)))
  rw [show fderiv ℝ (fun z => deriv (fun s => F s (φ.symm z)) t) (φ x) = _ from
    (h3.congr_of_eventuallyEq heq).fderiv]
  exact hG.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    (1, 0) (0, v)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Differentiation under the integral sign** on a closed manifold. -/
theorem hasDerivAt_integral_family {f f' : ℝ → M → V} (hf : ∀ t, Continuous (f t))
    (hf' : Continuous fun p : ℝ × M => f' p.1 p.2)
    (hd : ∀ t x, HasDerivAt (fun s => f s x) (f' t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, f s x ∂Manifold.frameVolume e.toFun)
      (∫ x, f' t x ∂Manifold.frameVolume e.toFun) t := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hf'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := f') (bound := fun _ => C) (Icc_mem_nhds (sub_one_lt t) (lt_add_one t))
    (.of_forall fun s => (hf s).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_).2
  · exact (hf t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun x s hs => hC (s, x) ⟨hs, trivial⟩
  · exact integrable_const C
  · exact .of_forall fun x s _ => hd s x

end FarTopology.InstantonClosed

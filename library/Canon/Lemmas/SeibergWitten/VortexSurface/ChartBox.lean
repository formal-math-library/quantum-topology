/-
Functions on the product of a line with a three-manifold, in charts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameChart

/-!
# Boxes in charts

We read functions on the product of a line with a three-manifold in charts of the manifold. Their
derivatives along tangent vectors are the usual ones. Functions with bounded derivatives are nearly
constant on small boxes, with a size that does not depend on the time.

## Main definition

* `SeibergWitten.VortexSurface.chartBox`: the boxes.

## Main results

* `SeibergWitten.VortexSurface.fderiv_inChart`: derivatives in a chart.
* `SeibergWitten.VortexSurface.IsTestField.exists_inChart`: functions with compact support.
* `SeibergWitten.VortexSurface.HasBoundedDerivs.eventually_norm_sub_le`: functions with bounded
  derivatives.
-/

open EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A box in the product of the line with a chart. -/
def chartBox (x₀ : Y) (t r : ℝ) : Set (ℝ × Y) := {p | p.2 ∈ (extChartAt (𝓡 3) x₀).source ∧
  (p.1, extChartAt (𝓡 3) x₀ p.2) ∈ ball (t, extChartAt (𝓡 3) x₀ x₀) r}

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth function on the product is smooth in a chart. -/
theorem contDiffAt_inChart {V : ℝ → Y → W} (x₀ : Y) {q : ℝ × Space}
    (hq : q.2 ∈ (extChartAt (𝓡 3) x₀).target)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => V p.1 p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Space => V q.1 ((extChartAt (𝓡 3) x₀).symm q.2)) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, Space) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm q.2 :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hq)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × Space) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × Space => (q.1, (extChartAt (𝓡 3) x₀).symm q.2)) q :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (h1.comp q contDiff_snd.contMDiff.contMDiffAt)
  exact ((hV _).comp q h2).contDiffAt

/-- **Derivatives in a chart.** -/
theorem fderiv_inChart {V : ℝ → Y → W} {x₀ : Y}
    {G : Space → ℍ[ℝ] →L[ℝ] ℝ × Space} (hG : ∀ p : ℝ × Y, p.2 ∈ (extChartAt (𝓡 3) x₀).source →
      ∀ h : ℍ[ℝ], lineChange p.2 x₀ p.2 (tangentVector e p h) = G (extChartAt (𝓡 3) x₀ p.2) h)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => V p.1 p.2) {q : ℝ × Space}
    (hq : q.2 ∈ (extChartAt (𝓡 3) x₀).target) (h : ℍ[ℝ]) :
    fderiv ℝ (fun q : ℝ × Space => V q.1 ((extChartAt (𝓡 3) x₀).symm q.2)) q (G q.2 h) =
      pathDeriv e V q.1 ((extChartAt (𝓡 3) x₀).symm q.2) h := by
  set φ := extChartAt (𝓡 3) x₀ with hφ
  set f := fun q : ℝ × Space => V q.1 (φ.symm q.2)
  have hd : DifferentiableAt ℝ f q := (contDiffAt_inChart x₀ hq hV).differentiableAt (by simp)
  have h1 : G q.2 h = (h.re, 0) + (0, h.imI • chartVectorField (e 0) x₀ q.2 +
      h.imJ • chartVectorField (e 1) x₀ q.2 + h.imK • chartVectorField (e 2) x₀ q.2) := by
    have h2 := hG (q.1, φ.symm q.2) (φ.map_target hq) h
    rw [φ.right_inv hq] at h2
    have h3 (A : Space →L[ℝ] Space) (a b c : ℝ) (x y z : Space) :
        A (a • x + b • y + c • z) = a • A x + b • A y + c • A z := by
      simp only [map_add, map_smul]
    have h4 (k : Fin 3) : tangentCoordChange (𝓡 3) (φ.symm q.2) x₀ (φ.symm q.2)
        (e k (φ.symm q.2)) = chartVectorField (e k) x₀ q.2 :=
      tangentCoordChange_apply_eq_chartVectorField (e k) x₀ hq
    rw [← h2]
    refine Prod.ext (add_zero h.re).symm
      ((h3 (tangentCoordChange (𝓡 3) (φ.symm q.2) x₀ (φ.symm q.2))
      h.imI h.imJ h.imK (e 0 _) (e 1 _) (e 2 _)).trans ?_)
    rw [h4, h4, h4]
    exact (zero_add _).symm
  have h2 (k : Fin 3) : fderiv ℝ f q (0, chartVectorField (e k) x₀ q.2) =
      frameDeriv e k (V q.1) (φ.symm q.2) := by
    have h3 := (HasFDerivAt.comp (f := fun x : Space => (q.1, x)) q.2 hd.hasFDerivAt
      (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
    have h4 := fderiv_comp_extChartAt_symm_chartVectorField (e k) x₀ hq (h := V q.1)
      ((hV.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
    rw [frameDeriv, ← h4]
    exact (congrArg (fun A : Space →L[ℝ] W => A (chartVectorField (e k) x₀ q.2)) h3).symm
  have h3 : fderiv ℝ f q (h.re, 0) = h.re • deriv (fun s => V s (φ.symm q.2)) q.1 := by
    have h4 := (HasFDerivAt.comp (f := fun t : ℝ => (t, q.2)) q.1 hd.hasFDerivAt
      (hasFDerivAt_prodMk_left q.1 q.2)).hasDerivAt.deriv
    rw [show deriv (fun s => V s (φ.symm q.2)) q.1 = _ from h4, ← map_smul]
    simp
  rw [h1, map_add, h3, pathDeriv]
  have h4 (a b c : Space) : ((0 : ℝ), a + b + c) = (0, a) + (0, b) + (0, c) := by simp
  have h5 (c : ℝ) (a : Space) : ((0 : ℝ), c • a) = c • ((0 : ℝ), a) := by simp
  rw [h4, h5, h5, h5, map_add, map_add, map_smul, map_smul, map_smul, h2, h2, h2]
  abel

/-- A function with compact support in a chart as a function on the model space. -/
theorem IsTestField.exists_inChart {Ω : Set (ℝ × Y)} {w : ℝ → Y → W} (hw : IsTestField Ω w)
    {x₀ : Y} (hx : ∀ p ∈ tsupport (fun p : ℝ × Y => w p.1 p.2),
      p.2 ∈ (extChartAt (𝓡 3) x₀).source) :
    ∃ f : ℝ × Space → W, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ (fun p : ℝ × Y => (p.1, extChartAt (𝓡 3) x₀ p.2)) ''
        tsupport (fun p : ℝ × Y => w p.1 p.2) ∧
      ∀ q : ℝ × Space, q.2 ∈ (extChartAt (𝓡 3) x₀).target →
        f q = w q.1 ((extChartAt (𝓡 3) x₀).symm q.2) := by
  set φ := extChartAt (𝓡 3) x₀
  set S := tsupport fun p : ℝ × Y => w p.1 p.2
  set Φ : ℝ × Y → ℝ × Space := fun p => (p.1, φ p.2)
  have hK : IsCompact (Φ '' S) := hw.2.1.isCompact.image_of_continuousOn
    (continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd hx))
  have hT : IsOpen ((univ : Set ℝ) ×ˢ φ.target) :=
    isOpen_univ.prod (isOpen_extChartAt_target_of_boundaryless x₀)
  have hKT : Φ '' S ⊆ univ ×ˢ φ.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨trivial, φ.map_source (hx p hp)⟩
  set f : ℝ × Space → W := (univ ×ˢ φ.target).indicator fun q => w q.1 (φ.symm q.2) with hf
  have h1 (q : ℝ × Space) (hq : q.2 ∈ φ.target) : f q = w q.1 (φ.symm q.2) :=
    indicator_of_mem (show q ∈ univ ×ˢ φ.target from ⟨trivial, hq⟩) _
  have h0 (q : ℝ × Space) (hq : q ∉ Φ '' S) : f q = 0 := by
    by_cases hq' : q.2 ∈ φ.target
    · rw [h1 q hq']
      refine image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => w p.1 p.2)
        (x := (q.1, φ.symm q.2)) fun h => hq ⟨_, h, Prod.ext rfl (φ.right_inv hq')⟩
    · exact indicator_of_notMem (fun h => hq' h.2) _
  refine ⟨f, contDiff_iff_contDiffAt.2 fun q => ?_, HasCompactSupport.intro hK h0,
    closure_minimal (fun q hq => by_contra fun h => hq (h0 q h)) hK.isClosed, h1⟩
  by_cases hq : q.2 ∈ φ.target
  · refine (contDiffAt_inChart x₀ hq hw.1).congr_of_eventuallyEq ?_
    filter_upwards [hT.mem_nhds ⟨trivial, hq⟩] with z hz using h1 z hz.2
  · refine contDiffAt_const (c := (0 : W)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKT h).2] with z hz using h0 z hz

/-- Functions with bounded derivatives are nearly constant on small boxes. -/
theorem HasBoundedDerivs.eventually_norm_sub_le {V : ℝ → Y → W} (hV : HasBoundedDerivs e V)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, ∀ p ∈ chartBox x₀ t r, ∀ q ∈ chartBox x₀ t r,
      ‖V p.1 p.2 - V q.1 q.2‖ ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_pathDeriv_le_of_forall hV.exists_norm_le
  obtain ⟨G, hGs, hGi, hG⟩ := exists_tangentVector_inChart he x₀
  set φ := extChartAt (𝓡 3) x₀ with hφ
  have hT : φ.target ∈ 𝓝 (φ x₀) := extChartAt_target_mem_nhds x₀
  have hI : ContinuousAt (fun x => (G x).inverse) (φ x₀) :=
    ((hGi _ (mem_extChartAt_target x₀)).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (hGs.continuousOn.continuousAt hT)
  have hI' : ContinuousAt (fun x => ‖(G x).inverse‖) (φ x₀) :=
    ContinuousAt.norm (E := ℝ × Space →L[ℝ] ℍ[ℝ]) hI
  obtain ⟨r₀, hr₀, h0⟩ := Metric.mem_nhds_iff.1 ((eventually_mem_set.2 hT).and
    (hI'.eventually_lt_const (lt_add_one ‖(G (φ x₀)).inverse‖)))
  set M := ‖(G (φ x₀)).inverse‖ + 1
  have hM : 0 < M := by positivity
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), r < r₀ ∧ C * M * (2 * r) < ε :=
    (eventually_lt_nhds hr₀).and ((show ContinuousAt (fun r => C * M * (2 * r)) 0 by
      fun_prop).tendsto.eventually_lt_const (by simpa))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1] with r hr t p hp q hq
  have h2 (z : ℝ × Space) (hz : z ∈ ball (t, φ x₀) r) :
      DifferentiableAt ℝ (fun q : ℝ × Space => V q.1 (φ.symm q.2)) z ∧
      ‖fderiv ℝ (fun q : ℝ × Space => V q.1 (φ.symm q.2)) z‖ ≤ C * M := by
    rw [← ball_prod_same] at hz
    obtain ⟨h3, h4⟩ := h0 (ball_subset_ball hr.1.le hz.2)
    refine ⟨(contDiffAt_inChart x₀ h3 hV.contMDiff).differentiableAt (by simp),
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_⟩
    have h5 := fderiv_inChart hG hV.contMDiff h3 ((G z.2).inverse k)
    rw [(hGi _ h3).self_apply_inverse] at h5
    rw [h5, mul_assoc]
    exact (hC _ _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ k).trans
      (mul_le_mul_of_nonneg_right h4.le (norm_nonneg k))) hC0)
  have h3 := (convex_ball _ r).norm_image_sub_le_of_norm_fderiv_le (fun z hz => (h2 z hz).1)
    (fun z hz => (h2 z hz).2) hq.2 hp.2
  rw [φ.left_inv hp.1, φ.left_inv hq.1] at h3
  refine h3.trans (le_trans ?_ hr.2.le)
  gcongr
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (p.1, φ p.2) (q.1, φ q.2) (t, φ x₀), mem_ball.1 hp.2,
    mem_ball.1 hq.2]

end SeibergWitten.VortexSurface

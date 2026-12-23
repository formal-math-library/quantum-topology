/-
The Levi-Civita derivative of a vector field computed in an arbitrary chart of the manifold.
-/
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# The Levi-Civita connection in any preferred chart

`Manifold.leviCivita g Y x v` is defined in the chart at `x`. It is the same expression
`D Y + Γ(·, Y)` in every preferred chart around `x`, and this makes it smooth in the point.

## Main results

* `Manifold.leviCivita.contDiffAt_chartField`: a smooth field has smooth components.
* `Manifold.leviCivita.chartField_apply_leviCivita`: the formula in the chart at any point.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold.leviCivita

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- A change of coordinates of tangent vectors is the derivative of the transition map. -/
theorem tangentCoordChange_eq_fderiv (p q x : M) :
    tangentCoordChange (𝓡 n) p q x =
      fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin n)) q ∘
        (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) p x) := by
  rw [tangentCoordChange_def]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, range_id,
    fderivWithin_univ]

/-- The metric in the chart at `p` is a metric in coordinates on the image of the chart. -/
theorem isMetricOn_chartMetric (p : M) :
    Riemannian.IsMetricOn (chartMetric g p) (chartAt (EuclideanSpace ℝ (Fin n)) p).target where
  isOpen := (chartAt (EuclideanSpace ℝ (Fin n)) p).open_target
  contDiffOn := (Riemannian.contDiffOn_chartMetric g (chart_mem_atlas _ p)).congr
    fun _ hz => chartMetric_eq g hz
  symm z u v := g.symm ((extChartAt (𝓡 n) p).symm z) _ _
  pos z hz u hu := by
    rw [chartMetric_eq g hz]
    exact (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ p)).pos z hz u hu

variable {g}

/-- The components of a smooth field in the chart at `p` are smooth. -/
theorem contDiffAt_chartField {Y : (x : M) → TangentSpace (𝓡 n) x} {p x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (hY : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x) :
    ContDiffAt ℝ ∞ (chartField Y p) (chartAt (EuclideanSpace ℝ (Fin n)) p x) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) p
  have h := ((trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n)) p).contMDiffAt_section_iff (IB := 𝓡 n) (n := ∞) (s := Y) hx).1 hY
  have hs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm (e x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  rw [← e.left_inv hx] at h
  refine (contMDiffAt_iff_contDiffAt.1 (h.comp (e x) hs)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => rfl

/-- **The Levi-Civita derivative in the chart at any point `p` around `x`.** -/
theorem chartField_apply_leviCivita {Y : (x : M) → TangentSpace (𝓡 n) x} {p x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (hY : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (v : EuclideanSpace ℝ (Fin n)) :
    tangentCoordChange (𝓡 n) x p x (leviCivita g Y x v) =
      fderiv ℝ (chartField Y p) (chartAt (EuclideanSpace ℝ (Fin n)) p x)
          (tangentCoordChange (𝓡 n) x p x v) +
        Riemannian.christoffel (chartMetric g p) (chartAt (EuclideanSpace ℝ (Fin n)) p x)
          (tangentCoordChange (𝓡 n) x p x v) (tangentCoordChange (𝓡 n) x p x (Y x)) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  set e' := chartAt (EuclideanSpace ℝ (Fin n)) p
  set τ := e' ∘ e.symm with hτdef
  set y := e x with hy
  have hyt : y ∈ e.target := e.map_source (mem_chart_source _ x)
  have hyx : e.symm y = x := e.left_inv (mem_chart_source _ x)
  have hτy : τ y = e' x := by simp [hτdef, hyx]
  have hyp : e.symm y ∈ e'.source := by rwa [hyx]
  have hτ : ContDiffAt ℝ ∞ τ y :=
    Riemannian.contDiffAt_transition (chart_mem_atlas _ x) (chart_mem_atlas _ p) hyt hyp
  have hA : tangentCoordChange (𝓡 n) x p x = fderiv ℝ τ y :=
    tangentCoordChange_eq_fderiv x p x
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ e.target ∧ e.symm z ∈ e'.source :=
    Filter.inter_mem (e.open_target.mem_nhds hyt)
      ((e.symm.continuousAt (by simpa using hyt)).preimage_mem_nhds
        (e'.open_source.mem_nhds hyp))
  have key : ∀ (r q : M) (w : EuclideanSpace ℝ (Fin n)),
      (chartAt (EuclideanSpace ℝ (Fin n)) r).symm w = q →
        chartField Y r w = tangentCoordChange (𝓡 n) q r q (Y q) := fun r q w hw => by
    subst hw
    rfl
  have hcomp : (fun z => chartField Y p (τ z)) =ᶠ[𝓝 y]
      fun z => fderiv ℝ τ z (chartField Y x z) := by
    filter_upwards [hnear] with z hz
    have hc : ∀ (r : M), (extChartAt (𝓡 n) r).source =
        (chartAt (EuclideanSpace ℝ (Fin n)) r).source := fun r => extChartAt_source (𝓡 n) r
    have h := tangentCoordChange_comp (I := 𝓡 n) (w := e.symm z) (x := x) (y := p)
      (z := e.symm z) (v := Y (e.symm z))
      ⟨⟨mem_extChartAt_source _, by rw [hc]; exact e.map_target hz.1⟩, by rw [hc]; exact hz.2⟩
    rw [tangentCoordChange_eq_fderiv x p (e.symm z)] at h
    rw [key p (e.symm z) (τ z) (e'.left_inv hz.2), key x (e.symm z) z rfl, ← h]
    exact congrArg₂ (fun w a => fderiv ℝ τ w a) (e.right_inv hz.1) rfl
  have hYx := contDiffAt_chartField (p := x) (mem_chart_source _ x) hY
  have hYp : ContDiffAt ℝ ∞ (chartField Y p) (τ y) := by
    rw [hτy]
    exact contDiffAt_chartField hx hY
  have hBd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hl : HasFDerivAt (fun z => chartField Y p (τ z))
      ((fderiv ℝ (chartField Y p) (τ y)).comp (fderiv ℝ τ y)) y :=
    (hYp.differentiableAt (by simp)).hasFDerivAt.comp y (hτ.differentiableAt (by simp)).hasFDerivAt
  have hr := hBd.clm_apply (hYx.differentiableAt (by simp)).hasFDerivAt
  have hD := congrArg
    (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
    (hl.unique (hr.congr_of_eventuallyEq hcomp))
  have hYy : chartField Y x y = Y x :=
    (key x x y hyx).trans (tangentCoordChange_self (mem_extChartAt_source x))
  simp only [ContinuousLinearMap.comp_apply, add_apply, hYy] at hD
  change fderiv ℝ (chartField Y p) (τ y) (fderiv ℝ τ y v) =
    fderiv ℝ τ y (fderiv ℝ (chartField Y x) y v) + fderiv ℝ (fderiv ℝ τ) y v (Y x) at hD
  have hτyt : τ y ∈ e'.target := by rw [hτy]; exact e'.map_source hx
  have hpull : Riemannian.PullsBackNear (chartMetric g x) (chartMetric g p) τ y := by
    refine ((Riemannian.pullsBackNear_chartMetric g (chart_mem_atlas _ x) (chart_mem_atlas _ p)
      hyt hyp).congr_left ?_).congr_right hτ.continuousAt ?_
    · filter_upwards [e.open_target.mem_nhds hyt] with z hz
      exact chartMetric_eq g hz
    · filter_upwards [e'.open_target.mem_nhds hτyt] with z hz
      exact chartMetric_eq g hz
  have hΓ := Riemannian.fderiv_christoffel (isMetricOn_chartMetric g x) (isMetricOn_chartMetric g p)
    hyt hτyt (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hpull v (Y x)
  have hlc : leviCivita g Y x v = fderiv ℝ (chartField Y x) y v +
      Riemannian.christoffel (chartMetric g x) y v (Y x) := by
    simp only [leviCivita, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
    rfl
  rw [hlc, hA, map_add, hΓ, ← hτy, hD]
  abel

end Manifold.leviCivita

/-
Derivatives, one-forms and the Levi-Civita derivative along smooth fields are smooth.
-/
import Canon.Lemmas.Manifold.DerivativeSection
import Canon.Lemmas.Manifold.LeviCivitaChart
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth dependence on the point

For smooth fields `V` and `Y` near a point, the derivative `df (V)` of a smooth function, the
value `θ (V)` of a smooth one-form and the Levi-Civita derivative `∇_V Y` are smooth near the
point.

## Main results

* `Manifold.contMDiffAt_mfderiv_section`, `Manifold.contMDiffAt_form_section`.
* `Manifold.leviCivita.contMDiffAt_apply`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The value of a smooth one-form on a smooth field is smooth. -/
theorem contMDiffAt_form_section {θ : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] G} {O : Set M}
    (hO : IsOpen O) {x : M} (hx : x ∈ O) [I.Boundaryless]
    (hθ : ContDiffOn ℝ ∞ (formInChartB I x θ)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O))
    {V : Π y : M, TangentSpace I y}
    (hV : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => θ y ![V y]) x := by
  have hW : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  have h1 : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] G) ∞
      (fun y => formInChartB I x θ (extChartAt I x y)) x :=
    (hθ.contDiffAt (hW.mem_nhds ⟨mem_extChartAt_target x, by
      simpa [mem_preimage, extChartAt_to_inv] using hx⟩)).contMDiffAt.comp x contMDiffAt_extChartAt
  have h2 : ContMDiffAt I 𝓘(ℝ, Fin 1 → E) ∞
      (fun y => ![tangentCoordChange I y x y (V y)]) x := by
    refine contMDiffAt_pi_space.2 fun k => ?_
    rw [Subsingleton.elim k 0]
    exact (contMDiffAt_section (s := V) (x₀ := x) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _))).1 hV
  have h3 : ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y =>
      formInChartB I x θ (extChartAt I x y) ![tangentCoordChange I y x y (V y)]) x := by
    have hc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] G) ∞ (fun y =>
        (ContinuousAlternatingMap.ofSubsingleton ℝ E G (0 : Fin 1)).symm
          (formInChartB I x θ (extChartAt I x y))) x :=
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := G) (0 : Fin 1)).symm.contDiff
        (n := ∞)).contMDiff.contMDiffAt.comp x h1
    refine (hc.clm_apply (contMDiffAt_pi_space.1 h2 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    show formInChartB I x θ (extChartAt I x y) _ = formInChartB I x θ (extChartAt I x y) _
    exact congrArg _ (funext fun k => by rw [Subsingleton.elim k 0])
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  suffices h : ∀ q : M, q = y → θ y ![V y] =
      θ q fun k => tangentCoordChange I x q q ((![tangentCoordChange I y x y (V y)] : Fin 1 → E) k)
    from h _ ((extChartAt I x).left_inv hy)
  rintro q rfl
  refine congrArg (θ q) (funext fun k => ?_)
  rw [Subsingleton.elim k 0]
  exact ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hy⟩, mem_extChartAt_source q⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source q))).symm

namespace leviCivita

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : N => TangentSpace (𝓡 n) y)}

/-- **The Levi-Civita derivative of a smooth field along a smooth field is smooth.** -/
theorem contMDiffAt_apply {Y V : Π y : N, TangentSpace (𝓡 n) y} {O : Set N} (hO : IsOpen O)
    {x : N} (hx : x ∈ O)
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) N)) O)
    (hV : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) N)) x) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, leviCivita g Y y (V y)⟩ : TangentBundle (𝓡 n) N)) x := by
  refine (contMDiffAt_section (s := fun y => leviCivita g Y y (V y)) (x₀ := x)
    (F := EuclideanSpace ℝ (Fin n)) (IB := 𝓡 n) (E := (TangentSpace (𝓡 n) : N → Type _))).2 ?_
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : x ∈ e.source := mem_chart_source _ x
  have hv : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun y => tangentCoordChange (𝓡 n) y x y (V y)) x :=
    (contMDiffAt_section (s := V) (x₀ := x) (F := EuclideanSpace ℝ (Fin n)) (IB := 𝓡 n)
      (E := (TangentSpace (𝓡 n) : N → Type _))).1 hV
  have hy : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun y => tangentCoordChange (𝓡 n) y x y (Y y)) x :=
    (contMDiffAt_section (s := Y) (x₀ := x) (F := EuclideanSpace ℝ (Fin n)) (IB := 𝓡 n)
      (E := (TangentSpace (𝓡 n) : N → Type _))).1 (hY.contMDiffAt (hO.mem_nhds hx))
  have hch : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) he
  have hdY : ContMDiffAt (𝓡 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞
      (fun y => fderiv ℝ (chartField Y x) (e y)) x :=
    (((contDiffAt_chartField he (hY.contMDiffAt (hO.mem_nhds hx))).fderiv_right
      (m := ∞) (by simp)).contMDiffAt).comp x hch
  have hΓ : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) ∞
      (fun y => Riemannian.christoffelCLM (chartMetric g x) (e y)) x :=
    (((isMetricOn_chartMetric g x).contDiffOn_christoffelCLM.contDiffAt
      (e.open_target.mem_nhds (e.map_source he))).contMDiffAt).comp x hch
  refine ((hdY.clm_apply hv).add ((hΓ.clm_apply hv).clm_apply hy)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds he, hO.mem_nhds hx] with y hys hyO
  exact (chartField_apply_leviCivita hys (hY.contMDiffAt (hO.mem_nhds hyO)) (V y)).trans
    rfl

end leviCivita

end Manifold

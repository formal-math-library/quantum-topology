/-
The curvature of the Levi-Civita derivative.
-/
import Canon.Lemmas.Manifold.LeviCivitaChart

/-!
# The curvature of the Levi-Civita derivative

The curvature tensor of a Riemannian metric in coordinates is the commutator of the derivatives
along two vector fields, less the derivative along their bracket.

## Main results

* `Riemannian.IsMetricOn.curvature_eq_commutator`: the curvature in coordinates.
* `Manifold.leviCivita.chartField_leviCivita`: the derivative along a field, in a chart.
* `Manifold.leviCivita.curvature_eq`: the curvature on a manifold.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {z : E}

/-- The covariant derivative of the field `b` along the field `a`, in coordinates. -/
def covField (g : E → E →L[ℝ] E →L[ℝ] ℝ) (a b : E → E) (z : E) : E :=
  fderiv ℝ b z (a z) + christoffelCLM g z (a z) (b z)

/-- **The curvature** is the commutator of covariant derivatives. -/
theorem IsMetricOn.curvature_eq_commutator (h : IsMetricOn g U) (hz : z ∈ U) {a b c : E → E}
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) (hc : ContDiffAt ℝ ∞ c z) :
    curvature g z (a z) (b z) (c z) =
      covField g a (covField g b c) z - covField g b (covField g a c) z -
        covField g (fun _ => fderiv ℝ b z (a z) - fderiv ℝ a z (b z)) c z := by
  have hd : ∀ {b : E → E}, ContDiffAt ℝ ∞ b z → HasFDerivAt b (fderiv ℝ b z) z :=
    fun hb => (hb.differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) z) z :=
    ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ {b : E → E}, ContDiffAt ℝ ∞ b z → ∀ u,
      fderiv ℝ (covField g b c) z u = fderiv ℝ (fderiv ℝ c) z u (b z) +
        fderiv ℝ c z (fderiv ℝ b z u) + (fderiv ℝ (christoffelCLM g) z u (b z) (c z) +
          christoffelCLM g z (fderiv ℝ b z u) (c z) +
          christoffelCLM g z (b z) (fderiv ℝ c z u)) := fun {b} hb u => by
    have h2 : HasFDerivAt (covField g b c) _ z := (hd2.clm_apply (hd hb)).add
      (((h.differentiableAt_christoffelCLM hz).hasFDerivAt.clm_apply (hd hb)).clm_apply (hd hc))
    rw [h2.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  have h3 := (hc.of_le (m := ((2 : ℕ∞) : WithTop ℕ∞))
    (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) (a z) (b z)
  change _ = fderiv ℝ (covField g b c) z (a z) + christoffelCLM g z (a z) (covField g b c z) -
    (fderiv ℝ (covField g a c) z (b z) + christoffelCLM g z (b z) (covField g a c z)) - _
  rw [h1 hb, h1 ha, h3, h.curvature_eq hz]
  simp only [covField, map_sub, map_add, sub_apply]
  abel

end Riemannian

namespace Manifold.leviCivita

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {X Y Z : (x : M) → TangentSpace (𝓡 n) x}

/-- The derivative of a field along another, in the chart at a point. -/
theorem chartField_leviCivita
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) (x : M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target) :
    chartField (fun y => leviCivita g Z y (Y y)) x z =
      Riemannian.covField (chartMetric g x) (chartField Y x) (chartField Z x) z := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he
  have h1 := chartField_apply_leviCivita (g := g) (p := x) (x := e.symm z) (e.map_target hz)
    (hZ _) (Y (e.symm z))
  rw [← he, e.right_inv hz] at h1
  exact h1

/-- **The curvature** of a Riemannian metric on a manifold. -/
theorem curvature_eq
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M))
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) (x : M) :
    Riemannian.curvature (chartMetric g x) (chartAt (EuclideanSpace ℝ (Fin n)) x x)
        (X x) (Y x) (Z x) =
      leviCivita g (fun y => leviCivita g Z y (Y y)) x (X x) -
        leviCivita g (fun y => leviCivita g Z y (X y)) x (Y x) -
          leviCivita g Z x (VectorField.mlieBracket (𝓡 n) X Y x) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he
  have hz : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hs : ∀ X : (x : M) → TangentSpace (𝓡 n) x, chartField X x (e x) = X x := fun X =>
    chartField_self X x
  have h1 := (isMetricOn_chartMetric g x).curvature_eq_commutator hz
    (contDiffAt_chartField (mem_chart_source _ x) (hX x))
    (contDiffAt_chartField (mem_chart_source _ x) (hY x))
    (contDiffAt_chartField (mem_chart_source _ x) (hZ x))
  rw [hs, hs, hs] at h1
  refine h1.trans ?_
  have h2 : ∀ (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (W : (x : M) → TangentSpace (𝓡 n) x),
      Riemannian.covField (chartMetric g x) a (chartField W x) (e x) =
        leviCivita g W x (a (e x)) := fun a W =>
    congrArg (fun w => _ + Riemannian.christoffel (chartMetric g x) (e x) (a (e x)) w) (hs W)
  have h3 : ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
      Riemannian.covField (chartMetric g x) (chartField X x)
        (Riemannian.covField (chartMetric g x) (chartField Y x) (chartField Z x)) (e x) =
      leviCivita g (fun y => leviCivita g Z y (Y y)) x (X x) := fun X Y => by
    have h4 : Riemannian.covField (chartMetric g x) (chartField Y x) (chartField Z x) =ᶠ[𝓝 (e x)]
        chartField (fun y => leviCivita g Z y (Y y)) x :=
      eventually_of_mem (e.open_target.mem_nhds hz) fun z hz => (chartField_leviCivita hZ x hz).symm
    rw [Riemannian.covField, h4.fderiv_eq, h4.self_of_nhds]
    exact (h2 _ _).trans (congrArg _ (hs X))
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (h3 X Y) (h3 Y X))
    ((h2 _ Z).trans (congrArg _ (mlieBracket_eq X Y x).symm))

end Manifold.leviCivita

end

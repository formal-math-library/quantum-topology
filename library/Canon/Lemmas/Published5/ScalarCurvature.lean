/-
The scalar curvature as a contraction of the Ricci tensor.
-/
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.Global.ChartFormula

/-!
# Scalar curvature as a trace

* `Published5.sum_inv_gram_mul_ricciTensor`: contracted with the inverse of the metric in the
  coordinate vectors of the tangent space, the Ricci tensor gives the scalar curvature.
* `Published5.scal_of_hasConstantCurvature`: constant curvature `κ` gives scalar curvature
  `n (n - 1) κ`.
* `Published5.scal_eq_of_chartMetric_eq`: the scalar curvature in smooth coordinates.
-/

open scoped Manifold ContDiff Topology
open Bundle
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

variable (g) in
/-- The contraction of the Ricci tensor with the inverse of the metric is the scalar curvature. -/
theorem sum_inv_gram_mul_ricciTensor (x : M) :
    let b : Fin n → TangentSpace (𝓡 n) x := fun i => EuclideanSpace.single i (1 : ℝ)
    ∑ i, ∑ j, (Matrix.of fun i j => g.inner x (b i) (b j))⁻¹ i j * ricciTensor g x (b i) (b j) =
      Global.scal g x := by
  have h : Coord.gram (Global.chartG g x) (Global.chartPt x) = Matrix.of fun i j =>
      g.inner x (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) := by
    ext i j
    exact congrArg (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      B (Coord.vec i) (Coord.vec j)) (LocalModels.chartMetric_chartAt g.inner x)
  rw [Global.scal, Coord.scal]
  simp only [Coord.ginv, h]
  rfl

/-- A metric of constant sectional curvature `κ` has scalar curvature `n (n - 1) κ`. -/
theorem scal_of_hasConstantCurvature {κ : ℝ} (h : HasConstantCurvature g κ) (x : M) :
    Global.scal g x = n * (n - 1) * κ := by
  have hm := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hric (i j : Fin n) : Coord.ric (Global.chartG g x) i j (Global.chartPt x) =
      (n - 1) * κ * Global.chartG g x (Global.chartPt x) (Coord.vec j) (Coord.vec i) :=
    (hm.ricci_eq hy (h.at_chartAt x) _ _).trans (congrArg _ (hm.symm _ _ _))
  calc _ = ∑ i : Fin n, (n - 1) * κ := Finset.sum_congr rfl fun i _ => by
        have := hm.sum_inv_mul hy i i
        rw [if_pos rfl] at this
        simp only [hric, mul_left_comm _ ((n - 1) * κ), ← Finset.mul_sum]
        exact (congrArg _ this).trans (mul_one _)
    _ = n * (n - 1) * κ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

variable (g) in
/-- The scalar curvature may be computed in smooth coordinates in which the metric is known near the
point. -/
theorem scal_eq_of_chartMetric_eq {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {x : M} (hx : x ∈ e.source)
    {m : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hm : IsMetricOn m U) (hxU : e x ∈ U)
    (h : Set.EqOn (chartMetric g.inner e) m U) : Global.scal g x = Coord.scal m (e x) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x with hc
  have hy : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
  have hcs {z} (hz : z ∈ c.target) : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      (c.open_target.mem_nhds hz)
  have hτ : ContDiffAt ℝ ∞ (e ∘ c.symm) (c x) := contMDiffAt_iff_contDiffAt.1 <|
    (contMDiffAt_of_mem_maximalAtlas he (hl.symm ▸ hx)).comp _ (hcs hy)
  have h0 : (e ∘ c.symm) (c x) = e x := congrArg e hl
  refine (Coord.scal_pullback (isMetricOn_chartMetric g (chart_mem_atlas _ x)) hm hy (h0.symm ▸ hxU)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) ?_).trans (congrArg _ h0)
  filter_upwards [c.open_target.mem_nhds hy, (c.symm.continuousAt hy).preimage_mem_nhds
    (e.open_source.mem_nhds (hl.symm ▸ hx)), hτ.continuousAt.preimage_mem_nhds
      (hm.isOpen.mem_nhds (h0.symm ▸ hxU))] with z hz hze hzU u v
  have hd : fderiv ℝ (e ∘ c.symm) z =
      (mfderiv (𝓡 n) (𝓡 n) e (c.symm z)).comp (mfderiv (𝓡 n) (𝓡 n) c.symm z) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z ((contMDiffAt_of_mem_maximalAtlas he hze).mdifferentiableAt (by simp))
      ((hcs hz).mdifferentiableAt (by simp))
  have hG (p : M) (hp : p = c.symm z) (a b : EuclideanSpace ℝ (Fin n)) :
      g.inner p a b = g.inner (c.symm z) a b := by
    subst hp
    rfl
  have hmd : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have key (a : EuclideanSpace ℝ (Fin n)) : mfderiv (𝓡 n) (𝓡 n) e.symm (e (c.symm z))
      (mfderiv (𝓡 n) (𝓡 n) e (c.symm z) a) = a :=
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a)
      (hmd.symm_comp_deriv hze)
  rw [hd, ← h hzU]
  refine Eq.trans ?_ (hG _ (e.left_inv hze) _ _).symm
  exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) => g.inner (c.symm z) a b) (key _).symm
    (key _).symm

end Published5

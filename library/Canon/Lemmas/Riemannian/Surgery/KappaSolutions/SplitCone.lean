/-
A three-manifold split by a potential, of constant scalar curvature, is conformal to a flat cone.
-/
import Canon.Lemmas.Riemannian.Coordinate.Transform
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeShell
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.ProductBoxes
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Potential
import Canon.Lemmas.Riemannian.Surgery.Metric.ConformalChange

/-!
# The cone of a split metric

Let `φ` have vanishing Hessian and unit gradient for a metric `g` of a three-manifold whose scalar
curvature is the constant `2 k²`, `k > 0`.  Then `k² e^{2kφ} g` is flat and `f = e^{2kφ} / 2` has
the Hessian of a flat cone: the round cylinder in logarithmic polar coordinates.

* `Riemannian.IsMetricOn.curvature_splitCone`, `Riemannian.IsMetricOn.hess_splitCone`: the two
  statements in coordinates.
* `Riemannian.exists_conformalMetric`: the metric `e^{2ψ} g` on a manifold.
* `Riemannian.exists_isFlatCone`: the cone.
-/

open Bundle Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {a : Space 3 → ℝ}
  {k : ℝ} {y : Space 3}

/-- The differential of `y ↦ k a y + c`. -/
theorem fderiv_mul_add {c : ℝ} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hy : y ∈ U) :
    fderiv ℝ (fun z => k * a z + c) y = k • fderiv ℝ a y :=
  ((((ha.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_mul
    k).add_const c).fderiv

/-- Where `a` has vanishing Hessian so has `k a + c`. -/
theorem hessian_mul_add {c : ℝ} (hg : IsMetricOn g U) (ha : ContDiffOn ℝ ∞ a U)
    (hh : ∀ y ∈ U, ∀ u v, fderiv ℝ (fderiv ℝ a) y u v = fderiv ℝ a y (christoffel g y u v))
    (hy : y ∈ U) (u v : Space 3) :
    ConformalChange.hessian g (fun z => k * a z + c) y u v = 0 := by
  have h2 : HasFDerivAt (fun z => k • fderiv ℝ a z) (k • fderiv ℝ (fderiv ℝ a) y) y :=
    ((((ha.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt).const_smul k
  have hd := (h2.congr_of_eventuallyEq (eventually_of_mem (hg.isOpen.mem_nhds hy)
    fun z hz => fderiv_mul_add (c := c) (k := k) hg.isOpen ha hz)).fderiv
  rw [ConformalChange.hessian, hd, fderiv_mul_add hg.isOpen ha hy]
  simp only [smul_apply, smul_eq_mul, hh y hy, sub_self]

/-- **The cone of a split metric is flat.** -/
theorem IsMetricOn.curvature_splitCone (hg : IsMetricOn g U) (ha : ContDiffOn ℝ ∞ a U)
    (hh : ∀ y ∈ U, ∀ u v, fderiv ℝ (fderiv ℝ a) y u v = fderiv ℝ a y (christoffel g y u v))
    {T : Space 3} (hy : y ∈ U) (hTT : g y T T = 1) (hT : ∀ v, g y T v = fderiv ℝ a y v)
    (hR : Coord.scal g y = 2 * k ^ 2) (u v w : Space 3) :
    curvature (ConformalChange.metric g fun z => k * a z + Real.log k) y u v w = 0 := by
  set ψ : Space 3 → ℝ := fun z => k * a z + Real.log k
  have hψ : ContDiffOn ℝ ∞ ψ U := (contDiffOn_const.mul ha).add contDiffOn_const
  have hdψ : ∀ v, fderiv ℝ ψ y v = k * g y T v := fun v => by
    rw [fderiv_mul_add hg.isOpen ha hy, smul_apply, smul_eq_mul, hT]
  have hgrad : ConformalChange.grad g ψ y = k • T := by
    have h1 : fderiv ℝ ψ y = g y (k • T) := ContinuousLinearMap.ext fun v => by
      rw [hdψ, map_smul, smul_apply, smul_eq_mul]
    rw [ConformalChange.grad, h1, (hg.isInvertible hy).inverse_apply_self]
  obtain ⟨b, hb⟩ := hg.exists_orthogonal_basis y
  have h3 := fun p q r s => ThreeDim.curvature_eq_ricci hg hy b hb p q r s
  simp only [← hg.scal_eq_sum hy b hb, hR] at h3
  have hnull : ∀ p q r, g y (curvature g y p q r) T = 0 := fun p q r => by
    rw [hg.symm y, hT]
    exact fderiv_curvature_eq_zero hg ha (κ := 0) (fun z hz u v => by rw [hh z hz]; ring) hy p q r
  have hricT := fun v => hg.ricci_gradient_eq_zero hy ha hh hT v
  have hric : ∀ p q, ricci g y p q = k ^ 2 * (g y p q - g y T p * g y T q) := fun p q => by
    have := h3 T p q T
    rw [hnull, (hricT T).1, (hricT q).1, (hricT p).2, hTT, hg.symm y p T] at this
    linarith
  have hten : ∀ p q, ConformalChange.tensor g ψ y p q =
      k ^ 2 * (g y p q / 2 - g y T p * g y T q) := fun p q => by
    rw [ConformalChange.tensor, hessian_mul_add hg ha hh hy, hgrad, hdψ, hdψ, hdψ, map_smul,
      smul_eq_mul, hTT]
    ring
  set X := curvature (ConformalChange.metric g ψ) y u v w with hX
  have h0 : ∀ z, g y X z = 0 := fun z => by
    rw [hX, ConformalChange.curvature_metric hg hψ hy]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      ConformalChange.apply_raised hg hψ hy, hten, h3, hric]
    ring
  by_contra hne
  exact (hg.pos y hy _ hne).ne' (h0 _)

/-- **The function of the cone of a split metric.** -/
theorem IsMetricOn.hess_splitCone (hg : IsMetricOn g U) (ha : ContDiffOn ℝ ∞ a U) (hk : 0 < k)
    (hh : ∀ y ∈ U, ∀ u v, fderiv ℝ (fderiv ℝ a) y u v = fderiv ℝ a y (christoffel g y u v))
    {T : Space 3} (hy : y ∈ U) (hTT : g y T T = 1) (hT : ∀ v, g y T v = fderiv ℝ a y v) :
    (∀ i j, Coord.hess (ConformalChange.metric g fun z => k * a z + Real.log k)
        (fun z => Real.exp (2 * (k * a z)) / 2) i j y =
        Coord.gram (ConformalChange.metric g fun z => k * a z + Real.log k) y i j) ∧
      Coord.gradInner (ConformalChange.metric g fun z => k * a z + Real.log k)
          (fun z => Real.exp (2 * (k * a z)) / 2) (fun z => Real.exp (2 * (k * a z)) / 2) y =
        2 * (Real.exp (2 * (k * a y)) / 2) := by
  set ψ : Space 3 → ℝ := fun z => k * a z + Real.log k
  set G := ConformalChange.metric g ψ
  set f : Space 3 → ℝ := fun z => Real.exp (2 * (k * a z)) / 2
  have hψ : ContDiffOn ℝ ∞ ψ U := (contDiffOn_const.mul ha).add contDiffOn_const
  have hG : IsMetricOn G U := ConformalChange.isMetricOn hg hψ
  have hdψ : ∀ v, fderiv ℝ ψ y v = k * g y T v := fun v => by
    rw [fderiv_mul_add hg.isOpen ha hy, smul_apply, smul_eq_mul, hT]
  have hgrad : ConformalChange.grad g ψ y = k • T := by
    have h1 : fderiv ℝ ψ y = g y (k • T) := ContinuousLinearMap.ext fun v => by
      rw [hdψ, map_smul, smul_apply, smul_eq_mul]
    rw [ConformalChange.grad, h1, (hg.isInvertible hy).inverse_apply_self]
  have hexp : Real.exp (2 * ψ y) = k ^ 2 * Real.exp (2 * (k * a y)) := by
    rw [show 2 * ψ y = 2 * (k * a y) + (Real.log k + Real.log k) by simp only [ψ]; ring,
      Real.exp_add, Real.exp_add, Real.exp_log hk]
    ring
  have hd : ∀ z ∈ U, HasFDerivAt f ((k * Real.exp (2 * (k * a z))) • fderiv ℝ a z) z :=
    fun z hz => by
    have h := ((((ha.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.const_mul k).const_mul 2).exp.mul_const ((2 : ℝ)⁻¹)
    refine HasFDerivAt.congr_fderiv (by simpa only [f, div_eq_mul_inv] using h) ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hdy : ∀ v, fderiv ℝ f y v = k * Real.exp (2 * (k * a y)) * g y T v := fun v => by
    rw [(hd y hy).fderiv, smul_apply, smul_eq_mul, hT]
  have hf : ContDiffOn ℝ ∞ f U :=
    ((contDiffOn_const.mul (contDiffOn_const.mul ha)).exp).div_const 2
  have h2 : ∀ u v, fderiv ℝ (fderiv ℝ f) y u v = k * Real.exp (2 * (k * a y)) *
      (2 * k * (g y T u * g y T v) + g y T (christoffel g y u v)) := fun u v => by
    have hc : HasFDerivAt (fun z => k * Real.exp (2 * (k * a z)))
        (k • Real.exp (2 * (k * a y)) • (2 : ℝ) • k • fderiv ℝ a y) y :=
      (((((ha.contDiffAt (hg.isOpen.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.const_mul k).const_mul 2).exp).const_mul k
    have ha2 : HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) y) y :=
      (((ha.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    rw [((hc.smul ha2).congr_of_eventuallyEq (eventually_of_mem (hg.isOpen.mem_nhds hy)
      fun z hz => (hd z hz).fderiv)).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hh y hy,
      ← hT]
    ring
  have hsharp : FlatCone.sharp G f y = k⁻¹ • T := by
    have h1 : fderiv ℝ f y = G y (k⁻¹ • T) := ContinuousLinearMap.ext fun v => by
      rw [hdy, map_smul]
      simp only [G, ConformalChange.metric, smul_apply, smul_eq_mul, hexp]
      field_simp
    rw [FlatCone.sharp, h1, (hG.isInvertible hy).inverse_apply_self]
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Coord.hess_eq ((hf.contDiffAt (hg.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)),
      h2,
      ConformalChange.christoffel_metric hg hψ hy, hgrad, hdy]
    simp only [Coord.gram, Matrix.of_apply, G, ConformalChange.metric, smul_apply, smul_eq_mul,
      hexp, hdψ, map_add, map_sub, map_smul, hTT]
    ring
  · rw [← FlatCone.sharp_apply hG hy, hsharp, map_smul, smul_eq_mul, hdy, hTT]
    field_simp

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **A conformal change on a manifold.** -/
theorem exists_conformalMetric
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {ψ : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x),
      (∀ x v w, g'.inner x v w = Real.exp (2 * ψ x) * g.inner x v w) ∧
      ∀ e : OpenPartialHomeomorph M (Space n),
        chartMetric g'.inner e = ConformalChange.metric (chartMetric g.inner e) (ψ ∘ e.symm) := by
  refine ⟨{
    inner := fun x => Real.exp (2 * ψ x) • g.inner x
    symm := fun x v w => congrArg (Real.exp (2 * ψ x) * ·) (g.symm x v w)
    pos := fun x v hv => mul_pos (Real.exp_pos _) (g.pos x v hv)
    isVonNBounded := fun x => LocalModels.isVonNBounded_setOf_lt_one
      (E := EuclideanSpace ℝ (Fin n)) (Real.exp (2 * ψ x) • g.inner x)
      fun v hv => mul_pos (Real.exp_pos _) (g.pos x v hv)
    contMDiff := fun x => ContMDiffAt.smul_section
      ((Real.contDiff_exp.contDiffAt.contMDiffAt).comp x
        (contMDiffAt_const.mul (hψ x))) (g.contMDiff x) },
    fun x v w => rfl, fun e => ?_⟩
  exact funext fun y => ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => rfl

/-- **The cone of a split metric.** A metric of constant scalar curvature `2 k²` on a three-manifold
with a potential is conformal to a flat cone. -/
theorem exists_isFlatCone {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hp : ∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target,
      IsPotentialIn (chartMetric g.inner e) (φ ∘ e.symm) y)
    {k : ℝ} (hk : 0 < k) (hR : ∀ x, Global.scal g x = 2 * k ^ 2) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x),
      (∀ x v w, g'.inner x v w = k ^ 2 * Real.exp (2 * (k * φ x)) * g.inner x v w) ∧
      FlatCone.IsFlatCone g' fun x => Real.exp (2 * (k * φ x)) / 2 := by
  obtain ⟨g', h1, h2⟩ := exists_conformalMetric g (ψ := fun x => k * φ x + Real.log k)
    ((contMDiff_const.mul hφ).add contMDiff_const)
  have hsm : ∀ e ∈ atlas (Space 3) M, ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target := fun e he =>
    contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))
  refine ⟨g', fun x v w => ?_, ⟨?_, fun e he y hy u v w => ?_, fun e he y hy i j => ?_,
    fun e he y hy => ?_⟩⟩
  · rw [h1, show 2 * (k * φ x + Real.log k) = 2 * (k * φ x) + (Real.log k + Real.log k) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hk]
    ring
  · exact (Real.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul (contMDiff_const.mul hφ))).div_const 2
  · obtain ⟨-, T, hTT, hT⟩ := hp e he y hy
    rw [h2]
    refine (isMetricOn_chartMetric g he).curvature_splitCone (hsm e he)
      (fun z hz => (hp e he z hz).1) hy hTT hT ?_ u v w
    rw [← hR (e.symm y), Global.scal_eq g he (e.map_target hy), e.right_inv hy]
  · obtain ⟨-, T, hTT, hT⟩ := hp e he y hy
    rw [h2]
    exact ((isMetricOn_chartMetric g he).hess_splitCone (hsm e he) hk
      (fun z hz => (hp e he z hz).1) hy hTT hT).1 i j
  · obtain ⟨-, T, hTT, hT⟩ := hp e he y hy
    rw [h2]
    exact ((isMetricOn_chartMetric g he).hess_splitCone (hsm e he) hk
      (fun z hz => (hp e he z hz).1) hy hTT hT).2

end Riemannian

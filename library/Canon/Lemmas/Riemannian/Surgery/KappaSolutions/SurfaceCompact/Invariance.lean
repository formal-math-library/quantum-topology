/-
The functionals of the entropy of surfaces under isometries and scaling.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceCompact.Evolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSoliton
import Canon.Riemannian.Isometry

/-!
# The entropy functionals under isometries and scaling

* `Riemannian.Global.scal_comp_of_isIsometry`, `lap_comp_of_isIsometry`,
  `gradInner_comp_of_isIsometry`, `integral_comp_of_isIsometry`: isometries preserve `R`, `Δ`,
  the inner product of differentials and integrals.
* `Riemannian.Global.surfaceHarnack_hessDefect_scaleMetric`: for `c g` these are divided by `c` and
  `c²`.
* `Riemannian.Global.surfaceFunctionals_of_isIsometry`: the area, `∫ R`, `∫ R log R`, `∫ R Q`,
  `∫ R Q²` and `∫ R E` of a surface isometric to a scaled one.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {c : ℝ}

/-- A multiple of a metric has the same Hessians. -/
theorem hess_smul (hc : 0 < c) (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) (i j : Fin n) :
    hess (fun w => c • g w) f i j y = hess g f i j y := by
  simp only [hess, cov1, gamma_smul hc hg hy]

/-- The Laplacian of a multiple of a metric. -/
theorem lap_smul (hc : 0 < c) (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) :
    lap (fun w => c • g w) f y = c⁻¹ * lap g f y := by
  simp only [lap, ginv_smul hc hg hy, hess_smul hc hg hy, Finset.mul_sum, mul_assoc]

/-- The inner product of two tensors for a multiple of a metric. -/
theorem tensorInner_smul (hc : 0 < c) (hg : IsMetricOn g U) (hy : y ∈ U)
    (S T : Fin n → Fin n → Space n → ℝ) :
    tensorInner (fun w => c • g w) S T y = c⁻¹ ^ 2 * tensorInner g S T y := by
  simp only [tensorInner, ginv_smul hc hg hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The Hessian does not see additive constants. -/
theorem hess_add_const (f : Space n → ℝ) (a : ℝ) (i j : Fin n) :
    hess g (fun z => f z + a) i j = hess g f i j := by
  have h : ∀ k, pd k (fun z => f z + a) = pd k f := fun k =>
    funext fun z => by rw [pd, pd, fderiv_add_const]
  funext z
  simp only [hess, cov1, h]

end Coord

namespace Global

section Isometry

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hΦ : IsIsometry g h Φ)
include hΦ

/-- Isometries preserve the scalar curvature. -/
theorem scal_comp_of_isIsometry : scal g = scal h ∘ Φ := funext fun x =>
  scal_comp_eq (Φ := Φ.toHomeomorph.toOpenPartialHomeomorph) Φ.contMDiff.contMDiffOn
    (fun z _ v w => hΦ z v w) (mem_univ x)

variable {a b : N → ℝ} (ha : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ b)
include ha

/-- Isometries preserve the Laplacian. -/
theorem lap_comp_of_isIsometry : lap g (a ∘ Φ) = lap h a ∘ Φ := funext fun x => by
  obtain ⟨h1, h2, h3⟩ := localIsometry_chart_data
    (Φ := Φ.toHomeomorph.toOpenPartialHomeomorph) (g := g) (h := h) Φ.contMDiff.contMDiffOn
    (fun z _ v w => hΦ z v w) (mem_univ x)
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hev : (a ∘ Φ) ∘ c.symm =ᶠ[𝓝 (chartPt x)] (a ∘ c'.symm) ∘ (c' ∘ Φ ∘ c.symm) := by
    have hc : ContinuousAt (Φ ∘ c.symm) (chartPt x) :=
      Φ.continuous.continuousAt.comp (c.symm.continuousAt hy)
    filter_upwards [hc.preimage_mem_nhds (c'.open_source.mem_nhds
      (by rw [Function.comp_apply, hl]; exact mem_chart_source _ _))] with z hz
    exact (congrArg _ (c'.left_inv hz)).symm
  have h1' : (c' ∘ Φ ∘ c.symm) (chartPt x) = chartPt (Φ x) := h1
  have e := Coord.lap_pullback (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    (isMetricOn_chartMetric h (chart_mem_atlas _ (Φ x))) hy
    (τ := c' ∘ Φ ∘ c.symm) (by rw [h1']; exact c'.map_source (mem_chart_source _ _))
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
    (by rw [h1']; exact (contDiffOn_comp_symm (chart_mem_atlas _ (Φ x)) ha).contDiffAt
          (c'.open_target.mem_nhds (c'.map_source (mem_chart_source _ _))) |>.of_le
          (WithTop.coe_le_coe.2 le_top)) hev
  exact e.trans (congrArg _ h1')

include hb

/-- Isometries preserve the inner products of differentials. -/
theorem gradInner_comp_of_isIsometry : gradInner g (a ∘ Φ) (b ∘ Φ) = gradInner h a b ∘ Φ :=
  funext fun x => by
  obtain ⟨h1, h2, h3⟩ := localIsometry_chart_data
    (Φ := Φ.toHomeomorph.toOpenPartialHomeomorph) (g := g) (h := h) Φ.contMDiff.contMDiffOn
    (fun z _ v w => hΦ z v w) (mem_univ x)
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hc : ContinuousAt (Φ ∘ c.symm) (chartPt x) :=
    Φ.continuous.continuousAt.comp (c.symm.continuousAt hy)
  have hev : ∀ u : N → ℝ,
      (u ∘ Φ) ∘ c.symm =ᶠ[𝓝 (chartPt x)] (u ∘ c'.symm) ∘ (c' ∘ Φ ∘ c.symm) := fun u => by
    filter_upwards [hc.preimage_mem_nhds (c'.open_source.mem_nhds
      (by rw [Function.comp_apply, hl]; exact mem_chart_source _ _))] with z hz
    exact (congrArg _ (c'.left_inv hz)).symm
  have h1' : (c' ∘ Φ ∘ c.symm) (chartPt x) = chartPt (Φ x) := h1
  have hd : ∀ u : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
      DifferentiableAt ℝ (u ∘ c'.symm) ((c' ∘ Φ ∘ c.symm) (chartPt x)) := fun u hu => by
    rw [h1']
    exact Coord.differentiableAt_of_contDiffOn c'.open_target
      (contDiffOn_comp_symm (chart_mem_atlas _ (Φ x)) hu) (c'.map_source (mem_chart_source _ _))
  have e := Coord.gradInner_pullback (isMetricOn_chartMetric g (chart_mem_atlas _ x)) hy
    (h2.differentiableAt (by simp)) h3 (hd a ha) (hd b hb) (hev a) (hev b)
  exact e.trans (congrArg _ h1')

end Isometry

section IsometryIntegral

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}

/-- Isometries preserve integrals of continuous functions. -/
theorem integral_comp_of_isIsometry (hΦ : IsIsometry g h Φ) {F : N → ℝ} (hF : Continuous F) :
    ∫ x, F (Φ x) ∂(Riemannian.volumeMeasure g) = ∫ y, F y ∂(Riemannian.volumeMeasure h) := by
  have e := setIntegral_target_eq (Φ := Φ.toHomeomorph.toOpenPartialHomeomorph) (g := g) (h := h)
    Φ.contMDiff.contMDiffOn (fun z _ v w => hΦ z v w) (F := F ∘ Φ) (hF.comp Φ.continuous)
  simp only [Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_target, setIntegral_univ, Function.comp_apply] at e
  rw [← e]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg F (Φ.apply_symm_apply y))

end IsometryIntegral

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N]
  {h : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : N => TangentSpace (𝓡 2) x)}
  {Φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N}

/-- Isometries preserve Hamilton's Harnack quantity and the defect of the Hessian. -/
theorem surfaceHarnack_hessDefect_comp (hΦ : IsIsometry g h Φ) (hpos : ∀ y, 0 < scal h y) :
    surfaceHarnack g = surfaceHarnack h ∘ Φ ∧ hessDefect g = hessDefect h ∘ Φ := by
  have hL := contMDiff_log_scal hpos
  have eR := scal_comp_of_isIsometry hΦ
  have eL : Real.log ∘ scal g = (Real.log ∘ scal h) ∘ Φ := by rw [eR]; rfl
  have eΔ := lap_comp_of_isIsometry hΦ hL
  have eP := gradInner_comp_of_isIsometry hΦ hL hL
  constructor <;> funext x
  · rw [surfaceHarnack, eL, eΔ, eR]
    rfl
  · rw [hessDefect, eL, eP, eΔ, lap_comp_of_isIsometry hΦ (contMDiff_gradInner h hL hL),
      gradInner_comp_of_isIsometry hΦ hL (contMDiff_lap h hL), eR]
    rfl

variable {c : ℝ}

/-- The logarithm of the scalar curvature of `c g` in a chart. -/
theorem log_scal_chartMetric_scaleMetric (hc : 0 < c) (hpos : ∀ x, 0 < scal g x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ e.target) :
    Real.log (Coord.scal (chartMetric (scaleMetric g c).inner e) y) =
      Real.log (Coord.scal (chartMetric g.inner e) y) + -Real.log c := by
  have h := hpos (e.symm y)
  rw [scal_eq g he (e.map_target hy), e.right_inv hy] at h
  rw [show chartMetric (scaleMetric g c).inner e = fun w => c • chartMetric g.inner e w from
    funext (chartMetric_scaleMetric hc e),
    (isMetricOn_chartMetric g he).scal_const_smul hy hc,
    Real.log_mul (inv_ne_zero hc.ne') h.ne', Real.log_inv]
  ring

/-- Hamilton's Harnack quantity and the defect of the Hessian of `c g` are those of `g` divided by
`c` and `c²`. -/
theorem surfaceHarnack_hessDefect_scaleMetric (hc : 0 < c) (hpos : ∀ x, 0 < scal g x) (x : M) :
    surfaceHarnack (scaleMetric g c) x = c⁻¹ * surfaceHarnack g x ∧
      hessDefect (scaleMetric g c) x = c⁻¹ ^ 2 * hessDefect g x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hy : chartPt x ∈ e.target := chartPt_mem x
  have hx : e.symm (chartPt x) = x := e.left_inv (mem_chart_source _ x)
  have hm : IsMetricOn (chartMetric g.inner e) e.target := isMetricOn_chartMetric g he
  have hpos' : ∀ z, 0 < scal (scaleMetric g c) z := fun z => by
    rw [scal_scaleMetric hc]; exact mul_pos (inv_pos.2 hc) (hpos z)
  have hev : Real.log ∘ Coord.scal (chartMetric (scaleMetric g c).inner e) =ᶠ[𝓝 (chartPt x)]
      fun z => (Real.log ∘ Coord.scal (chartMetric g.inner e)) z + -Real.log c :=
    (e.open_target.eventually_mem hy).mono fun z hz =>
      log_scal_chartMetric_scaleMetric hc hpos he hz
  have hhess : ∀ i j, Coord.hess (chartMetric (scaleMetric g c).inner e)
      (Real.log ∘ Coord.scal (chartMetric (scaleMetric g c).inner e)) i j (chartPt x) =
      Coord.hess (chartMetric g.inner e) (Real.log ∘ Coord.scal (chartMetric g.inner e)) i j
        (chartPt x) := fun i j => by
    rw [show chartMetric (scaleMetric g c).inner e = fun w => c • chartMetric g.inner e w from
      funext (chartMetric_scaleMetric hc e)] at hev ⊢
    rw [Coord.hess_congr_of_eventuallyEq hev, Coord.hess_add_const, Coord.hess_smul hc hm hy]
  have hlap : Coord.lap (chartMetric (scaleMetric g c).inner e)
      (Real.log ∘ Coord.scal (chartMetric (scaleMetric g c).inner e)) (chartPt x) =
      c⁻¹ * Coord.lap (chartMetric g.inner e) (Real.log ∘ Coord.scal (chartMetric g.inner e))
        (chartPt x) := by
    simp only [Coord.lap, hhess]
    rw [show chartMetric (scaleMetric g c).inner e = fun w => c • chartMetric g.inner e w from
      funext (chartMetric_scaleMetric hc e)]
    simp only [Coord.ginv_smul hc hm hy, Finset.mul_sum, mul_assoc]
  have hQ := surfaceHarnack_symm hpos he hy
  have hQ' := surfaceHarnack_symm hpos' he hy
  have hE := hessDefect_eq hpos he hy
  have hE' := hessDefect_eq hpos' he hy
  rw [hx] at hQ hQ' hE hE'
  constructor
  · rw [hQ', hQ, Coord.harnackQuantity, Coord.harnackQuantity, hlap]
    have hs : Coord.scal (chartMetric (scaleMetric g c).inner e) (chartPt x) =
        c⁻¹ * Coord.scal (chartMetric g.inner e) (chartPt x) := by
      rw [show chartMetric (scaleMetric g c).inner e = fun w => c • chartMetric g.inner e w from
        funext (chartMetric_scaleMetric hc e)]
      exact hm.scal_const_smul hy hc
    rw [hs]
    ring
  · rw [hE', hE, hlap]
    have ht : ∀ S T : Fin 2 → Fin 2 → Coord.Space 2 → ℝ,
        Coord.tensorInner (chartMetric (scaleMetric g c).inner e) S T (chartPt x) =
          c⁻¹ ^ 2 * Coord.tensorInner (chartMetric g.inner e) S T (chartPt x) := fun S T => by
      rw [show chartMetric (scaleMetric g c).inner e = fun w => c • chartMetric g.inner e w from
        funext (chartMetric_scaleMetric hc e)]
      exact Coord.tensorInner_smul hc hm hy S T
    rw [ht]
    simp only [Coord.tensorInner, hhess]
    ring

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

/-- The functionals of the entropy of a surface isometric to `c g`. -/
theorem surfaceFunctionals_of_isIsometry {gN : ContMDiffRiemannianMetric (𝓡 2) ∞
      (EuclideanSpace ℝ (Fin 2)) (fun x : N => TangentSpace (𝓡 2) x)}
    {Ψ : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ M} (hc : 0 < c) (hΨ : IsIsometry gN (scaleMetric g c) Ψ)
    (hpos : ∀ x, 0 < scal g x) :
    (Riemannian.volumeMeasure gN).real univ = c * (Riemannian.volumeMeasure g).real univ ∧
      ∫ y, scal gN y ∂(Riemannian.volumeMeasure gN) =
        ∫ x, scal g x ∂(Riemannian.volumeMeasure g) ∧
      ∫ y, scal gN y * Real.log (scal gN y) ∂(Riemannian.volumeMeasure gN) =
        (∫ x, scal g x * Real.log (scal g x) ∂(Riemannian.volumeMeasure g)) -
          (∫ x, scal g x ∂(Riemannian.volumeMeasure g)) * Real.log c ∧
      ∫ y, scal gN y * surfaceHarnack gN y ∂(Riemannian.volumeMeasure gN) =
        c⁻¹ * ∫ x, scal g x * surfaceHarnack g x ∂(Riemannian.volumeMeasure g) ∧
      ∫ y, scal gN y * surfaceHarnack gN y ^ 2 ∂(Riemannian.volumeMeasure gN) =
        c⁻¹ ^ 2 * ∫ x, scal g x * surfaceHarnack g x ^ 2 ∂(Riemannian.volumeMeasure g) ∧
      ∫ y, scal gN y * hessDefect gN y ∂(Riemannian.volumeMeasure gN) =
        c⁻¹ ^ 2 * ∫ x, scal g x * hessDefect g x ∂(Riemannian.volumeMeasure g) := by
  have := isFiniteMeasure_volumeMeasure g
  have := isFiniteMeasure_volumeMeasure gN
  have hpos' : ∀ x, 0 < scal (scaleMetric g c) x := fun x => by
    rw [scal_scaleMetric hc]; exact mul_pos (inv_pos.2 hc) (hpos x)
  obtain ⟨eQ, eE⟩ := surfaceHarnack_hessDefect_comp hΨ hpos'
  have eR := scal_comp_of_isIsometry hΨ
  have hR := (contMDiff_scal g).continuous
  have hR' := (contMDiff_scal (scaleMetric g c)).continuous
  have hQ' := (contMDiff_surfaceHarnack hpos').continuous
  have hcn : c ^ (((2 : ℕ) : ℝ) / 2) = c := by norm_num
  have key : ∀ {F : M → ℝ}, Continuous F →
      ∫ y, F (Ψ y) ∂(Riemannian.volumeMeasure gN) =
        c * ∫ x, F x ∂(Riemannian.volumeMeasure g) := fun hF => by
    rw [integral_comp_of_isIsometry hΨ hF, integral_scaleMetric g hc, hcn]
  simp only [eR, eQ, eE, Function.comp_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key (F := fun _ => (1 : ℝ)) continuous_const
  · rw [key hR']
    simp only [scal_scaleMetric hc, integral_const_mul]
    field_simp
  · rw [key (F := fun x => scal (scaleMetric g c) x * Real.log (scal (scaleMetric g c) x))
      (hR'.mul (hR'.log fun x => (hpos' x).ne')), ← integral_mul_const,
      ← integral_sub (integrable_of_continuous g (f := fun x => scal g x * Real.log (scal g x))
        (hR.mul (hR.log fun x => (hpos x).ne')))
        ((integrable_of_continuous g hR).mul_const _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [scal_scaleMetric hc, Real.log_mul (inv_ne_zero hc.ne') (hpos x).ne', Real.log_inv]
    field_simp
    ring
  · rw [key (F := fun x => scal (scaleMetric g c) x * surfaceHarnack (scaleMetric g c) x)
      (hR'.mul hQ'), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [scal_scaleMetric hc, (surfaceHarnack_hessDefect_scaleMetric hc hpos x).1]
    field_simp
  · rw [key (F := fun x => scal (scaleMetric g c) x * surfaceHarnack (scaleMetric g c) x ^ 2)
      (hR'.mul (hQ'.pow 2)), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [scal_scaleMetric hc, (surfaceHarnack_hessDefect_scaleMetric hc hpos x).1]
    field_simp
  · rw [key (F := fun x => scal (scaleMetric g c) x * hessDefect (scaleMetric g c) x)
      (hR'.mul (contMDiff_hessDefect hpos').continuous), ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [scal_scaleMetric hc, (surfaceHarnack_hessDefect_scaleMetric hc hpos x).2]
    field_simp

end Surface

end Global

end Riemannian

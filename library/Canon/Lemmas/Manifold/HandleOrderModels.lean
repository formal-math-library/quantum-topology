/-
Model pseudo-gradients with explicit flows on four-manifolds.
-/
import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.Manifold.Morse
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Interval.Set.Nat

/-!
# Model pseudo-gradients

A flow that is linear in charts covering a four-manifold has a velocity field which is a
pseudo-gradient of every function that is quadratic in the charts at finitely many rest points and
increases along all other orbits. There are three models: copies of `ℝ⁴` with diagonal quadratic
functions, the four-sphere dilated in stereographic coordinates, and the product of a circle and a
three-sphere dilated in each factor, with zeros of index zero, one, three and four.

## Main results

* `Manifold.HandleModels.isPseudoGradient_of_linearCharts`: the general construction;
* `Manifold.HandleModels.Pieces`: copies of `ℝ⁴`, with `piecesFun`, `piecesField`, `piecesFlow`;
* `Manifold.HandleModels.sphereFun`, `sphereField`, `sphereFlow`: the model on a sphere;
* `Manifold.HandleModels.S1S3`, `prodFun`, `prodField`, `prodFlow`: the model on `S¹ × S³`.
-/

open Filter Set Metric Export.Manifold Export.Manifold.DiagQuadratic
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace

noncomputable section

namespace Manifold.HandleModels

/-- The model space `ℝⁿ`. -/
abbrev En (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The model space `ℝ⁴`. -/
abbrev E4 : Type := En 4

/-- The unit sphere of `ℝⁿ⁺¹`. -/
abbrev Sn (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The unit sphere of `ℝ⁵`. -/
abbrev S4 : Type := Sn 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

/-! ### Linear flows in charts -/

/-- The flow `y ↦ (exp (2 wᵢ t) yᵢ)` of the gradient of `∑ wᵢ yᵢ²`. -/
def quadFlow {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (y : En n) : En n :=
  WithLp.toLp 2 fun i => Real.exp (2 * w i * t) * y i

@[simp] theorem quadFlow_zero {n : ℕ} (w : Fin n → ℝ) (y : En n) :
    quadFlow w 0 y = y := by
  ext i; simp [quadFlow]

theorem quadFlow_const {n : ℕ} (c t : ℝ) (y : En n) :
    quadFlow (fun _ => c) t y = Real.exp (2 * c * t) • y := by
  ext i; simp [quadFlow]

theorem hasDerivAt_quadFlow {n : ℕ} (w : Fin n → ℝ) (y : En n) (t : ℝ) :
    HasDerivAt (fun s => quadFlow w s y) (grad w (quadFlow w t y)) t := by
  have h : HasDerivAt (fun s i => Real.exp (2 * w i * s) * y i)
      (fun i => 2 * w i * (Real.exp (2 * w i * t) * y i)) t :=
    hasDerivAt_pi.2 fun i => by
      have h1 := (((hasDerivAt_id t).const_mul (2 * w i)).exp).mul_const (y i)
      refine h1.congr_deriv ?_
      rw [id_eq, mul_one]
      ring
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

/-- In the chart `e` the family `φ` is the linear flow with weights `w`. -/
def IsLinearIn (φ : ℝ → M → M) (e : OpenPartialHomeomorph M E4) (w : Fin 4 → ℝ) : Prop :=
  ∀ x ∈ e.source, ∀ t, φ t x ∈ e.source ∧ e (φ t x) = quadFlow w t (e x)

/-- The velocity field of a family of curves at time zero. -/
def velocity (φ : ℝ → M → M) (x : M) : TangentSpace (𝓡 4) x :=
  (show E4 from mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun t => φ t x) 0 (1 : ℝ))

/-- A curve through a point whose image in a chart is known gives the image of its velocity. -/
theorem mfderiv_chart_velocity [IsManifold (𝓡 4) ∞ M] {e : OpenPartialHomeomorph M E4}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {γ : ℝ → M} {x : M} {v : TangentSpace (𝓡 4) x}
    (hx : x ∈ e.source) (hγ0 : γ 0 = x)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v)) {c : ℝ → E4} {d : E4}
    (hc : HasDerivAt c d 0) (heq : e ∘ γ =ᶠ[𝓝 0] c) :
    (show E4 from mfderiv (𝓡 4) (𝓡 4) e x v) = d := by
  subst hγ0
  have hde : MDifferentiableAt (𝓡 4) (𝓡 4) e (γ 0) :=
    (contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)
  have h1 := hde.hasMFDerivAt.comp 0 hγ
  have h2 : HasDerivAt (e ∘ γ) d 0 := hc.congr_of_eventuallyEq heq
  have h3 : HasFDerivAt (e ∘ γ) (show ℝ →L[ℝ] E4 from
      (mfderiv (𝓡 4) (𝓡 4) e (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h4 := DFunLike.congr_fun (h3.unique h2.hasFDerivAt) (1 : ℝ)
  refine Eq.trans ?_ (h4.trans (by simp))
  exact congrArg (fun u => (show E4 from mfderiv (𝓡 4) (𝓡 4) e (γ 0) u)) (one_smul ℝ v).symm

/-- A field whose image in a chart is a smooth function of the coordinates is smooth there. -/
theorem contMDiffAt_field_of_chart [IsManifold (𝓡 4) ∞ M] {e : OpenPartialHomeomorph M E4}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {X : ∀ x : M, TangentSpace (𝓡 4) x}
    {g : E4 → E4} (hg : ContDiff ℝ ∞ g) {x : M} (hx : x ∈ e.source)
    (hX : ∀ y ∈ e.source, (show E4 from mfderiv (𝓡 4) (𝓡 4) e y (X y)) = g (e y)) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 4) M)) x := by
  have hd : e.MDifferentiable (𝓡 4) (𝓡 4) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hs : ContMDiffOn (𝓡 4).tangent (𝓡 4).tangent ∞
      (tangentMapWithin (𝓡 4) (𝓡 4) e.symm e.target) (Bundle.TotalSpace.proj ⁻¹' e.target) :=
    ContMDiffOn.contMDiffOn_tangentMapWithin (contMDiffOn_symm_of_mem_maximalAtlas he) (by simp)
      e.open_target.uniqueMDiffOn
  have hsec : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun z : E4 => (⟨z, g z⟩ : TangentBundle (𝓡 4) E4) :=
    fun z => contMDiffAt_vectorSpace_iff_contDiffAt.2 hg.contDiffAt
  have hsece := (hsec.contMDiffAt (x := e x)).comp x (contMDiffAt_of_mem_maximalAtlas he hx)
  have hmem : Bundle.TotalSpace.proj ⁻¹' e.target ∈
      𝓝 ((⟨e x, g (e x)⟩ : TangentBundle (𝓡 4) E4)) :=
    (e.open_target.preimage (FiberBundle.continuous_proj E4 (TangentSpace (𝓡 4)))).mem_nhds
      (e.map_source hx)
  refine ((hs.contMDiffAt hmem).comp x hsece).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  show (⟨y, X y⟩ : TangentBundle (𝓡 4) M) =
    tangentMapWithin (𝓡 4) (𝓡 4) e.symm e.target ⟨e y, g (e y)⟩
  rw [tangentMapWithin, mfderivWithin_of_isOpen e.open_target (e.map_source hy), ← hX y hy]
  refine Bundle.TotalSpace.ext (e.left_inv hy).symm (heq_of_eq ?_)
  exact (DFunLike.congr_fun (hd.symm_comp_deriv hy) (X y)).symm

/-- A flow that is linear in charts covering the manifold has orbits which are integral curves of
its velocity field, and the velocity is linear in the charts. -/
theorem velocity_of_linearCharts [IsManifold (𝓡 4) ∞ M] {φ : ℝ → M → M}
    (h0 : ∀ x, φ 0 x = x)
    (hlin : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, ∃ w,
      x ∈ e.source ∧ IsLinearIn φ e w) :
    (∀ x, IsMIntegralCurve (fun t => φ t x) (velocity φ)) ∧
      (ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        fun x => (⟨x, velocity φ x⟩ : TangentBundle (𝓡 4) M)) ∧
      ∀ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, ∀ w, IsLinearIn φ e w → ∀ x ∈ e.source,
        (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (velocity φ x)) = grad w (e x) := by
  have horb : ∀ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, ∀ w, IsLinearIn φ e w → ∀ x ∈ e.source,
      (fun t => φ t x) = e.symm ∘ fun t => quadFlow w t (e x) := fun e _ w hl x hx =>
    funext fun t => by rw [Function.comp_apply, ← (hl x hx t).2, e.left_inv (hl x hx t).1]
  have hdiff : ∀ x t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => φ s x) t := by
    intro x t
    obtain ⟨e, he, w, hx, hl⟩ := hlin x
    rw [horb e he w hl x hx]
    exact ((contMDiffAt_symm_of_mem_maximalAtlas he
      ((hl x hx t).2 ▸ e.map_source (hl x hx t).1)).mdifferentiableAt (by simp)).comp t
      (hasDerivAt_quadFlow w (e x) t).differentiableAt.mdifferentiableAt
  have hadd : ∀ x s t, φ s (φ t x) = φ (s + t) x := by
    intro x s t
    obtain ⟨e, he, w, hx, hl⟩ := hlin x
    refine e.injOn (hl _ (hl x hx t).1 s).1 (hl x hx (s + t)).1 ?_
    rw [(hl _ (hl x hx t).1 s).2, (hl x hx t).2, (hl x hx (s + t)).2]
    ext i
    simp only [quadFlow]
    rw [← mul_assoc, ← Real.exp_add, mul_add]
  have hcurve : ∀ x, IsMIntegralCurve (fun t => φ t x) (velocity φ) := by
    intro x t
    have h1 : (fun s => φ s x) = (fun r => φ r (φ t x)) ∘ fun s => s + -t :=
      funext fun s => by rw [Function.comp_apply, hadd, neg_add_cancel_right]
    have hg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + -t) t (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).add_const (-t))
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun r => φ r (φ t x)) (t + -t) := hdiff _ _
    have h2 := hd.hasMFDerivAt.comp t hg
    rw [← h1] at h2
    refine h2.congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
    have h3 : (show E4 from mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun r => φ r (φ t x)) (t + -t) (1 : ℝ)) =
        (show E4 from velocity φ (φ t x)) := by
      rw [add_neg_cancel]
      rfl
    show (show E4 from mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun r => φ r (φ t x)) (t + -t) (show ℝ from r)) =
      (show ℝ from r) • (show E4 from velocity φ (φ t x))
    rw [← h3]
    conv_lhs => rw [show (show ℝ from r) = (show ℝ from r) • (1 : ℝ) from (mul_one _).symm]
    exact map_smul _ _ _
  have hchart : ∀ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, ∀ w, IsLinearIn φ e w → ∀ x ∈ e.source,
      (show E4 from mfderiv (𝓡 4) (𝓡 4) e x (velocity φ x)) = grad w (e x) := by
    intro e he w hl x hx
    refine mfderiv_chart_velocity (γ := fun t => φ t x) (c := fun t => quadFlow w t (e x)) he hx
      (h0 x) ((hcurve x 0).congr_mfderiv (congrArg (fun y => (1 : ℝ →L[ℝ] ℝ).smulRight
        (show E4 from velocity φ y)) (h0 x))) ?_ (Eventually.of_forall fun t => (hl x hx t).2)
    simpa using hasDerivAt_quadFlow w (e x) 0
  refine ⟨hcurve, fun x => ?_, hchart⟩
  obtain ⟨e, he, w, hx, hl⟩ := hlin x
  refine contMDiffAt_field_of_chart he (g := grad w) ?_ hx (hchart e he w hl)
  exact contDiff_euclidean.2 fun i =>
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- At a point whose preferred chart shows `c + ∑ wᵢ yᵢ²`, the function has a non-degenerate
critical point of index the number of negative weights. -/
theorem morse_of_chart [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {p : M} {w : Fin 4 → ℝ}
    (hw : ∀ i, w i = 1 ∨ w i = -1) {c : ℝ} (h0 : chartAt E4 p p = 0)
    (hf : f =ᶠ[𝓝 p] fun x => c + ∑ i, w i * chartAt E4 p x i ^ 2) :
    IsNondegenerateCriticalPointB (𝓡 4) f p ∧ morseIndexB (𝓡 4) f p = {i | w i < 0}.ncard := by
  have : IsManifold (𝓡 4) 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hw0 : ∀ i, w i ≠ 0 := fun i => by rcases hw i with h | h <;> simp [h]
  set g : E4 → ℝ := fun y => c + quad w y with hg
  have hgc : ContDiffAt ℝ 2 g (extChartAt (𝓡 4) p p) :=
    (contDiff_const.add ((contDiff_quad w).of_le (WithTop.coe_le_coe.2 le_top))).contDiffAt
  have hext : extChartAt (𝓡 4) p p = 0 := by simpa using h0
  have hev : f ∘ (extChartAt (𝓡 4) p).symm
      =ᶠ[𝓝[range (𝓡 4)] (extChartAt (𝓡 4) p p)] g := by
    rw [show range (𝓡 4) = univ from range_id, nhdsWithin_univ]
    have hlim : Tendsto (extChartAt (𝓡 4) p).symm (𝓝 (extChartAt (𝓡 4) p p)) (𝓝 p) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓡 4) p).tendsto
      rwa [extChartAt_to_inv] at h
    filter_upwards [hlim.eventually hf,
      (isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds (mem_extChartAt_target p)] with y hy hyt
    have := (extChartAt (𝓡 4) p).right_inv hyt
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at this
    simp only [Function.comp_apply, hy, hg, quad_apply, this]
  have hd2 : fderiv ℝ (fderiv ℝ g) = fderiv ℝ (fderiv ℝ (quad w)) := by
    congr 1; funext y; exact fderiv_const_add c
  refine ⟨?_, ?_⟩
  · rw [isNondegenerateCriticalPoint_iff_of_eventuallyEq BoundarylessManifold.isInteriorPoint hgc
      hev, hext, hd2, fderiv_const_add]
    have h := isNondegenerateCriticalPointB_quad w hw0
    rw [isNondegenerateCriticalPoint_iff_fderiv] at h
    exact ⟨h.1.2, h.2⟩
  · rw [morseIndex_eq_sigNeg f BoundarylessManifold.isInteriorPoint,
      chartHessian_eq_of_eventuallyEq hgc hev, hext, hd2,
      ← morseIndex_eq_sigNeg_fderiv (quad w) 0, morseIndexB_quad]

/-- The derivative of a function along an integral curve. -/
theorem hasDerivAt_comp_integralCurve [IsManifold (𝓡 4) ∞ M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 4) x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (t : ℝ)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f (γ t)) :
    HasDerivAt (f ∘ γ) (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (γ t) (X (γ t))) t := by
  have h : HasFDerivAt (f ∘ γ) (show ℝ →L[ℝ] ℝ from
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hf.hasMFDerivAt.comp t (hγ t))
  refine h.hasDerivAt.congr_deriv ?_
  exact congrArg (fun u => (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (γ t) u)) (one_smul ℝ (X (γ t)))

/-- A flow linear in charts, and a smooth function that is quadratic in the preferred charts at
the points of `Z` and increases along the orbits of the other points, give a pseudo-gradient with
zeros `Z`. -/
theorem isPseudoGradient_of_linearCharts [IsManifold (𝓡 4) ∞ M] {φ : ℝ → M → M} {f : M → ℝ}
    {Z : Set M} (w : M → Fin 4 → ℝ) (h0 : ∀ x, φ 0 x = x)
    (hlin : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, ∃ w,
      x ∈ e.source ∧ IsLinearIn φ e w)
    (hfs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hinc : ∀ x ∉ Z, ∃ d, 0 < d ∧ HasDerivAt (fun t => f (φ t x)) d 0)
    (hp : ∀ p ∈ Z, (∀ i, w p i = 1 ∨ w p i = -1) ∧ chartAt E4 p p = 0 ∧
      IsLinearIn φ (chartAt E4 p) (w p) ∧
      f =ᶠ[𝓝 p] fun x => f p + ∑ i, w p i * chartAt E4 p x i ^ 2) :
    IsPseudoGradient 4 f (velocity φ) ∧ {p | velocity φ p = 0} = Z ∧
      ∀ p ∈ Z, morseIndexB (𝓡 4) f p = {i | w p i < 0}.ncard := by
  obtain ⟨hcurve, hXs, hchart⟩ := velocity_of_linearCharts h0 hlin
  have hpos : ∀ x ∉ Z, (0 : ℝ) < mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x (velocity φ x) := by
    intro x hx
    obtain ⟨d, hd, hder⟩ := hinc x hx
    have h := hasDerivAt_comp_integralCurve (hcurve x) 0 (f := f)
      (hfs.mdifferentiableAt (by simp))
    have h' := h.unique hder
    rw [h0] at h'
    exact lt_of_lt_of_eq hd h'.symm
  have hmorse : ∀ p ∈ Z, IsNondegenerateCriticalPointB (𝓡 4) f p ∧
      morseIndexB (𝓡 4) f p = {i | w p i < 0}.ncard := fun p hpZ =>
    morse_of_chart (hp p hpZ).1 (hp p hpZ).2.1 (hp p hpZ).2.2.2
  have hcrit : ∀ p, IsCriticalPoint (𝓡 4) f p → p ∈ Z := fun p hc => by
    by_contra hn
    have h := hpos p hn
    rw [hc.2] at h
    exact lt_irrefl (0 : ℝ) h
  have hpg : IsPseudoGradient 4 f (velocity φ) := by
    refine ⟨⟨hfs, fun p hc => (hmorse p (hcrit p hc)).1⟩, hXs, fun x hx => hpos x fun hxZ =>
      hx ((hmorse x hxZ).1.isCriticalPoint BoundarylessManifold.isInteriorPoint), fun p hc => ?_⟩
    obtain ⟨hw, hz, hl, hform⟩ := hp p (hcrit p hc)
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.1 hform
    refine ⟨(chartAt E4 p).restr U, ?_, w p, ?_, hz, hw, fun x hx => ?_⟩
    · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 4))
        (IsManifold.chart_mem_maximalAtlas p) hU
    · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
      exact ⟨mem_chart_source E4 p, hpU⟩
    · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq] at hx
      exact ⟨hUsub hx.2, hchart _ (IsManifold.chart_mem_maximalAtlas p) _ hl x hx.1⟩
  refine ⟨hpg, Set.ext fun p => ⟨fun h => ?_, fun h => ?_⟩, fun p h => (hmorse p h).2⟩
  · by_contra hn
    have h' := hpos p hn
    rw [show velocity φ p = 0 from h, map_zero] at h'
    exact lt_irrefl _ h'
  · exact hpg.eq_zero p ((hmorse p h).1.isCriticalPoint BoundarylessManifold.isInteriorPoint)

/-! ### Copies of `ℝ⁴` -/

/-- `k` copies of `ℝ⁴`. -/
def Pieces (k : ℕ) : Type := Fin k × E4

variable {k : ℕ}

instance : TopologicalSpace (Pieces k) := inferInstanceAs (TopologicalSpace (Fin k × E4))

instance : T2Space (Pieces k) := inferInstanceAs (T2Space (Fin k × E4))

/-- The point `y` of the `i`-th copy. -/
def piece (i : Fin k) (y : E4) : Pieces k := (i, y)

/-- The number of the copy of a point. -/
def pieceIdx (x : Pieces k) : Fin k := x.1

/-- The coordinates of a point in its copy. -/
def pieceCoord (x : Pieces k) : E4 := x.2

/-- The chart on the `i`-th copy. -/
def pieceChart (i : Fin k) : OpenPartialHomeomorph (Pieces k) E4 where
  toFun := pieceCoord
  invFun := piece i
  source := {x | pieceIdx x = i}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := rfl
  left_inv' _ hx := Prod.ext (Eq.symm hx) rfl
  right_inv' _ _ := rfl
  open_source := (isOpen_discrete {i}).preimage (f := pieceIdx) continuous_fst
  open_target := isOpen_univ
  continuousOn_toFun := continuous_snd.continuousOn
  continuousOn_invFun := (Continuous.prodMk_right i).continuousOn

instance : ChartedSpace E4 (Pieces k) where
  atlas := range pieceChart
  chartAt x := pieceChart (pieceIdx x)
  mem_chart_source _ := rfl
  chart_mem_atlas _ := mem_range_self _

instance : IsManifold (𝓡 4) ∞ (Pieces k) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  exact contDiffOn_id.congr fun _ _ => rfl

theorem piece_coord (x : Pieces k) : piece (pieceIdx x) (pieceCoord x) = x := rfl

theorem pieceChart_mem (i : Fin k) :
    pieceChart i ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Pieces k) :=
  IsManifold.subset_maximalAtlas (mem_range_self i)

theorem contMDiff_piece (i : Fin k) : ContMDiff (𝓡 4) (𝓡 4) ∞ (piece (k := k) i) :=
  contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas (pieceChart_mem i))

variable (w : Fin k → Fin 4 → ℝ) (c : Fin k → ℝ)

/-- The function `cᵢ + ∑ wᵢⱼ yⱼ²` on the `i`-th copy. -/
def piecesFun (x : Pieces k) : ℝ := c (pieceIdx x) + quad (w (pieceIdx x)) (pieceCoord x)

/-- The flow of its gradient. -/
def piecesFlow (t : ℝ) (x : Pieces k) : Pieces k :=
  piece (pieceIdx x) (quadFlow (w (pieceIdx x)) t (pieceCoord x))

/-- The velocity of the flow, the gradient. -/
def piecesField : ∀ x : Pieces k, TangentSpace (𝓡 4) x := velocity (piecesFlow w)

@[simp] theorem piecesFlow_zero (x : Pieces k) : piecesFlow w 0 x = x := by
  simp [piecesFlow, piece_coord]

theorem isLinearIn_pieceChart (i : Fin k) : IsLinearIn (piecesFlow w) (pieceChart i) (w i) :=
  fun x hx _ => ⟨hx, by rw [show i = pieceIdx x from Eq.symm hx]; rfl⟩

theorem linearCharts_pieces (x : Pieces k) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Pieces k), ∃ w',
      x ∈ e.source ∧ IsLinearIn (piecesFlow w) e w' :=
  ⟨_, pieceChart_mem (pieceIdx x), _, rfl, isLinearIn_pieceChart w _⟩

theorem isMIntegralCurve_piecesFlow (x : Pieces k) :
    IsMIntegralCurve (fun t => piecesFlow w t x) (piecesField w) :=
  (velocity_of_linearCharts (piecesFlow_zero w) (linearCharts_pieces w)).1 x

theorem mfderiv_pieceChart_piecesField {i : Fin k} {x : Pieces k} (hx : pieceIdx x = i) :
    (show E4 from mfderiv (𝓡 4) (𝓡 4) (pieceChart i) x (piecesField w x)) =
      grad (w i) (pieceCoord x) :=
  (velocity_of_linearCharts (piecesFlow_zero w) (linearCharts_pieces w)).2.2 _
    (pieceChart_mem i) _ (isLinearIn_pieceChart w i) x hx

theorem contMDiff_piecesFun : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (piecesFun w c) := by
  intro x
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞
      ((fun y => c (pieceIdx x) + quad (w (pieceIdx x)) y) ∘ pieceChart (pieceIdx x)) x :=
    (contDiff_const.add (contDiff_quad _)).contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas (pieceChart_mem _) rfl)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(pieceChart (pieceIdx x)).open_source.mem_nhds rfl] with y hy
  rw [show pieceIdx x = pieceIdx y from Eq.symm hy]
  rfl

/-- The gradient on copies of `ℝ⁴` is a pseudo-gradient; its zeros are the origins, with index
the number of negative weights. -/
theorem pieces_pseudoGradient (hw : ∀ i j, w i j = 1 ∨ w i j = -1) :
    IsPseudoGradient 4 (piecesFun w c) (piecesField w) ∧
      {p | piecesField w p = 0} = {p | pieceCoord p = 0} ∧
      ∀ p : Pieces k, pieceCoord p = 0 →
        morseIndexB (𝓡 4) (piecesFun w c) p = {j | w (pieceIdx p) j < 0}.ncard := by
  refine isPseudoGradient_of_linearCharts (fun p => w (pieceIdx p)) (piecesFlow_zero w)
    (linearCharts_pieces w) (contMDiff_piecesFun w c) (fun x hx => ?_)
    fun p hp => ⟨hw _, hp, isLinearIn_pieceChart w _, ?_⟩
  · refine ⟨_, fderiv_quad_grad_pos (w (pieceIdx x))
      (fun j => by rcases hw (pieceIdx x) j with h | h <;> simp [h]) hx, ?_⟩
    have h := (((contDiff_quad (w (pieceIdx x))).differentiable (by simp)
      (quadFlow (w (pieceIdx x)) 0 (pieceCoord x))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_quadFlow (w (pieceIdx x)) (pieceCoord x) 0)).const_add (c (pieceIdx x))
    rw [quadFlow_zero, fderiv_quad_apply] at h
    exact h
  · filter_upwards [(pieceChart (pieceIdx p)).open_source.mem_nhds rfl] with x hx
    have hi : pieceIdx x = pieceIdx p := hx
    have hp0 : pieceCoord p = 0 := hp
    show c (pieceIdx x) + quad (w (pieceIdx x)) (pieceCoord x) =
      c (pieceIdx p) + quad (w (pieceIdx p)) (pieceCoord p) +
        ∑ j, w (pieceIdx p) j * pieceCoord x j ^ 2
    rw [hi, hp0, quad_apply, quad_apply]
    simp

/-- The weights of a quadratic function with `m i` negative squares on the `i`-th copy. -/
def signs (m : Fin k → ℕ) (i : Fin k) (j : Fin 4) : ℝ := if (j : ℕ) < m i then -1 else 1

theorem signs_eq (m : Fin k → ℕ) (i : Fin k) (j : Fin 4) :
    signs m i j = 1 ∨ signs m i j = -1 := by
  unfold signs; split_ifs <;> simp

/-- The zeros of the gradient are the origins of the copies. -/
theorem piecesField_eq_zero_iff (m : Fin k → ℕ) (x : Pieces k) :
    piecesField (signs m) x = 0 ↔ ∃ i, x = piece i 0 := by
  have h := Set.ext_iff.1 (pieces_pseudoGradient (signs m) 0 (signs_eq m)).2.1 x
  simp only [mem_ofPred_eq] at h
  rw [h]
  refine ⟨fun h0 => ⟨pieceIdx x, ?_⟩, ?_⟩
  · rw [← piece_coord x, h0]
    rfl
  · rintro ⟨i, rfl⟩
    rfl

/-- The origin of the `i`-th copy has index `m i`. -/
theorem morseIndexB_piece (m : Fin k → ℕ) (c : Fin k → ℝ) {i : Fin k} (hm : m i ≤ 4) :
    morseIndexB (𝓡 4) (piecesFun (signs m) c) (piece i 0) = m i := by
  rw [(pieces_pseudoGradient (signs m) c (signs_eq m)).2.2 _ rfl]
  have h : {j : Fin 4 | signs m (pieceIdx (piece i 0)) j < 0} = {j : Fin 4 | (j : ℕ) < m i} := by
    ext j
    simp only [mem_ofPred_eq, signs, pieceIdx, piece]
    split_ifs with h <;> simp [h, not_lt.2 zero_le_one]
  rw [h, ← Set.ncard_image_of_injective _ Fin.val_injective,
    show Fin.val '' {j : Fin 4 | (j : ℕ) < m i} = Set.Iio (m i) from ?_, Set.ncard_Iio_nat]
  ext n
  exact ⟨fun ⟨j, hj, hjn⟩ => hjn ▸ hj, fun hn => ⟨⟨n, lt_of_lt_of_le hn hm⟩, hn, rfl⟩⟩

@[simp] theorem piecesFun_piece_zero (c : Fin k → ℝ) (i : Fin k) :
    piecesFun w c (piece i 0) = c i := by
  simp [piecesFun, pieceIdx, pieceCoord, piece, quad_apply]

/-- What holds at the origins, with their indices and values, holds at every zero. -/
theorem forall_zero (m : Fin k → ℕ) (c : Fin k → ℝ) (hm : ∀ i, m i ≤ 4)
    {P : Pieces k → ℕ → ℝ → Prop} (h : ∀ i, P (piece i 0) (m i) (c i)) :
    ∀ p, piecesField (signs m) p = 0 →
      P p (morseIndexB (𝓡 4) (piecesFun (signs m) c) p) (piecesFun (signs m) c p) := by
  intro p hp
  obtain ⟨i, rfl⟩ := (piecesField_eq_zero_iff m p).1 hp
  rw [morseIndexB_piece m c (hm i), piecesFun_piece_zero]
  exact h i

/-- A copy that alone has a given index carries the only zero of that index. -/
theorem existsUnique_zero (m : Fin k → ℕ) (c : Fin k → ℝ) (hm : ∀ i, m i ≤ 4) {n : ℕ}
    (h : ∃! i, m i = n) :
    ∃! p, piecesField (signs m) p = 0 ∧ morseIndexB (𝓡 4) (piecesFun (signs m) c) p = n := by
  obtain ⟨i, hi, hu⟩ := h
  refine ⟨piece i 0, ⟨(piecesField_eq_zero_iff m _).2 ⟨i, rfl⟩,
    (morseIndexB_piece m c (hm i)).trans hi⟩, ?_⟩
  rintro q ⟨hq, hqi⟩
  obtain ⟨j, rfl⟩ := (piecesField_eq_zero_iff m q).1 hq
  rw [hu j ((morseIndexB_piece m c (hm j)).symm.trans hqi)]

/-- Copies with distinct values give distinct values at the zeros. -/
theorem injOn_zero (m : Fin k → ℕ) {c : Fin k → ℝ} (hc : Function.Injective c) :
    InjOn (piecesFun (signs m) c) {p | piecesField (signs m) p = 0} := by
  intro p hp q hq hpq
  obtain ⟨i, rfl⟩ := (piecesField_eq_zero_iff m p).1 hp
  obtain ⟨j, rfl⟩ := (piecesField_eq_zero_iff m q).1 hq
  simp only [piecesFun_piece_zero] at hpq
  rw [hc hpq]

/-- The orbit of a point of an axis: a straight ray. -/
theorem piecesFlow_single (i : Fin k) (j : Fin 4) (r t : ℝ) :
    piecesFlow w t (piece i (EuclideanSpace.single j r)) =
      piece i (EuclideanSpace.single j (Real.exp (2 * w i j * t) * r)) := by
  unfold piecesFlow piece pieceIdx pieceCoord quadFlow
  congr 1
  ext l
  by_cases h : l = j
  · subst h; simp
  · simp [h]

/-! ### Spheres -/

private theorem finrank_fact {n : ℕ} :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  Fact.mk finrank_euclideanSpace_fin

attribute [local instance] finrank_fact

variable {n : ℕ}

/-- The stereographic chart from a pole. -/
def stereo (v : Sn n) : OpenPartialHomeomorph (Sn n) (En n) := stereographic' n v

theorem stereo_mem (v : Sn n) : stereo v ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (Sn n) :=
  IsManifold.subset_maximalAtlas ⟨v, rfl⟩

theorem chartAt_sphere (x : Sn n) : chartAt (En n) x = stereo (-x) := rfl

theorem mem_stereo_source {v x : Sn n} : x ∈ (stereo v).source ↔ x ≠ v := by
  simp [stereo]

theorem stereo_neg_self (v : Sn n) : stereo v (-v) = 0 := by
  simp [stereo, stereographic']

theorem stereo_self (v : Sn n) : stereo (-v) v = 0 := by
  simpa using stereo_neg_self (-v)

theorem stereo_symm_ne (v : Sn n) (y : En n) : (stereo v).symm y ≠ v :=
  mem_stereo_source.1 ((stereo v).map_target (by simp [stereo]))

theorem stereo_right_inv (v : Sn n) (y : En n) : stereo v ((stereo v).symm y) = y :=
  (stereo v).right_inv (by simp [stereo])

theorem stereo_left_inv {v x : Sn n} (hx : x ≠ v) : (stereo v).symm (stereo v x) = x :=
  (stereo v).left_inv (mem_stereo_source.2 hx)

theorem self_ne_neg (v : Sn n) : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v

theorem stereo_eq_zero_iff {v x : Sn n} (hx : x ≠ v) : stereo v x = 0 ↔ x = -v := by
  refine ⟨fun h => ?_, fun h => h ▸ stereo_neg_self v⟩
  rw [← stereo_left_inv hx, h, ← stereo_neg_self v, stereo_left_inv (self_ne_neg v).symm]

theorem inversion_aux {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : Submodule ℝ F) [K.HasOrthogonalProjection] {v z : F} (hv : ‖v‖ = 1)
    (hvz : ⟪v, z⟫_ℝ = 0) (hpv : K.orthogonalProjectionOnto v = 0) (hz : z ≠ 0) :
    (2 / (1 - ⟪-v, (‖z‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • z + (‖z‖ ^ 2 + 4)⁻¹ • (‖z‖ ^ 2 - 4) • v⟫_ℝ)) •
        K.orthogonalProjectionOnto
          ((‖z‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • z + (‖z‖ ^ 2 + 4)⁻¹ • (‖z‖ ^ 2 - 4) • v) =
      (4 / ‖z‖ ^ 2) • K.orthogonalProjectionOnto z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz)
  have hn4 : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  simp only [inner_neg_left, inner_add_right, inner_smul_right, hvz,
    real_inner_self_eq_norm_sq, hv, one_pow, map_add, map_smul, hpv, smul_zero,
    add_zero, smul_smul]
  congr 1
  have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [show 1 - ((‖z‖ ^ 2 + 4)⁻¹ * 4 * -0 + (‖z‖ ^ 2 + 4)⁻¹ * (‖z‖ ^ 2 - 4) * -1) =
    2 * ‖z‖ ^ 2 / (‖z‖ ^ 2 + 4) by field_simp; ring]
  field_simp

/-- Between the stereographic coordinates from opposite poles is an inversion in the sphere of
radius two followed by a linear isometry. -/
theorem exists_inversion (v : Sn n) : ∃ L : En n →ₗᵢ[ℝ] En n, ∀ y : En n, y ≠ 0 →
    stereo (-v) ((stereo v).symm y) = (4 / ‖y‖ ^ 2) • L y := by
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  set K := (ℝ ∙ ((-v : Sn n) : EuclideanSpace ℝ (Fin (n + 1))))ᗮ
  let U' : K ≃ₗᵢ[ℝ] En n := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-v))).repr
  have hmem : ∀ y, (U.symm y : EuclideanSpace ℝ (Fin (n + 1))) ∈ K := fun y => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have := Submodule.mem_orthogonal_singleton_iff_inner_left.1 (U.symm y).2
    simpa using this
  let ι : En n →ₗᵢ[ℝ] K :=
    { toFun := fun y => ⟨(U.symm y : EuclideanSpace ℝ (Fin (n + 1))), hmem y⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun r a => Subtype.ext (by simp)
      norm_map' := fun y => U.symm.norm_map y }
  refine ⟨U'.toLinearIsometry.comp ι, fun y hy => ?_⟩
  have hpv : K.orthogonalProjectionOnto (v : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton.2 ⟨-1, by simp⟩)
  have hz : (U.symm y : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => hy (by
    rw [← norm_eq_zero, ← U.symm.norm_map y]
    exact (congrArg norm h).trans norm_zero)
  have key := inversion_aux K (norm_eq_of_mem_sphere v)
    (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (U.symm y).2) hpv hz
  rw [show K.orthogonalProjectionOnto (U.symm y : EuclideanSpace ℝ (Fin (n + 1))) = ι y from
    K.orthogonalProjectionOnto_mem_subspace_eq_self (ι y)] at key
  rw [show ‖(U.symm y : EuclideanSpace ℝ (Fin (n + 1)))‖ = ‖y‖ from U.symm.norm_map y] at key
  refine Eq.trans ?_ (map_smul U' (4 / ‖y‖ ^ 2) (ι y))
  rw [← key]
  have hS : ∀ x : Sn n, stereo (-v) x = U' (stereographic (norm_eq_of_mem_sphere (-v)) x) :=
    fun x => rfl
  rw [hS]
  refine congrArg U' ?_
  show stereographic _ ((stereographic' n v).symm y) = _
  rw [stereographic_apply, stereographic'_symm_apply]
  dsimp only
  rw [show ‖((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr.symm y : EuclideanSpace ℝ (Fin (n + 1)))‖ = ‖y‖ from
      U.symm.norm_map y]
  rfl

theorem norm_stereo_neg {v x : Sn n} (hx : x ≠ v) (hx' : x ≠ -v) :
    ‖stereo (-v) x‖ = 4 / ‖stereo v x‖ := by
  obtain ⟨L, hL⟩ := exists_inversion v
  have hy : stereo v x ≠ 0 := fun h => hx' ((stereo_eq_zero_iff hx).1 h)
  have hne : ‖stereo v x‖ ≠ 0 := norm_ne_zero_iff.2 hy
  conv_lhs => rw [← stereo_left_inv hx]
  rw [hL _ hy, norm_smul, L.norm_map, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

variable (v : Sn n)

/-- The dilation by `exp (2 t)` in the stereographic coordinates from `v`. -/
def sphereFlow (t : ℝ) (x : Sn n) : Sn n :=
  if x = v then v else (stereo v).symm (Real.exp (2 * t) • stereo v x)

@[simp] theorem sphereFlow_zero (x : Sn n) : sphereFlow v 0 x = x := by
  unfold sphereFlow
  split_ifs with h
  · exact h.symm
  · simp [stereo_left_inv h]

theorem sphereFlow_self (t : ℝ) : sphereFlow v t v = v := if_pos rfl

theorem stereo_sphereFlow {x : Sn n} (hx : x ≠ v) (t : ℝ) :
    sphereFlow v t x ≠ v ∧ stereo v (sphereFlow v t x) = Real.exp (2 * t) • stereo v x := by
  rw [sphereFlow, if_neg hx]
  exact ⟨stereo_symm_ne _ _, stereo_right_inv _ _⟩

theorem sphereFlow_neg (t : ℝ) : sphereFlow v t (-v) = -v := by
  obtain ⟨h1, h2⟩ := stereo_sphereFlow v (self_ne_neg v).symm t
  rw [stereo_neg_self, smul_zero] at h2
  exact (stereo_eq_zero_iff h1).1 h2

theorem stereo_neg_sphereFlow {x : Sn n} (hx : x ≠ -v) (t : ℝ) :
    sphereFlow v t x ≠ -v ∧
      stereo (-v) (sphereFlow v t x) = Real.exp (-(2 * t)) • stereo (-v) x := by
  by_cases h : x = v
  · subst h
    exact ⟨by rw [sphereFlow_self]; exact self_ne_neg x,
      by rw [sphereFlow_self, stereo_self, smul_zero]⟩
  have hy : stereo v x ≠ 0 := fun h0 => hx ((stereo_eq_zero_iff h).1 h0)
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := (stereo_sphereFlow v h t).2
    rw [h0, stereo_neg_self] at h1
    exact smul_ne_zero (Real.exp_pos _).ne' hy h1.symm
  obtain ⟨L, hL⟩ := exists_inversion v
  conv_rhs => rw [← stereo_left_inv h]
  rw [sphereFlow, if_neg h, hL _ hy, hL _ (smul_ne_zero (Real.exp_pos _).ne' hy), map_smul,
    smul_smul, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  congr 1
  field_simp

/-- The sign with which the chart centred at a pole shows the flow. -/
def poleSign (u : Sn n) : ℝ := if u = v then 1 else -1

/-- In the coordinates from either pole the flow is a dilation. -/
theorem stereo_pole_sphereFlow {u x : Sn n} (hu : u = v ∨ u = -v) (hx : x ≠ u) (t : ℝ) :
    sphereFlow v t x ≠ u ∧
      stereo u (sphereFlow v t x) = quadFlow (fun _ => poleSign v u) t (stereo u x) := by
  rcases hu with rfl | rfl
  · refine ⟨(stereo_sphereFlow u hx t).1, ?_⟩
    rw [(stereo_sphereFlow u hx t).2, quadFlow_const, poleSign, if_pos rfl, mul_one]
  · refine ⟨(stereo_neg_sphereFlow v hx t).1, ?_⟩
    rw [(stereo_neg_sphereFlow v hx t).2, quadFlow_const, poleSign,
      if_neg (self_ne_neg v).symm]
    simp

theorem exists_pole_ne (x : Sn n) : ∃ u, (u = v ∨ u = -v) ∧ x ≠ u := by
  by_cases h : x = v
  · exact ⟨-v, Or.inr rfl, h ▸ self_ne_neg v⟩
  · exact ⟨v, Or.inl rfl, h⟩

/-- Forwards every orbit other than the fixed one at `-v` tends to `v`. -/
theorem tendsto_sphereFlow_atTop {x : Sn n} (hx : x ≠ -v) :
    Tendsto (fun t => sphereFlow v t x) atTop (𝓝 v) := by
  have h1 : Tendsto (fun t => Real.exp (-(2 * t)) • stereo (-v) x) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(2 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos two_pos).2 tendsto_id)
    simpa using h2.smul_const (stereo (-v) x)
  have h3 := ((stereo (-v)).continuousAt_symm (x := 0) (by simp [stereo])).tendsto.comp h1
  rw [← stereo_self v, stereo_left_inv (self_ne_neg v)] at h3
  exact h3.congr fun t => by
    rw [Function.comp_apply, ← (stereo_neg_sphereFlow v hx t).2,
      stereo_left_inv (stereo_neg_sphereFlow v hx t).1]

/-- Backwards every orbit other than the fixed one at `v` tends to `-v`. -/
theorem tendsto_sphereFlow_atBot {x : Sn n} (hx : x ≠ v) :
    Tendsto (fun t => sphereFlow v t x) atBot (𝓝 (-v)) := by
  have h1 : Tendsto (fun t => Real.exp (2 * t) • stereo v x) atBot (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos two_pos).2 tendsto_id)
    simpa using h2.smul_const (stereo v x)
  have h3 := ((stereo v).continuousAt_symm (x := 0) (by simp [stereo])).tendsto.comp h1
  rw [← stereo_neg_self v, stereo_left_inv (self_ne_neg v).symm] at h3
  exact h3.congr fun t => by
    rw [Function.comp_apply, ← (stereo_sphereFlow v hx t).2,
      stereo_left_inv (stereo_sphereFlow v hx t).1]

/-- The profile: `r` below one, `K - 16 / r` above two. -/
def profile (K r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (r - 1)) * r + Real.smoothTransition (r - 1) * (K - 16 / r)

theorem profile_of_le_one (K : ℝ) {r : ℝ} (h : r ≤ 1) : profile K r = r := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (x := r - 1) (by linarith)]

theorem profile_of_two_le (K : ℝ) {r : ℝ} (h : 2 ≤ r) : profile K r = K - 16 / r := by
  simp [profile, Real.smoothTransition.one_of_one_le (x := r - 1) (by linarith)]

theorem contDiff_profile (K : ℝ) : ContDiff ℝ ∞ (profile K) := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases lt_or_ge r 1 with h | h
  · exact contDiffAt_id.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun s hs => profile_of_le_one K (le_of_lt hs))
  · have hr : r ≠ 0 := by linarith
    have hψ : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (s - 1)) r :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact ((contDiffAt_const.sub hψ).mul contDiffAt_id).add
      (hψ.mul (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr)))

theorem deriv_profile_pos {K : ℝ} (hK : 18 ≤ K) {r : ℝ} (hr : 0 < r) :
    0 < deriv (profile K) r := by
  rcases lt_or_ge r 1 with h1 | h1
  · have he : profile K =ᶠ[𝓝 r] id :=
      eventually_of_mem (Iio_mem_nhds h1) fun s hs => profile_of_le_one K (le_of_lt hs)
    rw [he.deriv_eq]
    simp
  have hinv : HasDerivAt (fun s : ℝ => K - 16 / s) (16 / r ^ 2) r := by
    have h := ((hasDerivAt_inv hr.ne').const_mul (16 : ℝ)).const_sub K
    simpa [div_eq_mul_inv] using h
  rcases lt_or_ge 2 r with h2 | h2
  · have he : profile K =ᶠ[𝓝 r] fun s => K - 16 / s :=
      eventually_of_mem (Ioi_mem_nhds h2) fun s hs => profile_of_two_le K (le_of_lt hs)
    rw [he.deriv_eq, hinv.deriv]
    positivity
  have hψ : HasDerivAt (fun s : ℝ => Real.smoothTransition (s - 1))
      (deriv Real.smoothTransition (r - 1)) r := by
    have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (r - 1)) (r - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    simpa using hd.comp_sub_const (a := 1)
  have h := ((hψ.const_sub 1).mul (hasDerivAt_id r)).add (hψ.mul hinv)
  rw [(h.congr_of_eventuallyEq (f₁ := profile K) (Eventually.of_forall fun s => rfl)).deriv]
  set ψ := Real.smoothTransition (r - 1)
  set d := deriv Real.smoothTransition (r - 1)
  have hd0 : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
  have hψ0 : 0 ≤ ψ := Real.smoothTransition.nonneg _
  have hψ1 : ψ ≤ 1 := Real.smoothTransition.le_one _
  have hgap : 0 ≤ K - 16 / r - r := by
    have : 16 / r ≤ 16 := div_le_self (by norm_num) h1
    linarith
  have hq : 1 ≤ 16 / r ^ 2 := (one_le_div (by positivity)).2 (by nlinarith)
  simp only [id, mul_one]
  nlinarith [mul_nonneg hd0 hgap, mul_nonneg hψ0 (sub_nonneg.2 hq)]

/-- The function: `‖y‖²` near `-v` and `K - ‖y'‖²` near `v`, increasing along the dilation. -/
def sphereFun (K : ℝ) (x : Sn n) : ℝ := if x = v then K else profile K (‖stereo v x‖ ^ 2)

@[simp] theorem sphereFun_self (K : ℝ) : sphereFun v K v = K := if_pos rfl

@[simp] theorem sphereFun_neg (K : ℝ) : sphereFun v K (-v) = 0 := by
  rw [sphereFun, if_neg (self_ne_neg v).symm, stereo_neg_self, profile_of_le_one K (by simp)]
  simp

theorem contMDiff_sphereFun (K : ℝ) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (sphereFun v K) := by
  intro x
  by_cases hx : x = v
  · subst hx
    have hs : x ∈ (stereo (-x)).source := mem_stereo_source.2 (self_ne_neg x)
    have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        ((fun y : En n => K - ‖y‖ ^ 2) ∘ stereo (-x)) x :=
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas (stereo_mem _) hs)
    refine h1.congr_of_eventuallyEq ?_
    have hz : ‖stereo (-x) x‖ < 1 := by rw [stereo_self]; simp
    filter_upwards [(stereo (-x)).open_source.mem_nhds hs,
      ((stereo (-x)).continuousAt hs).norm.eventually_lt continuousAt_const hz] with y hy hy'
    have hyv : y ≠ -x := mem_stereo_source.1 hy
    show sphereFun x K y = K - ‖stereo (-x) y‖ ^ 2
    by_cases hyx : y = x
    · subst hyx
      simp [stereo_self]
    have hpos : 0 < ‖stereo x y‖ :=
      norm_pos_iff.2 fun h0 => hyv ((stereo_eq_zero_iff hyx).1 h0)
    rw [norm_stereo_neg hyx hyv] at hy' ⊢
    rw [sphereFun, if_neg hyx, profile_of_two_le]
    · field_simp
      ring
    · rw [div_lt_one hpos] at hy'
      nlinarith
  · have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        ((fun y : En n => profile K (‖y‖ ^ 2)) ∘ stereo v) x :=
      ((contDiff_profile K).comp (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas (stereo_mem _) (mem_stereo_source.2 hx))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact if_neg hy

/-- Near a pole the function is a sum of squares with one sign in the chart centred there. -/
theorem sphereFun_eventuallyEq (K : ℝ) {u : Sn n} (hu : u = v ∨ u = -v) :
    sphereFun v K =ᶠ[𝓝 u]
      fun x => sphereFun v K u + ∑ i, poleSign v (-u) * stereo (-u) x i ^ 2 := by
  have hs : u ∈ (stereo (-u)).source := mem_stereo_source.2 (self_ne_neg u)
  have hz : ‖stereo (-u) u‖ < 1 := by rw [stereo_self]; simp
  filter_upwards [(stereo (-u)).open_source.mem_nhds hs,
    ((stereo (-u)).continuousAt hs).norm.eventually_lt continuousAt_const hz] with x hx hx'
  rw [mem_stereo_source] at hx
  rw [← Finset.mul_sum, show ∑ i, stereo (-u) x i ^ 2 = ‖stereo (-u) x‖ ^ 2 by
    simp [EuclideanSpace.norm_sq_eq]]
  rcases hu with rfl | rfl
  · rw [sphereFun_self, poleSign, if_neg (self_ne_neg u).symm]
    by_cases hxu : x = u
    · subst hxu
      simp [stereo_self]
    have hpos : 0 < ‖stereo u x‖ :=
      norm_pos_iff.2 fun h0 => hx ((stereo_eq_zero_iff hxu).1 h0)
    rw [norm_stereo_neg hxu hx] at hx' ⊢
    rw [sphereFun, if_neg hxu, profile_of_two_le]
    · field_simp
      ring
    · rw [div_lt_one hpos] at hx'
      nlinarith
  · rw [neg_neg] at hx hx' ⊢
    rw [sphereFun_neg, poleSign, if_pos rfl, sphereFun, if_neg hx, profile_of_le_one]
    · ring
    · nlinarith [norm_nonneg (stereo v x)]

/-- Along a moving orbit the function grows at a positive rate; at the poles it is constant. -/
theorem hasDerivAt_sphereFun {K : ℝ} (hK : 18 ≤ K) (x : Sn n) :
    ∃ d, 0 ≤ d ∧ (x ≠ v → x ≠ -v → 0 < d) ∧
      HasDerivAt (fun t => sphereFun v K (sphereFlow v t x)) d 0 := by
  by_cases hx : x = v
  · subst hx
    refine ⟨0, le_rfl, fun h => absurd rfl h, ?_⟩
    simp only [sphereFlow_self]
    exact hasDerivAt_const 0 _
  set r := ‖stereo v x‖ ^ 2
  have h4 : HasDerivAt (fun t : ℝ => Real.exp (2 * t) ^ 2 * r) (4 * r) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).exp).pow 2).mul_const r
    refine h.congr_deriv ?_
    norm_num [id_eq]
  have h5 := ((contDiff_profile K).differentiable (by simp)
    (Real.exp (2 * 0) ^ 2 * r)).hasDerivAt.comp (0 : ℝ) h4
  rw [mul_zero, Real.exp_zero, one_pow, one_mul] at h5
  refine ⟨deriv (profile K) r * (4 * r), ?_, fun _ h => ?_, h5.congr_of_eventuallyEq ?_⟩
  · rcases eq_or_lt_of_le (sq_nonneg ‖stereo v x‖ : 0 ≤ r) with h | h
    · rw [show r = 0 from h.symm]; simp
    · exact (mul_pos (deriv_profile_pos hK h) (by linarith)).le
  · have hr : 0 < r := pow_pos (norm_pos_iff.2 fun h0 => h ((stereo_eq_zero_iff hx).1 h0)) 2
    exact mul_pos (deriv_profile_pos hK hr) (by linarith)
  · refine Eventually.of_forall fun t => ?_
    obtain ⟨hne, heq⟩ := stereo_sphereFlow v hx t
    simp [r, sphereFun, hne, heq, norm_smul, mul_pow]

/-! ### The four-sphere -/

/-- The velocity of the dilation of the four-sphere. -/
def sphereField (v : S4) : ∀ x : S4, TangentSpace (𝓡 4) x := velocity (sphereFlow v)

theorem linearCharts_sphere (v : S4) (x : S4) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S4, ∃ w,
      x ∈ e.source ∧ IsLinearIn (sphereFlow v) e w := by
  obtain ⟨u, hu, hx⟩ := exists_pole_ne v x
  exact ⟨_, stereo_mem u, fun _ => poleSign v u, mem_stereo_source.2 hx, fun y hy t =>
    ⟨mem_stereo_source.2 (stereo_pole_sphereFlow v hu (mem_stereo_source.1 hy) t).1,
      (stereo_pole_sphereFlow v hu (mem_stereo_source.1 hy) t).2⟩⟩

theorem isMIntegralCurve_sphereFlow (v x : S4) :
    IsMIntegralCurve (fun t => sphereFlow v t x) (sphereField v) :=
  (velocity_of_linearCharts (sphereFlow_zero v) (linearCharts_sphere v)).1 x

/-- The dilation of the four-sphere is the flow of a pseudo-gradient with zeros the two poles, of
index four at `v` and zero at `-v`. -/
theorem sphere_pseudoGradient (v : S4) :
    IsPseudoGradient 4 (sphereFun v 30) (sphereField v) ∧
      {p | sphereField v p = 0} = {v, -v} ∧
      morseIndexB (𝓡 4) (sphereFun v 30) v = 4 ∧
      morseIndexB (𝓡 4) (sphereFun v 30) (-v) = 0 := by
  refine And.imp id (And.imp id fun h3 => ⟨?_, ?_⟩) (isPseudoGradient_of_linearCharts
    (φ := sphereFlow v) (f := sphereFun v 30) (Z := {v, -v}) (fun p _ => poleSign v (-p))
    (sphereFlow_zero v) (linearCharts_sphere v) (contMDiff_sphereFun v 30) (fun x hx => ?_)
    fun p hp => ?_)
  · rw [h3 v (by simp)]
    simp [poleSign, (self_ne_neg v).symm]
  · rw [h3 (-v) (by simp)]
    simp [poleSign, not_lt.2 zero_le_one]
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    obtain ⟨d, -, hd, hder⟩ := hasDerivAt_sphereFun v (K := 30) (by norm_num) x
    exact ⟨d, hd hx.1 hx.2, hder⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hp
    have hu : -p = v ∨ -p = -v := by rcases hp with rfl | rfl <;> simp
    refine ⟨fun i => by unfold poleSign; split_ifs <;> simp,
      by rw [chartAt_sphere]; exact stereo_self p, ?_, ?_⟩
    · intro y hy t
      rw [chartAt_sphere] at hy ⊢
      rw [mem_stereo_source] at hy
      exact ⟨mem_stereo_source.2 (stereo_pole_sphereFlow v hu hy t).1,
        (stereo_pole_sphereFlow v hu hy t).2⟩
    · rw [chartAt_sphere]
      exact sphereFun_eventuallyEq v 30 hp

/-! ### A circle times a three-sphere -/

/-- The product of a circle and a three-sphere. -/
def S1S3 : Type := Sn 1 × Sn 3

instance : TopologicalSpace S1S3 := inferInstanceAs (TopologicalSpace (Sn 1 × Sn 3))

instance : T2Space S1S3 := inferInstanceAs (T2Space (Sn 1 × Sn 3))

instance : CompactSpace S1S3 := inferInstanceAs (CompactSpace (Sn 1 × Sn 3))

/-- The coordinates of a pair, the one of the line first. -/
def pairCoord : (En 1 × En 3) ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1 0, p.2 0, p.2 1, p.2 2]
      invFun := fun y => (WithLp.toLp 2 ![y 0], WithLp.toLp 2 ![y 1, y 2, y 3])
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- The pair of stereographic charts from two poles. -/
def pairChart (u : S1S3) : OpenPartialHomeomorph S1S3 E4 :=
  ((stereo u.1).prod (stereo u.2)).trans pairCoord.toHomeomorph.toOpenPartialHomeomorph

theorem mem_pairChart_source {u x : S1S3} :
    x ∈ (pairChart u).source ↔ x.1 ≠ u.1 ∧ x.2 ≠ u.2 := by
  simp [pairChart, stereo]
  rfl

theorem pairChart_apply (u x : S1S3) :
    pairChart u x = pairCoord (stereo u.1 x.1, stereo u.2 x.2) := rfl

theorem pairChart_symm_apply (u : S1S3) (y : E4) :
    (pairChart u).symm y =
      ((stereo u.1).symm (pairCoord.symm y).1, (stereo u.2).symm (pairCoord.symm y).2) := rfl

theorem pairChart_target (u : S1S3) : (pairChart u).target = univ := by
  simp [pairChart, stereo]

instance : ChartedSpace E4 S1S3 where
  atlas := range pairChart
  chartAt x := pairChart (-x.1, -x.2)
  mem_chart_source x := mem_pairChart_source.2 ⟨self_ne_neg x.1, self_ne_neg x.2⟩
  chart_mem_atlas _ := mem_range_self _

instance : IsManifold (𝓡 4) ∞ S1S3 := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨u, rfl⟩ ⟨u', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, inter_univ, preimage_id]
  have h : ∀ {m : ℕ} (a b : Sn m), ContDiffOn ℝ ∞ (stereo b ∘ (stereo a).symm)
      ((stereo a).symm ⁻¹' (stereo b).source) := fun a b =>
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas (stereo_mem b)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem a)).mono fun y _ => by simp [stereo])
      fun y hy => hy)
  have h2 := pairCoord.contDiff.comp_contDiffOn
    (((h u.1 u'.1).prodMap (h u.2 u'.2)).comp pairCoord.symm.contDiff.contDiffOn
      (s := ((pairChart u).symm.trans (pairChart u')).source) fun y hy => ?_)
  · exact h2.congr fun y _ => rfl
  · obtain ⟨-, hy2⟩ := hy
    obtain ⟨hy3, hy4⟩ := mem_pairChart_source.1 hy2
    exact ⟨mem_stereo_source.2 hy3, mem_stereo_source.2 hy4⟩

theorem pairChart_mem (u : S1S3) : pairChart u ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S1S3 :=
  IsManifold.subset_maximalAtlas (mem_range_self u)

variable (v₁ : Sn 1) (v₃ : Sn 3)

/-- The dilations of both factors. -/
def prodFlow (t : ℝ) (x : S1S3) : S1S3 := (sphereFlow v₁ t x.1, sphereFlow v₃ t x.2)

/-- The velocity of the dilations. -/
def prodField : ∀ x : S1S3, TangentSpace (𝓡 4) x := velocity (prodFlow v₁ v₃)

/-- The sum of the functions of the factors, with values up to thirty and sixty. -/
def prodFun (x : S1S3) : ℝ := sphereFun v₁ 30 x.1 + sphereFun v₃ 60 x.2

/-- The weights of a pair of poles. -/
def pairWeight (u : S1S3) : Fin 4 → ℝ :=
  ![poleSign v₁ u.1, poleSign v₃ u.2, poleSign v₃ u.2, poleSign v₃ u.2]

theorem prodFlow_zero (x : S1S3) : prodFlow v₁ v₃ 0 x = x :=
  Prod.ext (sphereFlow_zero v₁ x.1) (sphereFlow_zero v₃ x.2)

theorem isLinearIn_pairChart {u : S1S3} (h1 : u.1 = v₁ ∨ u.1 = -v₁)
    (h3 : u.2 = v₃ ∨ u.2 = -v₃) :
    IsLinearIn (prodFlow v₁ v₃) (pairChart u) (pairWeight v₁ v₃ u) := by
  intro x hx t
  obtain ⟨hx1, hx3⟩ := mem_pairChart_source.1 hx
  have a := stereo_pole_sphereFlow v₁ h1 hx1 t
  have b := stereo_pole_sphereFlow v₃ h3 hx3 t
  refine ⟨mem_pairChart_source.2 ⟨a.1, b.1⟩, ?_⟩
  rw [pairChart_apply, pairChart_apply]
  show pairCoord (stereo u.1 (sphereFlow v₁ t x.1), stereo u.2 (sphereFlow v₃ t x.2)) = _
  rw [a.2, b.2]
  ext i
  fin_cases i <;> simp [quadFlow, pairCoord, pairWeight]

theorem linearCharts_prod (x : S1S3) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S1S3, ∃ w,
      x ∈ e.source ∧ IsLinearIn (prodFlow v₁ v₃) e w := by
  obtain ⟨a, ha, hxa⟩ := exists_pole_ne v₁ x.1
  obtain ⟨b, hb, hxb⟩ := exists_pole_ne v₃ x.2
  exact ⟨_, pairChart_mem (a, b), _, mem_pairChart_source.2 ⟨hxa, hxb⟩,
    isLinearIn_pairChart v₁ v₃ (u := (a, b)) ha hb⟩

theorem isMIntegralCurve_prodFlow (x : S1S3) :
    IsMIntegralCurve (fun t => prodFlow v₁ v₃ t x) (prodField v₁ v₃) :=
  (velocity_of_linearCharts (prodFlow_zero v₁ v₃) (linearCharts_prod v₁ v₃)).1 x

theorem contMDiff_prodFun : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (prodFun v₁ v₃) := by
  intro x
  have hs : ∀ {m : ℕ} (a : Sn m) (F : Sn m → ℝ), ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ F →
      ContDiff ℝ ∞ (F ∘ (stereo a).symm) := fun a F hF =>
    contMDiff_iff_contDiff.1 (hF.comp (contMDiffOn_univ.1
      ((contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem a)).mono fun y _ => by simp [stereo])))
  set u : S1S3 := (-x.1, -x.2)
  have hg : ContDiff ℝ ∞ fun y : E4 =>
      (sphereFun v₁ 30 ∘ (stereo u.1).symm) (pairCoord.symm y).1 +
        (sphereFun v₃ 60 ∘ (stereo u.2).symm) (pairCoord.symm y).2 :=
    ((hs u.1 _ (contMDiff_sphereFun v₁ 30)).comp (contDiff_fst.comp pairCoord.symm.contDiff)).add
      ((hs u.2 _ (contMDiff_sphereFun v₃ 60)).comp (contDiff_snd.comp pairCoord.symm.contDiff))
  refine (hg.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas (pairChart_mem u)
    (mem_chart_source E4 x))).congr_of_eventuallyEq ?_
  filter_upwards [(pairChart u).open_source.mem_nhds (mem_chart_source E4 x)] with y hy
  obtain ⟨h1, h2⟩ := mem_pairChart_source.1 hy
  show prodFun v₁ v₃ y = _
  simp only [Function.comp_apply, pairChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    stereo_left_inv h1, stereo_left_inv h2]
  rfl

/-- The four pairs of poles. -/
def poles : Set S1S3 := {x | (x.1 = v₁ ∨ x.1 = -v₁) ∧ (x.2 = v₃ ∨ x.2 = -v₃)}

/-- On `S¹ × S³` the dilations are the flow of a pseudo-gradient whose zeros are the pairs of
poles, of index zero, one, three and four. -/
theorem prod_pseudoGradient :
    IsPseudoGradient 4 (prodFun v₁ v₃) (prodField v₁ v₃) ∧
      {p | prodField v₁ v₃ p = 0} = poles v₁ v₃ ∧
      morseIndexB (𝓡 4) (prodFun v₁ v₃) (-v₁, -v₃) = 0 ∧
      morseIndexB (𝓡 4) (prodFun v₁ v₃) (v₁, -v₃) = 1 ∧
      morseIndexB (𝓡 4) (prodFun v₁ v₃) (-v₁, v₃) = 3 ∧
      morseIndexB (𝓡 4) (prodFun v₁ v₃) (v₁, v₃) = 4 := by
  have hpole : ∀ {m : ℕ} {v p : Sn m}, p = v ∨ p = -v → -p = v ∨ -p = -v := fun {m v p} h => by
    rcases h with rfl | rfl <;> simp
  have hcard : ∀ a b : ℝ, {i : Fin 4 | (![a, b, b, b] : Fin 4 → ℝ) i < 0}.ncard =
      (if a < 0 then 1 else 0) + (if b < 0 then 3 else 0) := fun a b => by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb]
  refine And.imp id (And.imp id fun h3 => ⟨?_, ?_, ?_, ?_⟩) (isPseudoGradient_of_linearCharts
    (φ := prodFlow v₁ v₃) (f := prodFun v₁ v₃) (Z := poles v₁ v₃)
    (fun p => pairWeight v₁ v₃ (-p.1, -p.2)) (prodFlow_zero v₁ v₃) (linearCharts_prod v₁ v₃)
    (contMDiff_prodFun v₁ v₃) (fun x hx => ?_) fun p hp => ?_)
  · rw [h3 (-v₁, -v₃) ⟨Or.inr rfl, Or.inr rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, not_lt.2 zero_le_one]
  · rw [h3 (v₁, -v₃) ⟨Or.inl rfl, Or.inr rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, (self_ne_neg v₁).symm, not_lt.2 zero_le_one]
  · rw [h3 (-v₁, v₃) ⟨Or.inr rfl, Or.inl rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, (self_ne_neg v₃).symm, not_lt.2 zero_le_one]
  · rw [h3 (v₁, v₃) ⟨Or.inl rfl, Or.inl rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, (self_ne_neg v₁).symm, (self_ne_neg v₃).symm]
  · obtain ⟨d1, hd1, hd1', hder1⟩ := hasDerivAt_sphereFun v₁ (K := 30) (by norm_num) x.1
    obtain ⟨d3, hd3, hd3', hder3⟩ := hasDerivAt_sphereFun v₃ (K := 60) (by norm_num) x.2
    refine ⟨d1 + d3, ?_, hder1.add hder3⟩
    by_cases h1 : x.1 = v₁ ∨ x.1 = -v₁
    · have h3 : ¬(x.2 = v₃ ∨ x.2 = -v₃) := fun h => hx ⟨h1, h⟩
      exact add_pos_of_nonneg_of_pos hd1 (hd3' (fun h => h3 (Or.inl h)) fun h => h3 (Or.inr h))
    · exact add_pos_of_pos_of_nonneg (hd1' (fun h => h1 (Or.inl h)) fun h => h1 (Or.inr h)) hd3
  · obtain ⟨hp1, hp3⟩ := hp
    have hsign : ∀ {m : ℕ} (v a : Sn m), poleSign v a = 1 ∨ poleSign v a = -1 := fun v a => by
      unfold poleSign; split_ifs <;> simp
    refine ⟨fun i => by fin_cases i <;> exact hsign _ _,
      ?_, isLinearIn_pairChart v₁ v₃ (hpole hp1) (hpole hp3), ?_⟩
    · show pairCoord (stereo (-p.1) p.1, stereo (-p.2) p.2) = 0
      rw [stereo_self, stereo_self]
      exact map_zero pairCoord
    · filter_upwards [(continuous_fst.tendsto p).eventually (sphereFun_eventuallyEq v₁ 30 hp1),
        (continuous_snd.tendsto p).eventually (sphereFun_eventuallyEq v₃ 60 hp3)] with x h1 h3
      show sphereFun v₁ 30 x.1 + sphereFun v₃ 60 x.2 = prodFun v₁ v₃ p +
        ∑ i, pairWeight v₁ v₃ (-p.1, -p.2) i * pairCoord (stereo (-p.1) x.1, stereo (-p.2) x.2) i ^ 2
      rw [h1, h3]
      simp [prodFun, pairWeight, pairCoord, Fin.sum_univ_four, Fin.sum_univ_three]
      ring

end Manifold.HandleModels

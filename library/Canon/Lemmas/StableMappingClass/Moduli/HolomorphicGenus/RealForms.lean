/-
Closed real forms on a Riemann surface, read through their coefficients of type (1, 0).
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms

/-!
# Real primitives of coefficient families

A closed real one-form is locally `dF` with `F` real, and is determined by the family of its
coefficients `∂F` in the charts.  So closed real forms are the families of coefficients which are
locally `∂` of smooth real functions.

## Main definitions

* `StableMappingClass.Moduli.IsRealPrimitive a W F`: `a = ∂F` on the open set `W`.
* `StableMappingClass.Moduli.realClosedForms X`: the families with local real primitives.

## Main results

* `StableMappingClass.Moduli.exists_realClosedForm_of_local`: gluing local primitives.
* `StableMappingClass.Moduli.IsRealPrimitive.eventually_sub_eq`: primitives differ by constants.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The real function `F` read in a chart, with values in `ℂ`. -/
abbrev chartReading (F : X → ℝ) (e : OpenPartialHomeomorph X ℂ) : ℂ → ℂ :=
  fun w => (F (e.symm w) : ℂ)

/-- The coefficient family `a` is `∂F` on the open set `W`, for the smooth real function `F`. -/
structure IsRealPrimitive (a : atlas ℂ X → ℂ → ℂ) (W : Set X) (F : X → ℝ) : Prop where
  isOpen : IsOpen W
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F W
  eq_wirtinger : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∈ W →
    a e z = wirtinger (chartReading F e.1) z

section Smooth

variable [RiemannSurface X] {W : Set X} {F G : X → ℝ}

/-- A function smooth on an open set is smooth in every chart. -/
theorem contDiffAt_chartReading (hW : IsOpen W) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F W)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {z : ℂ} (hz : z ∈ e.target)
    (hzW : e.symm z ∈ W) :
    ContDiffAt ℝ ∞ (F ∘ e.symm) z ∧ DifferentiableAt ℝ (chartReading F e) z := by
  have h : ContDiffAt ℝ ∞ (F ∘ e.symm) z := contMDiffAt_iff_contDiffAt.1
    ((hF.contMDiffAt (hW.mem_nhds hzW)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hz))
  exact ⟨h, Complex.ofRealCLM.differentiableAt.comp z (h.differentiableAt (by simp))⟩

/-- `∂` of a reading transforms as a form of type `(1, 0)`. -/
theorem wirtinger_chartReading_change (hW : IsOpen W)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F W) {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ atlas ℂ X) (he' : e' ∈ atlas ℂ X) {z : ℂ} (hz : z ∈ (e'.symm ≫ₕ e).source)
    (hzW : e'.symm z ∈ W) :
    wirtinger (chartReading F e') z =
      wirtinger (chartReading F e) ((e'.symm ≫ₕ e) z) * deriv (e'.symm ≫ₕ e) z := by
  have hT := (e'.symm ≫ₕ e).map_source hz
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hz
  have hval : e.symm ((e'.symm ≫ₕ e) z) = e'.symm z := e.left_inv hz.2
  have hdT := differentiableAt_transition (⟨e, he⟩ : atlas ℂ X) ⟨e', he'⟩ (z := z) (by
    simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] using hz)
  rw [← (wirtinger_comp_holomorphic (contDiffAt_chartReading hW hF he
    (e.map_source hz.2) (by rw [show e (e'.symm z) = (e'.symm ≫ₕ e) z from rfl, hval]; exact hzW)).2
    hdT).1]
  refine (wirtinger_congr ?_).1
  filter_upwards [(e'.symm ≫ₕ e).open_source.mem_nhds (by
    simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] using hz)] with w hw
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hw
  show (F (e'.symm w) : ℂ) = F (e.symm ((e'.symm ≫ₕ e) w))
  rw [show (e'.symm ≫ₕ e) w = e (e'.symm w) from rfl, e.left_inv hw.2]

/-- A real function with `∂ = 0` at a point has derivative zero there. -/
theorem fderiv_eq_zero_of_wirtinger_eq_zero {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (h : wirtinger (fun w => (f w : ℂ)) z = 0) : fderiv ℝ f z = 0 := by
  have hd : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  have hbar : wirtingerBar (fun w => (f w : ℂ)) z = 0 := by
    have h1 := (wirtinger_conj hd).2
    simp only [Complex.conj_ofReal, h, map_zero] at h1
    exact h1
  ext v
  have h2 := fderiv_apply_eq (fun w => (f w : ℂ)) z v
  rw [h, hbar, zero_mul, zero_mul, add_zero] at h2
  have h3 : fderiv ℝ (fun w => (f w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ f z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simpa [h3] using h2

/-- Functions with the same `∂` near a point differ by a constant near it. -/
theorem eventually_sub_eq_of_wirtinger_eq (hW : IsOpen W)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F W) (hG : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G W)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {x : X} (hxe : x ∈ e.source)
    (hxW : x ∈ W)
    (h : ∀ z ∈ e.target, e.symm z ∈ W →
      wirtinger (chartReading F e) z = wirtinger (chartReading G e) z) :
    ∀ᶠ y in 𝓝 x, F y - G y = F x - G x := by
  have hS : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
  have hxS : e x ∈ e.target ∩ e.symm ⁻¹' W := ⟨e.map_source hxe, by
    rw [mem_preimage, e.left_inv hxe]; exact hxW⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS _ hxS
  have hd : ∀ w ∈ Metric.ball (e x) r,
      DifferentiableAt ℝ (fun u => F (e.symm u) - G (e.symm u)) w ∧
        fderiv ℝ (fun u => F (e.symm u) - G (e.symm u)) w = 0 := fun w hw => by
    have h1 := contDiffAt_chartReading hW hF he (hball hw).1 (hball hw).2
    have h2 := contDiffAt_chartReading hW hG he (hball hw).1 (hball hw).2
    have h3 : DifferentiableAt ℝ (fun u => F (e.symm u) - G (e.symm u)) w :=
      (h1.1.differentiableAt (by simp)).sub (h2.1.differentiableAt (by simp))
    refine ⟨h3, fderiv_eq_zero_of_wirtinger_eq_zero h3 ?_⟩
    have h4 : (fun u => ((F (e.symm u) - G (e.symm u) : ℝ) : ℂ)) =
        fun u => chartReading F e u + (-1 : ℂ) * chartReading G e u := by
      funext u; push_cast; ring
    rw [h4, (wirtinger_add h1.2 (h2.2.const_mul _)).1, (wirtinger_const_mul _ h2.2).1,
      h w (hball hw).1 (hball hw).2]
    ring
  have hcont : e ⁻¹' Metric.ball (e x) r ∈ 𝓝 x :=
    (e.continuousAt hxe).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hcont, e.open_source.mem_nhds hxe] with y hy hye
  have := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (e x) r).isPreconnected
    (fun w hw => (hd w hw).1.differentiableWithinAt) (fun w hw => (hd w hw).2) hy
    (Metric.mem_ball_self hr)
  simpa [e.left_inv hye, e.left_inv hxe] using this

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Functions equal near a point have equal `∂` there. -/
theorem wirtinger_chartReading_congr {e : OpenPartialHomeomorph X ℂ} {z : ℂ} (hz : z ∈ e.target)
    {c : ℝ} (h : ∀ᶠ y in 𝓝 (e.symm z), F y - G y = c)
    (hG : DifferentiableAt ℝ (chartReading G e) z) :
    wirtinger (chartReading F e) z = wirtinger (chartReading G e) z := by
  have h' : chartReading F e =ᶠ[𝓝 z] fun w => chartReading G e w + (c : ℂ) := by
    filter_upwards [(e.continuousAt_symm hz).eventually h] with w hw
    show (F (e.symm w) : ℂ) = G (e.symm w) + c
    rw [← hw]; push_cast; ring
  rw [(wirtinger_congr h').1, (wirtinger_add hG (differentiableAt_const _)).1,
    (wirtinger_of_differentiableAt (differentiableAt_const _)).1, deriv_const, add_zero]

end Smooth

variable {a b : atlas ℂ X → ℂ → ℂ} {W W' : Set X} {F G : X → ℝ}

/-- A primitive on an open set is one on every smaller open set. -/
theorem IsRealPrimitive.mono (h : IsRealPrimitive a W F) (hW' : IsOpen W') (hsub : W' ⊆ W) :
    IsRealPrimitive a W' F :=
  ⟨hW', h.contMDiffOn.mono hsub, fun e z hz hzW => h.eq_wirtinger e z hz (hsub hzW)⟩

variable [RiemannSurface X]

/-- Primitives add. -/
theorem IsRealPrimitive.add (ha : IsRealPrimitive a W F) (hb : IsRealPrimitive b W' G) :
    IsRealPrimitive (a + b) (W ∩ W') fun y => F y + G y := by
  refine ⟨ha.isOpen.inter hb.isOpen,
    (ha.contMDiffOn.mono inter_subset_left).add (hb.contMDiffOn.mono inter_subset_right),
    fun e z hz hzW => ?_⟩
  have h : chartReading (fun y => F y + G y) e.1 =
      fun w => chartReading F e.1 w + chartReading G e.1 w := by
    funext w; simp [chartReading]
  rw [h, (wirtinger_add (contDiffAt_chartReading ha.isOpen ha.contMDiffOn e.2 hz hzW.1).2
    (contDiffAt_chartReading hb.isOpen hb.contMDiffOn e.2 hz hzW.2).2).1,
    ← ha.eq_wirtinger e z hz hzW.1, ← hb.eq_wirtinger e z hz hzW.2]
  rfl

/-- Primitives are multiplied by real numbers. -/
theorem IsRealPrimitive.const_smul (ha : IsRealPrimitive a W F) (c : ℝ) :
    IsRealPrimitive (c • a) W fun y => c * F y := by
  refine ⟨ha.isOpen, contMDiffOn_const.mul ha.contMDiffOn, fun e z hz hzW => ?_⟩
  have h : chartReading (fun y => c * F y) e.1 = fun w => (c : ℂ) * chartReading F e.1 w := by
    funext w; simp [chartReading]
  rw [h, (wirtinger_const_mul _ (contDiffAt_chartReading ha.isOpen ha.contMDiffOn e.2 hz hzW).2).1,
    ← ha.eq_wirtinger e z hz hzW]
  simp [Pi.smul_apply, Complex.real_smul]

/-- Two primitives of one family differ by a constant near each point. -/
theorem IsRealPrimitive.eventually_sub_eq (hF : IsRealPrimitive a W F)
    (hG : IsRealPrimitive a W' G) {x : X} (hx : x ∈ W) (hx' : x ∈ W') :
    ∀ᶠ y in 𝓝 x, F y - G y = F x - G x :=
  eventually_sub_eq_of_wirtinger_eq (hF.isOpen.inter hG.isOpen)
    (hF.contMDiffOn.mono inter_subset_left) (hG.contMDiffOn.mono inter_subset_right)
    (chart_mem_atlas ℂ x) (mem_chart_source ℂ x) ⟨hx, hx'⟩ fun z hz hzW => by
      rw [← hF.eq_wirtinger ⟨_, chart_mem_atlas ℂ x⟩ z hz hzW.1,
        ← hG.eq_wirtinger ⟨_, chart_mem_atlas ℂ x⟩ z hz hzW.2]

variable (X) in
/-- The closed real forms: the families of coefficients with local real primitives. -/
def realClosedForms : Submodule ℝ (atlas ℂ X → ℂ → ℂ) where
  carrier := {a | (∀ e : atlas ℂ X, EqOn (a e) 0 e.1.targetᶜ) ∧
    ∀ x, ∃ W F, x ∈ W ∧ IsRealPrimitive a W F}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, fun x => ?_⟩
    refine ⟨univ, fun _ => 0, mem_univ x, ⟨isOpen_univ, contMDiffOn_const, fun e z _ _ => ?_⟩⟩
    show (0 : ℂ) = wirtinger (fun _ => ((0 : ℝ) : ℂ)) z
    rw [(wirtinger_of_differentiableAt (differentiableAt_const _)).1, deriv_const]
  add_mem' {a b} ha hb := by
    refine ⟨fun e z hz => by simp [ha.1 e hz, hb.1 e hz], fun x => ?_⟩
    obtain ⟨W, F, hx, hF⟩ := ha.2 x
    obtain ⟨W', G, hx', hG⟩ := hb.2 x
    exact ⟨W ∩ W', _, ⟨hx, hx'⟩, hF.add hG⟩
  smul_mem' c a ha := by
    refine ⟨fun e z hz => by simp [ha.1 e hz], fun x => ?_⟩
    obtain ⟨W, F, hx, hF⟩ := ha.2 x
    exact ⟨_, _, hx, hF.const_smul c⟩

/-- Closed real forms transform as forms of type `(1, 0)`. -/
theorem realClosedForms_change (ha : a ∈ realClosedForms X) (e e' : atlas ℂ X) {z : ℂ}
    (hz : z ∈ (e'.1.symm ≫ₕ e.1).source) :
    a e' z = a e ((e'.1.symm ≫ₕ e.1) z) * deriv (e'.1.symm ≫ₕ e.1) z := by
  obtain ⟨W, F, hxW, hF⟩ := ha.2 (e'.1.symm z)
  have hT := (e'.1.symm ≫ₕ e.1).map_source hz
  have hz' := hz
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage] at hz'
  have hval : e.1.symm ((e'.1.symm ≫ₕ e.1) z) = e'.1.symm z := e.1.left_inv hz'.2
  have hTt : (e'.1.symm ≫ₕ e.1) z ∈ e.1.target := e.1.map_source hz'.2
  rw [hF.eq_wirtinger e' z hz'.1 hxW, hF.eq_wirtinger e _ hTt (by rw [hval]; exact hxW)]
  exact wirtinger_chartReading_change hF.isOpen hF.contMDiffOn e.2 e'.2 hz hxW

omit [RiemannSurface X] in
/-- `∂H` of a smooth real function has the primitive `H`. -/
theorem isRealPrimitive_del {H : X → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    IsRealPrimitive (del fun x => (H x : ℂ)) univ H :=
  ⟨isOpen_univ, hH.contMDiffOn, fun _ _ hz _ => indicator_of_mem hz _⟩

/-- `∂H` is a closed real form. -/
theorem del_mem_realClosedForms {H : X → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    (del fun x => (H x : ℂ)) ∈ realClosedForms X :=
  ⟨fun _ _ hz => indicator_of_notMem hz _, fun x => ⟨_, _, mem_univ x, isRealPrimitive_del hH⟩⟩

/-- A closed real form with a global primitive is exact. -/
theorem eq_del (ha : a ∈ realClosedForms X) {H : X → ℝ} (h : IsRealPrimitive a univ H) :
    a = del fun x => (H x : ℂ) := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · rw [del, indicator_of_mem hz, h.eq_wirtinger e z hz (mem_univ _)]
    rfl
  · rw [del, indicator_of_notMem hz, ha.1 e hz, Pi.zero_apply]

/-- Local functions that differ by local constants glue to a closed real form. -/
theorem exists_realClosedForm_of_local {κ : Type*} (W : κ → Set X) (F : κ → X → ℝ)
    (hW : ∀ i, IsOpen (W i)) (hcov : ∀ x, ∃ i, x ∈ W i)
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (F i) (W i))
    (hcompat : ∀ i j x, x ∈ W i → x ∈ W j → ∀ᶠ y in 𝓝 x, F i y - F j y = F i x - F j x) :
    ∃ a ∈ realClosedForms X, ∀ i, IsRealPrimitive a (W i) (F i) := by
  classical
  choose idx hidx using hcov
  let a : atlas ℂ X → ℂ → ℂ := fun e => e.1.target.indicator fun z =>
    wirtinger (chartReading (F (idx (e.1.symm z))) e.1) z
  have hprim : ∀ i, IsRealPrimitive a (W i) (F i) := fun i => ⟨hW i, hF i, fun e z hz hzi => by
    rw [show a e z = _ from indicator_of_mem hz _]
    exact wirtinger_chartReading_congr hz (hcompat _ i _ (hidx _) hzi)
      (contDiffAt_chartReading (hW i) (hF i) e.2 hz hzi).2⟩
  exact ⟨a, ⟨fun _ _ hz => indicator_of_notMem hz _,
    fun x => ⟨_, _, hidx x, hprim (idx x)⟩⟩, hprim⟩

end StableMappingClass.Moduli

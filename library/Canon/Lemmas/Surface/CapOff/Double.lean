/-
The double of a regular sublevel set of a function on a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.SurfaceComplexStructure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The double of a regular sublevel set

Let `h` be a smooth function on a Riemann surface `S` and `c` a regular value of `h` with compact
sublevel set `h ≤ c`.  The pairs `(p, t)` with `t² = c - h p` form a compact surface, two copies
of the sublevel set joined along the level.  The coordinates of `S` on the sheet `t > 0`, their
conjugates on the sheet `t < 0`, and `t` with a coordinate along the level at its edge orient it,
so it is a Riemann surface; its structure can be chosen to be that of `S` on the part of the
upper sheet where `h < a`, for any `a < c`.

## Main results

* `Surface.CapOff.exists_double`: the double with the section of `h < a`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Surface.CapOff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The differential of `h`, read in the chart at `p`, is not zero at `p`. -/
def IsRegularPoint (h : S → ℝ) (p : S) : Prop :=
  fderiv ℝ (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0

/-- The double of the sublevel set `h ≤ c`. -/
abbrev Double (h : S → ℝ) (c : ℝ) : Type _ :=
  {x : S × ℝ // x.2 ^ 2 = c - h x.1}

/-- The determinant of a real linear map of the plane. -/
theorem det_complex_eq (T : ℂ →L[ℝ] ℂ) :
    T.det = (T 1).re * (T Complex.I).im - (T 1).im * (T Complex.I).re := by
  show LinearMap.det (T : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]
  ring

theorem det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) B

/-- The real Jacobian of a complex differentiable map is the squared norm of its derivative. -/
theorem det_fderiv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).det = Complex.normSq (deriv f z) := by
  rw [(hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv, det_complex_eq]
  simp [Complex.normSq_apply]

theorem mem_symm_trans {X : Type*} [TopologicalSpace X] {e e' : OpenPartialHomeomorph X ℂ}
    {p : X} (hp : p ∈ e.source) (hp' : p ∈ e'.source) : e p ∈ (e.symm ≫ₕ e').source := by
  refine ⟨e.map_source hp, ?_⟩
  show e.symm (e p) ∈ e'.source
  rw [e.left_inv hp]
  exact hp'

variable [RiemannSurface S]

/-- A change of charts is complex differentiable with positive Jacobian. -/
theorem chartChange {e e' : OpenPartialHomeomorph S ℂ} (he : e ∈ atlas ℂ S)
    (he' : e' ∈ atlas ℂ S) {p : S} (hp : p ∈ e.source) (hp' : p ∈ e'.source) :
    DifferentiableAt ℂ (e' ∘ e.symm) (e p) ∧ 0 < (fderiv ℝ (e' ∘ e.symm) (e p)).det := by
  have hd : ∀ {f f' : OpenPartialHomeomorph S ℂ}, f ∈ atlas ℂ S → f' ∈ atlas ℂ S →
      p ∈ f.source → p ∈ f'.source → DifferentiableAt ℂ (f' ∘ f.symm) (f p) := by
    intro f f' hf hf' hpf hpf'
    have hmem := mem_symm_trans hpf hpf'
    have h := ((contDiffGroupoid ω 𝓘(ℂ)).compatible hf hf').1
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id] at h
    exact (h.contDiffAt ((f.symm ≫ₕ f').open_source.mem_nhds hmem)).differentiableAt (by simp)
  refine ⟨hd he he' hp hp', ?_⟩
  rw [det_fderiv_of_differentiableAt (hd he he' hp hp')]
  refine lt_of_le_of_ne (Complex.normSq_nonneg _) fun h0 => ?_
  have hz : deriv (e' ∘ e.symm) (e p) = 0 := Complex.normSq_eq_zero.1 h0.symm
  have h1 := (hd he he' hp hp').hasDerivAt
  have h2 : HasDerivAt (e ∘ e'.symm) (deriv (e ∘ e'.symm) (e' p))
      ((e' ∘ e.symm) (e p)) := by
    rw [show (e' ∘ e.symm) (e p) = e' p from congrArg e' (e.left_inv hp)]
    exact (hd he' he hp' hp).hasDerivAt
  have hev : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e p)] id := by
    filter_upwards [(e.symm ≫ₕ e').open_source.mem_nhds (mem_symm_trans hp hp')] with u hu
    show e (e'.symm (e' (e.symm u))) = u
    rw [e'.left_inv (show e.symm u ∈ e'.source from hu.2), e.right_inv hu.1]
  have h3 := ((h2.comp (e p) h1).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (e p))
  rw [hz, mul_zero] at h3
  exact zero_ne_one h3

variable {h : S → ℝ}

theorem contDiffOn_comp_symm (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ atlas ℂ S) :
    ContDiffOn ℝ ∞ (h ∘ e.symm) e.target :=
  contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))

/-- Regular points form an open set. -/
theorem eventually_isRegularPoint (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) {p : S}
    (hp : IsRegularPoint h p) : ∀ᶠ q in 𝓝 p, IsRegularPoint h q := by
  set e := chartAt ℂ p
  have hep : p ∈ e.source := mem_chart_source ℂ p
  have hcd := contDiffOn_comp_symm hh (chart_mem_atlas ℂ p)
  have hcont : ContinuousAt (fderiv ℝ (h ∘ e.symm)) (e p) :=
    (hcd.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
      (e.open_target.mem_nhds (e.map_source hep))
  filter_upwards [e.open_source.mem_nhds hep,
    (e.continuousAt hep).eventually (hcont.eventually_ne hp)] with q hq hne
  intro h0
  apply hne
  set f := chartAt ℂ q
  have hfq : q ∈ f.source := mem_chart_source ℂ q
  have hq' : (f ∘ e.symm) (e q) = f q := congrArg f (e.left_inv hq)
  have hev : h ∘ e.symm =ᶠ[𝓝 (e q)] (h ∘ f.symm) ∘ (f ∘ e.symm) := by
    filter_upwards [(e.symm ≫ₕ f).open_source.mem_nhds (mem_symm_trans hq hfq)] with u hu
    exact congrArg h (f.left_inv hu.2).symm
  have hd1 : DifferentiableAt ℝ (h ∘ f.symm) ((f ∘ e.symm) (e q)) := by
    rw [hq']
    exact ((contDiffOn_comp_symm hh (chart_mem_atlas ℂ q)).contDiffAt
      (f.open_target.mem_nhds (f.map_source hfq))).differentiableAt (by simp)
  have hd2 := (chartChange (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ q) hq hfq).1.restrictScalars ℝ
  rw [hev.fderiv_eq, fderiv_comp _ hd1 hd2, hq', h0, ContinuousLinearMap.zero_comp]

variable (h) in
/-- A coordinate on the double: `coord` on the open set `dom` of `S × ℝ`, with inverse `param`. -/
structure DoubleChart (c a : ℝ) where
  /-- The open set of `S × ℝ` of the coordinate. -/
  dom : Set (S × ℝ)
  /-- The coordinate. -/
  coord : S × ℝ → ℂ
  /-- The values of the coordinate. -/
  range' : Set ℂ
  /-- The inverse of the coordinate. -/
  param : ℂ → S × ℝ
  isOpen_dom : IsOpen dom
  isOpen_range : IsOpen range'
  param_mem : ∀ z ∈ range', param z ∈ dom ∧ (param z).2 ^ 2 = c - h (param z).1
  coord_mem : ∀ x ∈ dom, x.2 ^ 2 = c - h x.1 → coord x ∈ range'
  coord_param : ∀ z ∈ range', coord (param z) = z
  param_coord : ∀ x ∈ dom, x.2 ^ 2 = c - h x.1 → param (coord x) = x
  contMDiffOn_coord : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ coord dom
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ param range'
  sign : ∀ z ∈ range', (param z).2 ≠ 0 →
    0 < (param z).2 * (fderiv ℝ (fun w => chartAt ℂ (param z).1 (param w).1) z).det
  frequently_ne : ∀ z ∈ range', ∃ᶠ w in 𝓝 z, (param w).2 ≠ 0
  upper : ∀ x ∈ dom, 0 < x.2 → h x.1 < a → ∃ φ ∈ atlas ℂ S,
    (∀ y ∈ dom, y.1 ∈ φ.source ∧ coord y = φ y.1) ∧ ∀ z ∈ range', (param z).1 = φ.symm z

namespace DoubleChart

variable {c a : ℝ} (C C' : DoubleChart h c a)

omit [RiemannSurface S] in
theorem continuousOn_coord : ContinuousOn C.coord C.dom :=
  C.contMDiffOn_coord.continuousOn

open Classical in
/-- The coordinate as a chart of the double; `x₀` is the value off the range. -/
def chart (x₀ : Double h c) : OpenPartialHomeomorph (Double h c) ℂ where
  toFun x := C.coord x.1
  invFun z := if hz : z ∈ C.range' then ⟨C.param z, (C.param_mem z hz).2⟩ else x₀
  source := {x | x.1 ∈ C.dom}
  target := C.range'
  map_source' x hx := C.coord_mem _ hx x.2
  map_target' z hz := by
    simp only [dif_pos hz, mem_ofPred_eq]
    exact (C.param_mem z hz).1
  left_inv' x hx := by
    simp only [dif_pos (C.coord_mem _ hx x.2)]
    exact Subtype.ext (C.param_coord _ hx x.2)
  right_inv' z hz := by
    simp only [dif_pos hz]
    exact C.coord_param z hz
  open_source := C.isOpen_dom.preimage continuous_subtype_val
  open_target := C.isOpen_range
  continuousOn_toFun := C.continuousOn_coord.comp continuous_subtype_val.continuousOn fun _ hx => hx
  continuousOn_invFun := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine C.contMDiffOn_param.continuousOn.congr fun z hz => ?_
    simp [dif_pos hz]

omit [RiemannSurface S] in
theorem chart_symm_val (x₀ : Double h c) {z : ℂ} (hz : z ∈ C.range') :
    ((C.chart x₀).symm z).1 = C.param z := by
  classical
  show (if hz : z ∈ C.range' then (⟨C.param z, (C.param_mem z hz).2⟩ : Double h c) else x₀).1 = _
  rw [dif_pos hz]

omit [RiemannSurface S] in
theorem mem_transition (x₀ y₀ : Double h c) {z : ℂ}
    (hz : z ∈ ((C.chart x₀).symm.trans (C'.chart y₀)).source) :
    z ∈ C.range' ∧ C.param z ∈ C'.dom := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨h1, ?_⟩
  have h2' : ((C.chart x₀).symm z).1 ∈ C'.dom := h2
  rwa [C.chart_symm_val x₀ h1] at h2'

omit [RiemannSurface S] in
theorem transition_eq (x₀ y₀ : Double h c) {z : ℂ} (hz : z ∈ C.range') :
    (C'.chart y₀ ∘ (C.chart x₀).symm) z = C'.coord (C.param z) :=
  congrArg C'.coord (C.chart_symm_val x₀ hz)

omit [RiemannSurface S] in
theorem contDiffOn_transition (x₀ y₀ : Double h c) :
    ContDiffOn ℝ ∞ (C'.chart y₀ ∘ (C.chart x₀).symm)
      ((C.chart x₀).symm.trans (C'.chart y₀)).source := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (C'.coord ∘ C.param)
      ((C.chart x₀).symm.trans (C'.chart y₀)).source :=
    C'.contMDiffOn_coord.comp (C.contMDiffOn_param.mono fun z hz => hz.1)
      fun z hz => (C.mem_transition C' x₀ y₀ hz).2
  exact (contMDiffOn_iff_contDiffOn.1 h1).congr fun z hz => C.transition_eq C' x₀ y₀ hz.1

/-- The charts of the double change with positive Jacobian. -/
theorem det_transition_pos (x₀ y₀ : Double h c) :
    ∀ z ∈ ((C.chart x₀).symm.trans (C'.chart y₀)).source,
      0 < (fderiv ℝ (C'.chart y₀ ∘ (C.chart x₀).symm) z).det := by
  set W := ((C.chart x₀).symm.trans (C'.chart y₀)).source
  set T := C'.chart y₀ ∘ (C.chart x₀).symm with hT
  have hW : IsOpen W := OpenPartialHomeomorph.open_source _
  have hTd : ∀ z ∈ W, DifferentiableAt ℝ T z := fun z hz =>
    ((C.contDiffOn_transition C' x₀ y₀).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
  -- the Jacobian does not vanish
  have hne : ∀ z ∈ W, (fderiv ℝ T z).det ≠ 0 := by
    intro z hz
    set U := C.chart x₀ ∘ (C'.chart y₀).symm
    have hTz : T z ∈ ((C'.chart y₀).symm.trans (C.chart x₀)).source := by
      refine ⟨(C'.chart y₀).map_source hz.2, ?_⟩
      show (C'.chart y₀).symm (C'.chart y₀ ((C.chart x₀).symm z)) ∈ (C.chart x₀).source
      rw [(C'.chart y₀).left_inv (show (C.chart x₀).symm z ∈ (C'.chart y₀).source from hz.2)]
      exact (C.chart x₀).map_target hz.1
    have hU : DifferentiableAt ℝ U (T z) := ((C'.contDiffOn_transition C y₀ x₀).contDiffAt
      ((OpenPartialHomeomorph.open_source _).mem_nhds hTz)).differentiableAt (by simp)
    have hev : U ∘ T =ᶠ[𝓝 z] id := by
      filter_upwards [hW.mem_nhds hz] with u hu
      show C.chart x₀ ((C'.chart y₀).symm (C'.chart y₀ ((C.chart x₀).symm u))) = u
      rw [(C'.chart y₀).left_inv (show (C.chart x₀).symm u ∈ (C'.chart y₀).source from hu.2)]
      exact (C.chart x₀).right_inv hu.1
    have h1 := fderiv_comp z hU (hTd z hz)
    rw [hev.fderiv_eq, fderiv_id] at h1
    intro h0
    have h2 := congrArg ContinuousLinearMap.det h1
    rw [det_comp, h0, mul_zero] at h2
    exact one_ne_zero ((LinearMap.det_id).symm.trans h2)
  -- it is positive off the edge
  have hoff : ∀ z ∈ W, (C.param z).2 ≠ 0 → 0 < (fderiv ℝ T z).det := by
    intro z hz ht
    obtain ⟨hzr, hzd⟩ := C.mem_transition C' x₀ y₀ hz
    have hsq := (C.param_mem z hzr).2
    have hTz : T z = C'.coord (C.param z) := C.transition_eq C' x₀ y₀ hzr
    have hw : T z ∈ C'.range' := by rw [hTz]; exact C'.coord_mem _ hzd hsq
    have hp : C'.param (T z) = C.param z := by rw [hTz]; exact C'.param_coord _ hzd hsq
    set φ := chartAt ℂ (C.param z).1
    have hs' := C'.sign (T z) hw (by rw [hp]; exact ht)
    rw [hp] at hs'
    have hs := C.sign z hzr ht
    set f' : ℂ → ℂ := fun w => φ (C'.param w).1
    have hf' : DifferentiableAt ℝ f' (T z) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f' (T z) := by
        refine ContMDiffAt.comp (T z) ?_ (contMDiffAt_fst.comp (T z)
          (C'.contMDiffOn_param.contMDiffAt (C'.isOpen_range.mem_nhds hw)))
        rw [show (C'.param (T z)).1 = (C.param z).1 by rw [hp]]
        exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).contMDiffAt
          ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ _))
      exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
    have hev : (fun w => φ (C.param w).1) =ᶠ[𝓝 z] f' ∘ T := by
      filter_upwards [hW.mem_nhds hz] with u hu
      obtain ⟨hur, hud⟩ := C.mem_transition C' x₀ y₀ hu
      show φ (C.param u).1 = φ (C'.param (T u)).1
      rw [hT, C.transition_eq C' x₀ y₀ hur, C'.param_coord _ hud (C.param_mem u hur).2]
    rw [hev.fderiv_eq, fderiv_comp z hf' (hTd z hz), det_comp, ← mul_assoc] at hs
    exact pos_of_mul_pos_right hs hs'.le
  -- and so everywhere
  intro z hz
  refine lt_of_le_of_ne ?_ (hne z hz).symm
  have hcont : ContinuousAt (fun u => (fderiv ℝ T u).det) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (((C.contDiffOn_transition C' x₀ y₀).continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt
        (hW.mem_nhds hz))
  by_contra! hlt
  obtain ⟨u, hu1, hu2, hu3⟩ := ((C.frequently_ne z hz.1).and_eventually
    ((hcont.eventually_lt_const hlt).and (hW.mem_nhds hz))).exists
  exact absurd (hoff u hu3 hu1) (not_lt.2 hu2.le)

end DoubleChart

/-- The coordinates on the two sheets: a chart of `S` followed by a linear map `L`, on the sheet
where `ε t > 0`. -/
def sheetChart (c a : ℝ) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ atlas ℂ S) (ε : ℝ) (L : ℂ ≃L[ℝ] ℂ) (hε : ε * ε = 1)
    (hL : 0 < ε * (L : ℂ →L[ℝ] ℂ).det) (hup : 0 < ε → ∀ z, L z = z) : DoubleChart h c a where
  dom := {x | x.1 ∈ φ.source ∧ 0 < ε * x.2}
  coord x := L (φ x.1)
  range' := {z | L.symm z ∈ φ.target ∧ h (φ.symm (L.symm z)) < c}
  param z := (φ.symm (L.symm z), ε * √(c - h (φ.symm (L.symm z))))
  isOpen_dom := (φ.open_source.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  isOpen_range :=
    ((hh.continuous.comp_continuousOn φ.continuousOn_symm).isOpen_inter_preimage φ.open_target
      isOpen_Iio).preimage L.symm.continuous
  param_mem z hz := by
    have hpos : 0 < c - h (φ.symm (L.symm z)) := sub_pos.2 hz.2
    refine ⟨⟨φ.map_target hz.1, ?_⟩, ?_⟩
    · show 0 < ε * (ε * √_)
      rw [← mul_assoc, hε, one_mul]
      exact Real.sqrt_pos.2 hpos
    · show (ε * √_) ^ 2 = _
      rw [mul_pow, sq ε, hε, one_mul, Real.sq_sqrt hpos.le]
  coord_mem x hx hsq := by
    show L.symm (L (φ x.1)) ∈ φ.target ∧ h (φ.symm (L.symm (L (φ x.1)))) < c
    rw [L.symm_apply_apply, φ.left_inv hx.1]
    have h0 : x.2 ≠ 0 := fun h0 => by simpa [h0] using hx.2
    exact ⟨φ.map_source hx.1, by nlinarith [mul_self_pos.2 h0]⟩
  coord_param z hz := by
    show L (φ (φ.symm (L.symm z))) = z
    rw [φ.right_inv hz.1, L.apply_symm_apply]
  param_coord x hx hsq := by
    show (φ.symm (L.symm (L (φ x.1))), ε * √(c - h (φ.symm (L.symm (L (φ x.1)))))) = x
    rw [L.symm_apply_apply, φ.left_inv hx.1, ← hsq]
    refine Prod.ext rfl ?_
    show ε * √(x.2 ^ 2) = x.2
    rw [show x.2 ^ 2 = (ε * x.2) ^ 2 by rw [mul_pow, sq ε, hε, one_mul], Real.sqrt_sq hx.2.le,
      ← mul_assoc, hε, one_mul]
  contMDiffOn_coord :=
    (L : ℂ →L[ℝ] ℂ).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)).comp
        contMDiffOn_fst fun x hx => hx.1)
  contMDiffOn_param := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => φ.symm (L.symm z))
        {z | L.symm z ∈ φ.target ∧ h (φ.symm (L.symm z)) < c} :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)).comp
        (L.symm : ℂ →L[ℝ] ℂ).contMDiff.contMDiffOn fun z hz => hz.1
    refine h1.prodMk (contMDiffOn_iff_contDiffOn.2 (contDiffOn_const.mul ?_))
    exact ((contDiffOn_const.sub (contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn h1))).sqrt
      fun z hz => (sub_pos.2 hz.2).ne')
  sign z hz _ := by
    set p := φ.symm (L.symm z)
    have hp : p ∈ φ.source := φ.map_target hz.1
    obtain ⟨hd, hdet⟩ := chartChange hφ (chart_mem_atlas ℂ p) hp (mem_chart_source ℂ p)
    rw [show φ p = L.symm z from φ.right_inv hz.1] at hd hdet
    show 0 < (ε * √(c - h p)) * (fderiv ℝ ((chartAt ℂ p ∘ φ.symm) ∘ ⇑L.symm) z).det
    rw [fderiv_comp z (hd.restrictScalars ℝ) L.symm.differentiableAt,
      L.symm.fderiv, det_comp]
    have hinv : (L.symm : ℂ →L[ℝ] ℂ).det * (L : ℂ →L[ℝ] ℂ).det = 1 := by
      rw [← det_comp, L.coe_symm_comp_coe]
      exact LinearMap.det_id
    have h2 : 0 < ε * (L.symm : ℂ →L[ℝ] ℂ).det := by
      by_contra! hle
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hL.le]
    have h3 : 0 < √(c - h p) := Real.sqrt_pos.2 (sub_pos.2 hz.2)
    have h4 := mul_pos (mul_pos h2 h3) hdet
    show 0 < ε * √(c - h p) * ((fderiv ℝ (chartAt ℂ p ∘ φ.symm) (L.symm z)).det *
      (L.symm : ℂ →L[ℝ] ℂ).det)
    linarith
  frequently_ne z hz := (isOpen_ne_fun_nhds z hz).frequently
  upper x hx ht _ := by
    have hε' : 0 < ε := by
      by_contra! hle
      nlinarith [hx.2]
    refine ⟨φ, hφ, fun y hy => ⟨hy.1, hup hε' _⟩, fun z hz => ?_⟩
    show φ.symm (L.symm z) = φ.symm z
    rw [show L.symm z = z from (L.symm_apply_eq).2 (hup hε' z).symm]
where
  isOpen_ne_fun_nhds (z : ℂ) (hz : L.symm z ∈ φ.target ∧ h (φ.symm (L.symm z)) < c) :
      ∀ᶠ w in 𝓝 z, (φ.symm (L.symm w), ε * √(c - h (φ.symm (L.symm w)))).2 ≠ 0 := by
    filter_upwards [(((hh.continuous.comp_continuousOn φ.continuousOn_symm).isOpen_inter_preimage
      φ.open_target isOpen_Iio).preimage L.symm.continuous).mem_nhds hz] with w hw
    have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
    exact mul_ne_zero hε0 (Real.sqrt_pos.2 (sub_pos.2 hw.2)).ne'

/-- The fold `t + i y ↦ t² + i y`. -/
def fold (u : ℂ) : ℂ := (u.re ^ 2 : ℝ) • (1 : ℂ) + u.im • Complex.I

theorem fold_re (u : ℂ) : (fold u).re = u.re ^ 2 := by simp [fold, pow_two]

theorem fold_im (u : ℂ) : (fold u).im = u.im := by simp [fold, pow_two]

theorem contDiff_fold : ContDiff ℝ ∞ fold :=
  ((Complex.reCLM.contDiff.pow 2).smul contDiff_const).add
    (Complex.imCLM.contDiff.smul contDiff_const)

theorem det_fderiv_fold (u : ℂ) : (fderiv ℝ fold u).det = 2 * u.re := by
  have hd : HasFDerivAt fold (((2 * u.re) • Complex.reCLM).smulRight (1 : ℂ) +
      Complex.imCLM.smulRight Complex.I) u := by
    have h1 : HasFDerivAt (fun v : ℂ => v.re ^ 2) ((2 * u.re) • Complex.reCLM) u := by
      simpa using Complex.reCLM.hasFDerivAt.pow 2 (x := u)
    exact (h1.smul_const (1 : ℂ)).add (Complex.imCLM.hasFDerivAt.smul_const Complex.I)
  rw [hd.fderiv, det_complex_eq]
  simp

/-- A coordinate at the edge of the double. -/
theorem exists_edgeChart {c a : ℝ} (hac : a < c) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) {p₀ : S}
    (hp : h p₀ = c) (hreg : IsRegularPoint h p₀) :
    ∃ C : DoubleChart h c a, (p₀, (0 : ℝ)) ∈ C.dom := by
  classical
  set φ := chartAt ℂ p₀ with hφdef
  have hφ : φ ∈ atlas ℂ S := chart_mem_atlas ℂ p₀
  have hp₀ : p₀ ∈ φ.source := mem_chart_source ℂ p₀
  set g : ℂ → ℝ := fun w => c - h (φ.symm w) with hg
  have hgs : ContDiffOn ℝ ∞ g φ.target := contDiffOn_const.sub (contDiffOn_comp_symm hh hφ)
  set w₀ := φ p₀
  have hw₀ : w₀ ∈ φ.target := φ.map_source hp₀
  set D : ℂ →L[ℝ] ℝ := fderiv ℝ g w₀
  have hD0 : D ≠ 0 := by
    have hDeq : D = -fderiv ℝ (h ∘ φ.symm) w₀ := fderiv_const_sub c
    rw [hDeq, neg_ne_zero]
    exact hreg
  set ℓ : ℂ →L[ℝ] ℝ := (-(D Complex.I)) • Complex.reCLM + (D 1) • Complex.imCLM
  set T : ℂ →L[ℝ] ℂ := D.smulRight 1 + ℓ.smulRight Complex.I
  have hTdet : 0 < T.det := by
    rw [det_complex_eq]
    simp [T, ℓ]
    by_contra! hle
    apply hD0
    have h1 : D 1 = 0 := by nlinarith [sq_nonneg (D 1), sq_nonneg (D Complex.I)]
    have h2 : D Complex.I = 0 := by nlinarith [sq_nonneg (D 1), sq_nonneg (D Complex.I)]
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
    rw [hv, map_add, map_smul, map_smul, h1, h2]
    simp
  set G : ℂ → ℂ := fun w => g w • (1 : ℂ) + ℓ w • Complex.I
  have hGs : ContDiffOn ℝ ∞ G φ.target :=
    (hgs.smul contDiffOn_const).add (ℓ.contDiff.contDiffOn.smul contDiffOn_const)
  have hGd : HasFDerivAt G T w₀ :=
    (((hgs.contDiffAt (φ.open_target.mem_nhds hw₀)).differentiableAt (by simp)).hasFDerivAt
      |>.smul_const (1 : ℂ)).add (ℓ.hasFDerivAt.smul_const Complex.I)
  set T' : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero (T : ℂ →ₗ[ℝ] ℂ)
    hTdet.ne').toContinuousLinearEquiv
  have hT' : (T' : ℂ →L[ℝ] ℂ) = T := ContinuousLinearMap.ext fun v => rfl
  have hGat : ContDiffAt ℝ ∞ G w₀ := hGs.contDiffAt (φ.open_target.mem_nhds hw₀)
  set Φ₀ := hGat.toOpenPartialHomeomorph G (hT'.symm ▸ hGd) (by simp)
  have hopen : IsOpen (φ.target ∩ (fun w => ((fderiv ℝ G w).det, h (φ.symm w))) ⁻¹'
      (Ioi 0 ×ˢ Ioi a)) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hGs.continuousOn_fderiv_of_isOpen φ.open_target (by simp))).prodMk
        (hh.continuous.comp_continuousOn φ.continuousOn_symm)).isOpen_inter_preimage
          φ.open_target (isOpen_Ioi.prod isOpen_Ioi)
  set Φ := Φ₀.restrOpen _ hopen
  have hΦG : ∀ w, Φ w = G w := fun w => rfl
  have hw₀Φ : w₀ ∈ Φ.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hGat _ _, hw₀,
      by show 0 < (fderiv ℝ G w₀).det; rw [hGd.fderiv]; exact hTdet,
      by show a < h (φ.symm w₀); rw [φ.left_inv hp₀, hp]; exact hac⟩
  have hΦφ : ∀ w ∈ Φ.source, w ∈ φ.target := fun w hw => hw.2.1
  have hdetΦ : ∀ w ∈ Φ.source, 0 < (fderiv ℝ G w).det := fun w hw => hw.2.2.1
  have haΦ : ∀ w ∈ Φ.source, a < h (φ.symm w) := fun w hw => hw.2.2.2
  have hΦsymm : ContDiffOn ℝ ∞ Φ.symm Φ.target := by
    intro v hv
    have hx := Φ.map_target hv
    refine (Φ.contDiffAt_symm hv (f₀' := (LinearMap.equivOfDetNeZero
      (fderiv ℝ G (Φ.symm v) : ℂ →ₗ[ℝ] ℂ) (hdetΦ _ hx).ne').toContinuousLinearEquiv)
      ?_ ?_).contDiffWithinAt
    · exact ((hGs.contDiffAt (φ.open_target.mem_nhds (hΦφ _ hx))).differentiableAt
        (by simp)).hasFDerivAt
    · exact hGs.contDiffAt (φ.open_target.mem_nhds (hΦφ _ hx))
  -- reading the coordinate
  have hread : ∀ x : S × ℝ, x.1 ∈ φ.source → x.2 ^ 2 = c - h x.1 →
      fold (x.2 • (1 : ℂ) + ℓ (φ x.1) • Complex.I) = G (φ x.1) := by
    intro x hx hsq
    apply Complex.ext <;> simp [fold_re, fold_im, G, g, φ.left_inv hx, hsq]
  have hre : ∀ u, fold u ∈ Φ.target →
      u.re ^ 2 = c - h (φ.symm (Φ.symm (fold u))) ∧ u.im = ℓ (Φ.symm (fold u)) := by
    intro u hu
    have h1 : G (Φ.symm (fold u)) = fold u := Φ.right_inv hu
    constructor
    · have h2 := congrArg Complex.re h1
      simp [G, g, fold_re] at h2
      linarith
    · have h2 := congrArg Complex.im h1
      simp [G, g, fold_im] at h2
      linarith
  refine ⟨{
    dom := {x | x.1 ∈ φ.source ∧ φ x.1 ∈ Φ.source}
    coord := fun x => x.2 • (1 : ℂ) + ℓ (φ x.1) • Complex.I
    range' := fold ⁻¹' Φ.target
    param := fun u => (φ.symm (Φ.symm (fold u)), u.re)
    isOpen_dom := ((φ.isOpen_inter_preimage Φ.open_source).preimage continuous_fst)
    isOpen_range := Φ.open_target.preimage contDiff_fold.continuous
    param_mem := fun u hu => ?_
    coord_mem := fun x hx hsq => ?_
    coord_param := fun u hu => ?_
    param_coord := fun x hx hsq => ?_
    contMDiffOn_coord := ?_
    contMDiffOn_param := ?_
    sign := fun u hu ht => ?_
    frequently_ne := fun u hu => ?_
    upper := fun x hx _ hxa => ?_ }, hp₀, hw₀Φ⟩
  · refine ⟨⟨φ.map_target (hΦφ _ (Φ.map_target hu)), ?_⟩, (hre u hu).1⟩
    show φ (φ.symm _) ∈ Φ.source
    rw [φ.right_inv (hΦφ _ (Φ.map_target hu))]
    exact Φ.map_target hu
  · show fold _ ∈ Φ.target
    rw [hread x hx.1 hsq]
    exact Φ.map_source hx.2
  · show u.re • (1 : ℂ) + ℓ (φ (φ.symm (Φ.symm (fold u)))) • Complex.I = u
    rw [φ.right_inv (hΦφ _ (Φ.map_target hu)), ← (hre u hu).2]
    simp
  · refine Prod.ext ?_ (by simp)
    show φ.symm (Φ.symm (fold (x.2 • (1 : ℂ) + ℓ (φ x.1) • Complex.I))) = x.1
    rw [hread x hx.1 hsq, ← hΦG, Φ.left_inv hx.2, φ.left_inv hx.1]
  · have h1 : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ (fun x : S × ℝ => φ x.1)
        {x | x.1 ∈ φ.source ∧ φ x.1 ∈ Φ.source} :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)).comp
        contMDiffOn_fst fun x hx => hx.1
    have hpair : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 • (1 : ℂ) + ℓ q.2 • Complex.I :=
      (contDiff_fst.smul contDiff_const).add ((ℓ.contDiff.comp contDiff_snd).smul contDiff_const)
    exact hpair.contMDiff.comp_contMDiffOn (contMDiffOn_snd.prodMk_space h1)
  · have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u => φ.symm (Φ.symm (fold u)))
        (fold ⁻¹' Φ.target) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)).comp
        (hΦsymm.contMDiffOn.comp contDiff_fold.contMDiff.contMDiffOn fun u hu => hu)
        fun u hu => hΦφ _ (Φ.map_target hu)
    exact h1.prodMk Complex.reCLM.contMDiff.contMDiffOn
  · set v := Φ.symm (fold u)
    have hv : v ∈ Φ.source := Φ.map_target hu
    set p := φ.symm v
    have hp' : p ∈ φ.source := φ.map_target (hΦφ v hv)
    obtain ⟨hd, hdet⟩ := chartChange hφ (chart_mem_atlas ℂ p) hp' (mem_chart_source ℂ p)
    rw [show φ p = v from φ.right_inv (hΦφ v hv)] at hd hdet
    have hdS : DifferentiableAt ℝ Φ.symm (fold u) :=
      (hΦsymm.contDiffAt (Φ.open_target.mem_nhds hu)).differentiableAt (by simp)
    have hdF : DifferentiableAt ℝ fold u := contDiff_fold.differentiable (by simp) u
    have hS : 0 < (fderiv ℝ Φ.symm (fold u)).det := by
      have hev : G ∘ Φ.symm =ᶠ[𝓝 (fold u)] id := by
        filter_upwards [Φ.open_target.mem_nhds hu] with x hx
        exact Φ.right_inv hx
      have h1 := fderiv_comp (fold u) (((hGs.contDiffAt (φ.open_target.mem_nhds
        (hΦφ v hv))).differentiableAt (by simp))) hdS
      rw [hev.fderiv_eq, fderiv_id] at h1
      have h2 := congrArg ContinuousLinearMap.det h1
      rw [det_comp] at h2
      have h3 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
      by_contra! hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hdetΦ v hv).le hle]
    show 0 < u.re * (fderiv ℝ ((chartAt ℂ p ∘ φ.symm) ∘ (Φ.symm ∘ fold)) u).det
    rw [fderiv_comp u (hd.restrictScalars ℝ) (hdS.comp u hdF), fderiv_comp u hdS hdF, det_comp,
      det_comp, det_fderiv_fold]
    have h4 : 0 < u.re * (2 * u.re) := by nlinarith [mul_self_pos.2 ht]
    have h5 := mul_pos h4 (mul_pos hdet hS)
    show 0 < u.re * ((fderiv ℝ (chartAt ℂ p ∘ φ.symm) v).det *
      ((fderiv ℝ Φ.symm (fold u)).det * (2 * u.re)))
    linarith
  · rw [frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hU
    by_cases hu0 : u.re = 0
    · refine ⟨u + ((δ / 2 : ℝ) : ℂ), hsub ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · show (u + ((δ / 2 : ℝ) : ℂ)).re ≠ 0
        simp [hu0, hδ.ne']
    · exact ⟨u, hsub (Metric.mem_ball_self hδ), hu0⟩
  · exfalso
    have h1 := haΦ _ hx.2
    rw [φ.left_inv hx.1] at h1
    linarith

/-- **The double of a regular sublevel set is a compact Riemann surface**, with a holomorphic
copy of `h < a` in its upper sheet. -/
theorem exists_double {c a : ℝ} (hac : a < c) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    (hreg : ∀ p, h p = c → IsRegularPoint h p) (hcpt : IsCompact (h ⁻¹' Iic c))
    {p₀ : S} (hp₀ : h p₀ ≤ c) :
    CompactSpace (Double h c) ∧ ∃ _ : ChartedSpace ℂ (Double h c),
      RiemannSurface (Double h c) ∧ ∃ ι : OpenPartialHomeomorph S (Double h c),
        ι.source = h ⁻¹' Iio a ∧ ι.target = {x | h x.1.1 < a ∧ 0 < x.1.2} ∧
        (∀ p ∈ ι.source, (ι p).1 = (p, √(c - h p))) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ι ι.source ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ι.symm ι.target := by
  classical
  have hclosed : IsClosed {x : S × ℝ | x.2 ^ 2 = c - h x.1} :=
    isClosed_eq (continuous_snd.pow 2) (continuous_const.sub (hh.continuous.comp continuous_fst))
  obtain ⟨m, hm⟩ := (hcpt.image hh.continuous).bddBelow
  have hX : IsCompact {x : S × ℝ | x.2 ^ 2 = c - h x.1} := by
    refine (hcpt.prod (isCompact_Icc (a := -√(c - m)) (b := √(c - m)))).of_isClosed_subset
      hclosed fun x hx => ?_
    have hx' : x.2 ^ 2 = c - h x.1 := hx
    have hxc : h x.1 ≤ c := by nlinarith
    exact ⟨hxc, abs_le.1 (Real.abs_le_sqrt (by
      linarith [hm (mem_image_of_mem h (show x.1 ∈ h ⁻¹' Iic c from hxc))]))⟩
  have : CompactSpace (Double h c) := isCompact_iff_compactSpace.1 hX
  refine ⟨this, ?_⟩
  have hconj : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := by
    rw [det_complex_eq]
    simp
  have hcharts : ∀ x : Double h c, ∃ C : DoubleChart h c a, x.1 ∈ C.dom ∧
      (0 < x.1.2 → ∀ y ∈ C.dom, C.coord y = chartAt ℂ x.1.1 y.1) := by
    intro x
    rcases lt_trichotomy x.1.2 0 with ht | ht | ht
    · exact ⟨sheetChart c a hh (chart_mem_atlas ℂ x.1.1) (-1) Complex.conjCLE (by norm_num)
        (by rw [hconj]; norm_num) (fun h0 => absurd h0 (by norm_num)),
        ⟨mem_chart_source ℂ _, by linarith⟩, fun h0 => absurd h0 (not_lt.2 ht.le)⟩
    · have hxc : h x.1.1 = c := by
        have := x.2
        rw [ht] at this
        linarith [this]
      obtain ⟨C, hC⟩ := exists_edgeChart hac hh hxc (hreg _ hxc)
      exact ⟨C, by rw [← ht] at hC; exact hC, fun h0 => absurd h0 ht.le.not_gt⟩
    · exact ⟨sheetChart c a hh (chart_mem_atlas ℂ x.1.1) 1 (ContinuousLinearEquiv.refl ℝ ℂ)
        (by norm_num) (by rw [det_complex_eq]; simp) (fun _ _ => rfl),
        ⟨mem_chart_source ℂ _, by linarith⟩, fun _ _ _ => rfl⟩
  choose C hCx hCup using hcharts
  set ch : Double h c → OpenPartialHomeomorph (Double h c) ℂ := fun x => (C x).chart x with hch
  obtain ⟨cs, hR, hcs⟩ := Manifold.exists_riemannSurface_of_positiveCharts_conformal ch
    (fun x => hCx x) (fun x y => (C x).contDiffOn_transition (C y) x y)
    fun x y => (C x).det_transition_pos (C y) x y
  refine ⟨cs, hR, ?_⟩
  set x₀ : Double h c := ⟨(p₀, √(c - h p₀)), Real.sq_sqrt (sub_nonneg.2 hp₀)⟩
  let up : S → Double h c := fun p =>
    if hp : h p ≤ c then ⟨(p, √(c - h p)), Real.sq_sqrt (sub_nonneg.2 hp)⟩ else x₀
  have hup : ∀ p, h p ≤ c → (up p).1 = (p, √(c - h p)) := fun p hp => by simp [up, hp]
  let ι : OpenPartialHomeomorph S (Double h c) :=
    { toFun := up
      invFun := fun x => x.1.1
      source := h ⁻¹' Iio a
      target := {x | h x.1.1 < a ∧ 0 < x.1.2}
      map_source' := fun p hp => by
        have hpc : h p ≤ c := (lt_trans hp hac).le
        simp only [mem_ofPred_eq, hup p hpc]
        exact ⟨hp, Real.sqrt_pos.2 (sub_pos.2 (lt_trans hp hac))⟩
      map_target' := fun x hx => hx.1
      left_inv' := fun p hp => by simp [hup p (lt_trans hp hac).le]
      right_inv' := fun x hx => Subtype.ext (by
        rw [hup _ (lt_trans hx.1 hac).le, ← x.2, Real.sqrt_sq hx.2.le])
      open_source := isOpen_Iio.preimage hh.continuous
      open_target := (isOpen_lt (hh.continuous.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const).inter (isOpen_lt continuous_const
          (continuous_snd.comp continuous_subtype_val))
      continuousOn_toFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        exact (continuous_id.prodMk (continuous_const.sub hh.continuous).sqrt).continuousOn.congr
          fun p hp => hup p (lt_trans hp hac).le
      continuousOn_invFun := (continuous_fst.comp continuous_subtype_val).continuousOn }
  refine ⟨ι, rfl, rfl, fun p hp => hup p (lt_trans hp hac).le, ?_⟩
  -- the changes of coordinates are conformal on the copy
  have hhol : ∀ x ∈ ι.target, ∀ i j, x ∈ (ch i).source → x ∈ (ch j).source →
      DifferentiableAt ℂ (ch j ∘ (ch i).symm) (ch i x) := by
    intro x hx i j hi hj
    obtain ⟨φ, hφ, hφd, hφp⟩ := (C i).upper x.1 hi hx.2 hx.1
    obtain ⟨φ', hφ', hφd', -⟩ := (C j).upper x.1 hj hx.2 hx.1
    have hz : ch i x ∈ ((ch i).symm.trans (ch j)).source :=
      mem_symm_trans hi hj
    have he : ch i x = φ x.1.1 := (hφd _ hi).2
    rw [he] at hz ⊢
    refine (chartChange hφ hφ' (hφd _ hi).1 (hφd' _ hj).1).1.congr_of_eventuallyEq ?_
    filter_upwards [((ch i).symm.trans (ch j)).open_source.mem_nhds hz] with u hu
    obtain ⟨hur, hud⟩ := (C i).mem_transition (C j) i j hu
    show (ch j ∘ (ch i).symm) u = φ' (φ.symm u)
    rw [hch, (C i).transition_eq (C j) i j hur, (hφd' _ hud).2, hφp u hur]
  have hrs : ∀ x ∈ ι.target,
      (∀ q ∈ (C x).dom, (C x).coord q = chartAt ℂ x.1.1 q.1) := fun x hx => hCup x hx.2
  constructor
  · intro p hp
    have hx : ι p ∈ ι.target := ι.map_source hp
    set x := ι p with hxdef
    have hxp : x.1.1 = p := ι.left_inv hp
    set φ := chartAt ℂ p with hφdef
    have hd := ((hcs x x).2.2.2 x ⟨hCx x, mem_chart_source ℂ x⟩ (hhol x hx)).1
    have he : ch x x = φ p := by
      show (C x).coord x.1 = φ p
      rw [hrs x hx _ (hCx x), hxp]
    rw [he] at hd
    refine MDifferentiableAt.mdifferentiableWithinAt ((mdifferentiableAt_iff _ _).2
      ⟨ι.continuousAt hp, ?_⟩)
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm,
      OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialEquiv_symm, Function.id_comp,
      Function.comp_id, ModelWithCorners.toPartialEquiv_coe, ModelWithCorners.toPartialEquiv_coe_symm,
      range_id, differentiableWithinAt_univ]
    refine hd.congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ u in 𝓝 (φ p), u ∈ φ.target ∧ φ.symm u ∈ ι.source ∧
        ι (φ.symm u) ∈ (ch x).source := by
      have hc' : ContinuousAt φ.symm (φ p) :=
        φ.continuousAt_symm (φ.map_source (mem_chart_source ℂ p))
      have hl : φ.symm (φ p) = p := φ.left_inv (mem_chart_source ℂ p)
      refine Filter.Eventually.and (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℂ p)))
        (hc'.eventually (p := fun y => y ∈ ι.source ∧ ι y ∈ (ch x).source) ?_)
      rw [hl]
      exact Filter.Eventually.and (ι.open_source.mem_nhds hp) ((ι.continuousAt hp).eventually
        ((ch x).open_source.mem_nhds (hCx x)))
    filter_upwards [hnear] with u hu
    obtain ⟨hut, huι, hux⟩ := hu
    show chartAt ℂ x (ι (φ.symm u)) = chartAt ℂ x ((ch x).symm u)
    congr 1
    have h1 : ch x (ι (φ.symm u)) = u := by
      show (C x).coord (ι (φ.symm u)).1 = u
      rw [hrs x hx _ hux, hxp, show (ι (φ.symm u)).1.1 = φ.symm u from ι.left_inv huι,
        φ.right_inv hut]
    exact ((ch x).left_inv hux).symm.trans (congrArg (ch x).symm h1)
  · intro x hx
    set φ := chartAt ℂ x.1.1 with hφdef
    have hd := ((hcs x x).2.2.2 x ⟨hCx x, mem_chart_source ℂ x⟩ (hhol x hx)).2
    refine MDifferentiableAt.mdifferentiableWithinAt ((mdifferentiableAt_iff _ _).2
      ⟨ι.continuousAt_symm hx, ?_⟩)
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm,
      OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialEquiv_symm, Function.id_comp,
      Function.comp_id, ModelWithCorners.toPartialEquiv_coe, ModelWithCorners.toPartialEquiv_coe_symm,
      range_id, differentiableWithinAt_univ]
    refine hd.congr_of_eventuallyEq ?_
    have hc' : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
      (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    have hl : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    filter_upwards [hc'.eventually (by
      rw [hl]; exact (ch x).open_source.mem_nhds (hCx x) :
        ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), y ∈ (ch x).source)] with u hu
    show φ ((chartAt ℂ x).symm u).1.1 = (C x).coord ((chartAt ℂ x).symm u).1
    rw [hrs x hx _ hu]

end Surface.CapOff

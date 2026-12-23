/-
The Beltrami coefficient of one complex structure in the charts of another.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Family
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The Beltrami coefficient of a change of complex structure

A homeomorphism `φ : X → Y` of Riemann surfaces which is smooth in the charts with positive
Jacobian has a Beltrami coefficient `μ` on `X`, with `∂̄T = μ ∂T` for every reading `T` of `φ` in
charts.  A function on `Y` read on `X` is holomorphic exactly where `∂̄u = μ ∂u`, and the forms of
type `(0, 1)` of the two surfaces correspond so that `∂̄u - μ ∂u` goes to `∂̄` on `Y`.

## Main definitions

* `FarTopology.Beltrami.changeMap`, `FarTopology.Beltrami.IsPositiveChange`: the readings.
* `FarTopology.Beltrami.coefficientOf`: the Beltrami coefficient.
* `FarTopology.Beltrami.transfer`: the correspondence of the forms of type `(0, 1)`.

## Main results

* `FarTopology.Beltrami.IsPositiveChange.symm`: the inverse is a positive change too.
* `FarTopology.Beltrami.isCoefficient_coefficientOf`,
  `FarTopology.Beltrami.exists_norm_coefficientOf_le`: the coefficient.
* `FarTopology.Beltrami.wirtingerBar_eq_zero_iff`: the functions holomorphic on `Y`.
* `FarTopology.Beltrami.transfer_dbar_sub`.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli RiemannSurface Set Filter
open scoped ComplexConjugate ContDiff Topology Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (φ : X ≃ₜ Y)

/-- The homeomorphism read in a chart of each surface. -/
def changeMap (e : atlas ℂ X) (κ : atlas ℂ Y) : OpenPartialHomeomorph ℂ ℂ :=
  (e.1.symm ≫ₕ φ.toOpenPartialHomeomorph) ≫ₕ κ.1

/-- The homeomorphism is smooth in the charts, with positive Jacobian. -/
def IsPositiveChange : Prop :=
  ∀ (e : atlas ℂ X) (κ : atlas ℂ Y),
    ContDiffOn ℝ ∞ (changeMap φ e κ) (changeMap φ e κ).source ∧
      ∀ z ∈ (changeMap φ e κ).source,
        normSq (wirtingerBar (changeMap φ e κ) z) < normSq (wirtinger (changeMap φ e κ) z)

variable {φ}

theorem mem_changeMap_source {e : atlas ℂ X} {κ : atlas ℂ Y} {z : ℂ} :
    z ∈ (changeMap φ e κ).source ↔ z ∈ e.1.target ∧ φ (e.1.symm z) ∈ κ.1.source := by
  simp [changeMap]

theorem changeMap_apply (e : atlas ℂ X) (κ : atlas ℂ Y) (z : ℂ) :
    changeMap φ e κ z = κ.1 (φ (e.1.symm z)) :=
  rfl

theorem changeMap_symm (e : atlas ℂ X) (κ : atlas ℂ Y) :
    (changeMap φ e κ).symm = changeMap φ.symm κ e := by
  simp only [changeMap, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc,
    Homeomorph.symm_toOpenPartialHomeomorph]

variable (hφ : IsPositiveChange φ)
include hφ

/-- A reading has Jacobian different from zero. -/
theorem IsPositiveChange.det_ne_zero {e : atlas ℂ X} {κ : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ (changeMap φ e κ).source) : (fderiv ℝ (changeMap φ e κ) z).det ≠ 0 := by
  rw [det_fderiv]
  linarith [(hφ e κ).2 z hz]

/-- The derivative `∂` of a reading does not vanish. -/
theorem IsPositiveChange.wirtinger_ne_zero {e : atlas ℂ X} {κ : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ (changeMap φ e κ).source) : wirtinger (changeMap φ e κ) z ≠ 0 := fun h => by
  have := (hφ e κ).2 z hz
  rw [h, map_zero] at this
  exact this.not_ge (normSq_nonneg _)

/-- A reading is differentiable. -/
theorem IsPositiveChange.differentiableAt {e : atlas ℂ X} {κ : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ (changeMap φ e κ).source) : DifferentiableAt ℝ (changeMap φ e κ) z :=
  ((hφ e κ).1.differentiableOn (by simp)).differentiableAt
    ((changeMap φ e κ).open_source.mem_nhds hz)

/-- The inverse of a reading is smooth. -/
theorem IsPositiveChange.contDiffAt_symm {e : atlas ℂ X} {κ : atlas ℂ Y} {w : ℂ}
    (hw : w ∈ (changeMap φ e κ).target) : ContDiffAt ℝ ∞ (changeMap φ e κ).symm w := by
  set T := changeMap φ e κ
  set z := T.symm w
  have hz : z ∈ T.source := T.map_target hw
  let A : ℂ ≃L[ℝ] ℂ :=
    (LinearMap.equivOfDetNeZero (fderiv ℝ T z : ℂ →ₗ[ℝ] ℂ) (hφ.det_ne_zero hz)
      ).toContinuousLinearEquiv
  refine T.contDiffAt_symm (f₀' := A) hw ?_ ((hφ e κ).1.contDiffAt (T.open_source.mem_nhds hz))
  exact (hφ.differentiableAt hz).hasFDerivAt

/-- **The inverse of a positive change is one.** -/
theorem IsPositiveChange.symm : IsPositiveChange φ.symm := fun κ e => by
  rw [← changeMap_symm]
  set T := changeMap φ e κ
  refine ⟨fun w hw => (hφ.contDiffAt_symm hw).contDiffWithinAt, fun w hw => ?_⟩
  have hz : T.symm w ∈ T.source := T.map_target hw
  have hS : DifferentiableAt ℝ T.symm w := (hφ.contDiffAt_symm hw).differentiableAt (by simp)
  have hev : T ∘ T.symm =ᶠ[𝓝 w] id := by
    filter_upwards [T.open_target.mem_nhds hw] with v hv
    exact T.right_inv hv
  have hdet := congrArg ContinuousLinearMap.det (hev.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp w (hφ.differentiableAt hz) hS, fderiv_id] at hdet
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet
  have h1 : 0 < (fderiv ℝ T (T.symm w)).det := by rw [det_fderiv]; linarith [(hφ e κ).2 _ hz]
  have h2 : 0 < (fderiv ℝ T.symm w).det := by
    simp only [ContinuousLinearMap.det] at h1 ⊢
    exact (pos_iff_pos_of_mul_pos (a := LinearMap.det (fderiv ℝ T (T.symm w) : ℂ →ₗ[ℝ] ℂ))
      (by rw [hdet]; norm_num)).1 h1
  rw [det_fderiv] at h2
  linarith

omit hφ
variable [RiemannSurface X] [RiemannSurface Y]

omit [RiemannSurface X] [RiemannSurface Y] in
/-- Two readings which differ by the chart of `X`. -/
theorem changeMap_change_left {e e' : atlas ℂ X} {κ : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ (changeMap φ e' κ).source) (he : e'.1.symm z ∈ e.1.source) :
    (e'.1.symm ≫ₕ e.1) z ∈ (changeMap φ e κ).source ∧
      changeMap φ e' κ =ᶠ[𝓝 z] changeMap φ e κ ∘ (e'.1.symm ≫ₕ e.1) := by
  rw [mem_changeMap_source] at hz
  refine ⟨?_, ?_⟩
  · rw [mem_changeMap_source]
    simp [e.1.map_source he, e.1.left_inv he, hz.2]
  · filter_upwards [(e'.1.symm ≫ₕ e.1).open_source.mem_nhds (show z ∈ _ by simp [hz.1, he])]
      with y hy
    simp only [Function.comp_apply, changeMap_apply, symm_transition e e' hy]

omit [RiemannSurface X] [RiemannSurface Y] in
/-- Two readings which differ by the chart of `Y`. -/
theorem changeMap_change_right {e : atlas ℂ X} {κ κ' : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ (changeMap φ e κ).source) (hκ : φ (e.1.symm z) ∈ κ'.1.source) :
    changeMap φ e κ z ∈ (κ.1.symm ≫ₕ κ'.1).source ∧
      changeMap φ e κ' =ᶠ[𝓝 z] (κ.1.symm ≫ₕ κ'.1) ∘ changeMap φ e κ := by
  have hz' := mem_changeMap_source.1 hz
  refine ⟨?_, ?_⟩
  · simp [changeMap_apply, κ.1.map_source hz'.2, κ.1.left_inv hz'.2, hκ]
  · filter_upwards [(changeMap φ e κ).open_source.mem_nhds hz] with y hy
    simp [changeMap_apply, κ.1.left_inv (mem_changeMap_source.1 hy).2]

variable (φ) in
/-- **The Beltrami coefficient** of a change of complex structure, in the charts of `X`. -/
def coefficientOf (e : atlas ℂ X) (z : ℂ) : ℂ :=
  wirtingerBar (changeMap φ e (chartMem (φ (e.1.symm z)))) z /
    wirtinger (changeMap φ e (chartMem (φ (e.1.symm z)))) z

omit [RiemannSurface X] in
/-- The Beltrami equation of the readings. -/
theorem coefficientOf_mul_wirtinger (hφ : IsPositiveChange φ) {e : atlas ℂ X} {κ : atlas ℂ Y}
    {z : ℂ} (hz : z ∈ (changeMap φ e κ).source) :
    coefficientOf φ e z * wirtinger (changeMap φ e κ) z =
      wirtingerBar (changeMap φ e κ) z := by
  set κ₀ : atlas ℂ Y := chartMem (φ (e.1.symm z))
  have hz₀ : z ∈ (changeMap φ e κ₀).source :=
    mem_changeMap_source.2 ⟨(mem_changeMap_source.1 hz).1, mem_chart_source ℂ _⟩
  obtain ⟨hmem, hev⟩ := changeMap_change_right hz₀ (mem_changeMap_source.1 hz).2
  have hd := differentiableAt_transition κ κ₀ hmem
  have hc := wirtinger_comp (hd.restrictScalars ℝ) (hφ.differentiableAt hz₀)
  rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2, hc.1, hc.2,
    (wirtinger_of_differentiableAt hd).2, zero_mul, zero_mul, add_zero, add_zero, coefficientOf,
    show chartMem (φ (e.1.symm z)) = κ₀ from rfl]
  field_simp [hφ.wirtinger_ne_zero hz₀]

/-- **It is a Beltrami coefficient.** -/
theorem isCoefficient_coefficientOf (hφ : IsPositiveChange φ) :
    IsCoefficient (coefficientOf φ) := fun e e' => by
  refine ⟨fun z hz => ContDiffAt.contDiffWithinAt ?_, fun z hz => ?_⟩
  · set κ : atlas ℂ Y := chartMem (φ (e.1.symm z))
    have hzs : z ∈ (changeMap φ e κ).source :=
      mem_changeMap_source.2 ⟨hz, mem_chart_source ℂ _⟩
    have hd := contDiffOn_wirtinger (changeMap φ e κ).open_source (hφ e κ).1
    have hnhds := (changeMap φ e κ).open_source.mem_nhds hzs
    refine ((hd.2.contDiffAt hnhds).mul
      ((hd.1.contDiffAt hnhds).inv (hφ.wirtinger_ne_zero hzs))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    simp only [Pi.inv_apply]
    rw [← coefficientOf_mul_wirtinger hφ hy, mul_assoc,
      mul_inv_cancel₀ (hφ.wirtinger_ne_zero hy), mul_one]
  · set κ : atlas ℂ Y := chartMem (φ (e'.1.symm z))
    have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by simpa using hz
    have hzs : z ∈ (changeMap φ e' κ).source :=
      mem_changeMap_source.2 ⟨hz'.1, mem_chart_source ℂ _⟩
    obtain ⟨hws, hev⟩ := changeMap_change_left hzs hz'.2
    have hd := differentiableAt_transition e e' hz
    have hc := wirtinger_comp_holomorphic (hφ.differentiableAt hws) hd
    have h1 := coefficientOf_mul_wirtinger hφ hzs
    rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2, hc.1, hc.2,
      ← coefficientOf_mul_wirtinger hφ hws] at h1
    refine mul_left_cancel₀ (hφ.wirtinger_ne_zero hws) ?_
    linear_combination h1

omit [RiemannSurface X] [RiemannSurface Y] in
/-- The coefficient has absolute value less than one. -/
theorem norm_coefficientOf_lt (hφ : IsPositiveChange φ) (e : atlas ℂ X) {z : ℂ}
    (hz : z ∈ e.1.target) : ‖coefficientOf φ e z‖ < 1 := by
  set κ : atlas ℂ Y := chartMem (φ (e.1.symm z))
  have hzs : z ∈ (changeMap φ e κ).source := mem_changeMap_source.2 ⟨hz, mem_chart_source ℂ _⟩
  rw [coefficientOf, norm_div, div_lt_one (norm_pos_iff.2 (hφ.wirtinger_ne_zero hzs))]
  simpa [normSq_eq_norm_sq, sq_lt_sq₀] using (hφ e κ).2 z hzs

omit [RiemannSurface X] in
/-- **The functions holomorphic on `Y`**, read on `X`, solve the Beltrami equation. -/
theorem wirtingerBar_eq_zero_iff (hφ : IsPositiveChange φ) {e : atlas ℂ X} {κ : atlas ℂ Y}
    {z : ℂ} (hz : z ∈ (changeMap φ e κ).source) {v : Y → ℂ}
    (hv : DifferentiableAt ℝ (v ∘ κ.1.symm) (changeMap φ e κ z)) :
    wirtingerBar (v ∘ φ ∘ e.1.symm) z - coefficientOf φ e z * wirtinger (v ∘ φ ∘ e.1.symm) z =
        wirtingerBar (v ∘ κ.1.symm) (changeMap φ e κ z) *
          ((fderiv ℝ (changeMap φ e κ) z).det / wirtinger (changeMap φ e κ) z) ∧
      (wirtingerBar (v ∘ κ.1.symm) (changeMap φ e κ z) = 0 ↔
        wirtingerBar (v ∘ φ ∘ e.1.symm) z =
          coefficientOf φ e z * wirtinger (v ∘ φ ∘ e.1.symm) z) := by
  set T := changeMap φ e κ
  have hev : v ∘ φ ∘ e.1.symm =ᶠ[𝓝 z] (v ∘ κ.1.symm) ∘ T := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    simp [T, changeMap_apply, κ.1.left_inv (mem_changeMap_source.1 hy).2]
  have hT : wirtinger T z ≠ 0 := hφ.wirtinger_ne_zero hz
  have hμ : coefficientOf φ e z = wirtingerBar T z / wirtinger T z :=
    eq_div_of_mul_eq hT (coefficientOf_mul_wirtinger hφ hz)
  have key : wirtingerBar (v ∘ φ ∘ e.1.symm) z -
      coefficientOf φ e z * wirtinger (v ∘ φ ∘ e.1.symm) z =
        wirtingerBar (v ∘ κ.1.symm) (T z) * ((fderiv ℝ T z).det / wirtinger T z) := by
    obtain ⟨h1, h2⟩ := wirtinger_comp hv (hφ.differentiableAt hz)
    rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2, h1, h2, hμ, det_fderiv, ofReal_sub,
      normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    field_simp
    ring
  refine ⟨key, ⟨fun h => sub_eq_zero.1 (by rw [key, h, zero_mul]), fun h => ?_⟩⟩
  rw [sub_eq_zero.2 h, zero_eq_mul, div_eq_zero_iff, ofReal_eq_zero] at key
  exact key.resolve_right fun h' => h'.elim (hφ.det_ne_zero hz) hT

variable (φ) in
/-- **The correspondence of the forms of type `(0, 1)`**: `σ` goes to the form on `Y` with
coefficient `σ ∂T / J` in the reading `T` of Jacobian `J`. -/
def transfer : (atlas ℂ X → ℂ → ℂ) →ₗ[ℂ] atlas ℂ Y → ℂ → ℂ where
  toFun σ κ := κ.1.target.indicator fun w =>
    let e : atlas ℂ X := chartMem (φ.symm (κ.1.symm w))
    let z := e.1 (φ.symm (κ.1.symm w))
    σ e z * (wirtinger (changeMap φ e κ) z / (fderiv ℝ (changeMap φ e κ) z).det)
  map_add' σ τ := by
    funext κ w
    by_cases hw : w ∈ κ.1.target <;> simp [hw, add_mul]
  map_smul' a σ := by
    funext κ w
    by_cases hw : w ∈ κ.1.target <;> simp [hw, mul_assoc]

omit [RiemannSurface Y] in
/-- The correspondence in any chart of `X`. -/
theorem transfer_apply (hφ : IsPositiveChange φ) {σ : atlas ℂ X → ℂ → ℂ}
    (hσ : σ ∈ zeroOneForms X) {e : atlas ℂ X} {κ : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ (changeMap φ e κ).source) :
    transfer φ σ κ (changeMap φ e κ z) =
      σ e z * (wirtinger (changeMap φ e κ) z / (fderiv ℝ (changeMap φ e κ) z).det) := by
  have hz' := mem_changeMap_source.1 hz
  have hw : changeMap φ e κ z ∈ κ.1.target := κ.1.map_source hz'.2
  have hx : φ.symm (κ.1.symm (changeMap φ e κ z)) = e.1.symm z := by
    simp [changeMap_apply, κ.1.left_inv hz'.2]
  simp only [transfer, LinearMap.coe_mk, AddHom.coe_mk, indicator_of_mem hw, hx]
  set e₀ : atlas ℂ X := chartMem (e.1.symm z)
  have hx₀ : e.1.symm z ∈ e₀.1.source := mem_chart_source ℂ _
  obtain ⟨hws, hev⟩ := changeMap_change_left hz hx₀
  set g := e.1.symm ≫ₕ e₀.1
  have hg : z ∈ g.source := by simp [g, hz'.1, hx₀]
  have hd := differentiableAt_transition e₀ e hg
  have hgz : g z = e₀.1 (e.1.symm z) := rfl
  rw [← hgz]
  have hc := wirtinger_comp_holomorphic (hφ.differentiableAt hws) hd
  rw [(hσ e₀ e).2.2 z hg, (wirtinger_congr hev).1, hc.1, det_fderiv, det_fderiv,
    (wirtinger_congr hev).1, (wirtinger_congr hev).2, hc.1, hc.2]
  have hne : deriv g z ≠ 0 := deriv_transition_ne_zero e₀ e hg
  have hdet := hφ.det_ne_zero hws
  rw [det_fderiv] at hdet
  have hdet' : ((normSq (wirtinger (changeMap φ e₀ κ) (g z)) -
      normSq (wirtingerBar (changeMap φ e₀ κ) (g z)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hdet
  simp only [map_mul, normSq_conj, ← sub_mul]
  push_cast at hdet' ⊢
  rw [normSq_eq_conj_mul_self (z := deriv g z), show e.1.symm ≫ₕ e₀.1 = g from rfl]
  have hne' : conj (deriv g z) ≠ 0 := (map_ne_zero _).2 hne
  field_simp

/-- The correspondence of a smooth form is one. -/
theorem transfer_mem (hφ : IsPositiveChange φ) {σ : atlas ℂ X → ℂ → ℂ}
    (hσ : σ ∈ zeroOneForms X) : transfer φ σ ∈ zeroOneForms Y := fun κ κ' => by
  refine ⟨fun w hw => ContDiffAt.contDiffWithinAt ?_, fun w hw => by
    simp [transfer, (mem_compl_iff _ _).1 hw],
    fun w hw => ?_⟩
  · set e : atlas ℂ X := chartMem (φ.symm (κ.1.symm w))
    set T := changeMap φ e κ
    have hwt : w ∈ T.target := by
      rw [← T.symm_source, changeMap_symm, mem_changeMap_source]
      exact ⟨hw, mem_chart_source ℂ _⟩
    have hz := T.map_target hwt
    have hd := contDiffOn_wirtinger T.open_source (hφ e κ).1
    have hnh := T.open_source.mem_nhds hz
    have hdet : ContDiffAt ℝ ∞ (fun z => ((fderiv ℝ T z).det : ℂ)) (T.symm w) := by
      have h := ((hd.1.contDiffAt hnh).mul
        (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (hd.1.contDiffAt hnh))).sub
        ((hd.2.contDiffAt hnh).mul
        (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (hd.2.contDiffAt hnh)))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [T, det_fderiv, normSq_eq_conj_mul_self, mul_comm]
    have hF : ContDiffAt ℝ ∞ (fun z => σ e z * (wirtinger T z * ((fderiv ℝ T z).det : ℂ)⁻¹))
        (T.symm w) :=
      ((hσ e e).1.contDiffAt (e.1.open_target.mem_nhds (mem_changeMap_source.1 hz).1)).mul
        ((hd.1.contDiffAt hnh).mul (hdet.inv (ofReal_ne_zero.2 (hφ.det_ne_zero hz))))
    refine (hF.comp w (hφ.contDiffAt_symm hwt)).congr_of_eventuallyEq ?_
    filter_upwards [T.open_target.mem_nhds hwt] with y hy
    have h := transfer_apply hφ hσ (T.map_target hy)
    rw [T.right_inv hy] at h
    simpa [div_eq_mul_inv] using h
  · set e : atlas ℂ X := chartMem (φ.symm (κ'.1.symm w))
    have hw' : w ∈ κ'.1.target ∧ κ'.1.symm w ∈ κ.1.source := by simpa using hw
    set z := e.1 (φ.symm (κ'.1.symm w))
    have hx : e.1.symm z = φ.symm (κ'.1.symm w) := e.1.left_inv (mem_chart_source ℂ _)
    have hz : z ∈ (changeMap φ e κ').source :=
      mem_changeMap_source.2 ⟨e.1.map_source (mem_chart_source ℂ _), by
        simpa [hx] using κ'.1.map_target hw'.1⟩
    have hzw : changeMap φ e κ' z = w := by simp [changeMap_apply, hx, κ'.1.right_inv hw'.1]
    obtain ⟨hmem, hev⟩ := changeMap_change_right hz (show φ (e.1.symm z) ∈ κ.1.source by
      simpa [hx] using hw'.2)
    have hz' : z ∈ (changeMap φ e κ).source :=
      mem_changeMap_source.2 ⟨(mem_changeMap_source.1 hz).1, by simpa [hx] using hw'.2⟩
    have hd := differentiableAt_transition κ κ' hmem
    have hc := wirtinger_comp (hd.restrictScalars ℝ) (hφ.differentiableAt hz)
    have h₁ := transfer_apply hφ hσ hz
    have h₂ := transfer_apply hφ hσ hz'
    rw [hzw] at h₁
    rw [hev.eq_of_nhds, Function.comp_apply, hzw] at h₂
    rw [h₁, h₂, det_fderiv, det_fderiv, (wirtinger_congr hev).1, (wirtinger_congr hev).2, hc.1,
      hc.2, (wirtinger_of_differentiableAt hd).1, (wirtinger_of_differentiableAt hd).2, hzw]
    simp only [zero_mul, add_zero, map_mul, ← mul_sub]
    have hne := deriv_transition_ne_zero κ κ' hw
    push_cast
    rw [normSq_eq_conj_mul_self (z := deriv (κ'.1.symm ≫ₕ κ.1) w)]
    have hdet := hφ.det_ne_zero hz
    rw [det_fderiv, ← ofReal_ne_zero, ofReal_sub] at hdet
    have hne' : conj (deriv (κ'.1.symm ≫ₕ κ.1) w) ≠ 0 := (map_ne_zero _).2 hne
    field_simp

omit [RiemannSurface Y] in
/-- The correspondence is injective on smooth forms. -/
theorem eq_zero_of_transfer_eq_zero (hφ : IsPositiveChange φ) {σ : atlas ℂ X → ℂ → ℂ}
    (hσ : σ ∈ zeroOneForms X) (h : transfer φ σ = 0) : σ = 0 := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · have hs : z ∈ (changeMap φ e (chartMem (φ (e.1.symm z)))).source :=
      mem_changeMap_source.2 ⟨hz, mem_chart_source ℂ _⟩
    have h' := transfer_apply hφ hσ hs
    rw [h, Pi.zero_apply, Pi.zero_apply, zero_eq_mul, div_eq_zero_iff, ofReal_eq_zero] at h'
    exact h'.resolve_right fun h'' => h''.elim (hφ.wirtinger_ne_zero hs) (hφ.det_ne_zero hs)
  · exact (hσ e e).2.1 hz

omit [RiemannSurface X] [RiemannSurface Y] in
/-- A smooth function on `Y` is smooth on `X`. -/
theorem IsPositiveChange.isSmoothFunction_comp (hφ : IsPositiveChange φ) {v : Y → ℂ}
    (hv : IsSmoothFunction v) : IsSmoothFunction (v ∘ φ) := fun e z hz => by
  set κ : atlas ℂ Y := chartMem (φ (e.1.symm z))
  set T := changeMap φ e κ
  have hzs : z ∈ T.source := mem_changeMap_source.2 ⟨hz, mem_chart_source ℂ _⟩
  refine (((hv κ).contDiffAt (κ.1.open_target.mem_nhds
    (κ.1.map_source (mem_changeMap_source.1 hzs).2))).comp z
    ((hφ e κ).1.contDiffAt (T.open_source.mem_nhds hzs))).congr_of_eventuallyEq ?_
    |>.contDiffWithinAt
  filter_upwards [T.open_source.mem_nhds hzs] with y hy
  simp [changeMap_apply, κ.1.left_inv (mem_changeMap_source.1 hy).2]

/-- **The form `∂̄u - μ ∂u` goes to `∂̄` on `Y`.** -/
theorem transfer_dbar_sub (hφ : IsPositiveChange φ) {v : Y → ℂ} (hv : IsSmoothFunction v)
    (hm : (fun e z => dbar (v ∘ φ) e z - coefficientOf φ e z * del (v ∘ φ) e z) ∈
      zeroOneForms X) :
    transfer φ (fun e z => dbar (v ∘ φ) e z - coefficientOf φ e z * del (v ∘ φ) e z) =
      dbar v := by
  funext κ w
  by_cases hw : w ∈ κ.1.target
  · set e : atlas ℂ X := chartMem (φ.symm (κ.1.symm w))
    set T := changeMap φ e κ
    have hwt : w ∈ T.target := by
      rw [← T.symm_source, changeMap_symm, mem_changeMap_source]
      exact ⟨hw, mem_chart_source ℂ _⟩
    have hz := T.map_target hwt
    have h := transfer_apply hφ hm hz
    rw [T.right_inv hwt] at h
    obtain ⟨hk, -⟩ := wirtingerBar_eq_zero_iff hφ hz (v := v)
      (hv.differentiableAt κ (by rwa [T.right_inv hwt]))
    rw [h, dbar, dbar, del, indicator_of_mem (mem_changeMap_source.1 hz).1,
      indicator_of_mem (mem_changeMap_source.1 hz).1, indicator_of_mem hw, Function.comp_assoc, hk,
      T.right_inv hwt]
    have h1 := hφ.wirtinger_ne_zero hz
    have h2 : ((fderiv ℝ (changeMap φ e κ) (T.symm w)).det : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (hφ.det_ne_zero hz)
    field_simp
  · simp [transfer, dbar, indicator_of_notMem hw]

/-- The coefficient stays away from one. -/
theorem exists_norm_coefficientOf_le [CompactSpace X] (hφ : IsPositiveChange φ) :
    ∃ c < 1, 0 ≤ c ∧ ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖coefficientOf φ e z‖ ≤ c := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, one_pos, le_rfl, fun e z _ => isEmptyElim (e.1.symm z)⟩
  have hμ := isCoefficient_coefficientOf hφ
  have hc : Continuous fun x : X => ‖coefficientOf φ (chartMem x) ((chartMem x).1 x)‖ :=
    continuous_iff_continuousAt.2 fun x => by
      set e : atlas ℂ X := chartMem x
      have hx : x ∈ e.1.source := mem_chart_source ℂ x
      have h : ContinuousAt (fun y => ‖coefficientOf φ e (e.1 y)‖) x :=
        (((hμ e e).1.continuousOn.continuousAt (e.1.open_target.mem_nhds (e.1.map_source hx))).comp
          (e.1.continuousAt hx)).norm
      refine h.congr ?_
      filter_upwards [e.1.open_source.mem_nhds hx] with y hy
      have hy' : y ∈ (chartMem y).1.source := mem_chart_source ℂ y
      have hn := IsCoefficient.norm_eq hμ e (chartMem y) (z := (chartMem y).1 y)
        (by simp [(chartMem y).1.map_source hy', (chartMem y).1.left_inv hy', hy])
      rw [hn]
      congr 2
      simp [(chartMem y).1.left_inv hy']
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ⟨_, norm_coefficientOf_lt hφ _ ((chartMem x).1.map_source (mem_chart_source ℂ x)),
    norm_nonneg _, fun e z hz => le_of_eq_of_le ?_ (hx (mem_univ (e.1.symm z)))⟩
  set e₀ : atlas ℂ X := chartMem (e.1.symm z)
  have hx₀ : e.1.symm z ∈ e₀.1.source := mem_chart_source ℂ _
  exact IsCoefficient.norm_eq hμ e₀ e (by simp [hz, hx₀])

end

end FarTopology.Beltrami

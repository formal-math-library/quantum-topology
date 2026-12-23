/-
Tests for Stein fillable contact structures.
-/
import Canon.HeegaardFloer.Contact.Sanity
import Canon.Manifold.Orientation.Sphere.Sanity
import Canon.Manifold3.SteinFillable
import Mathlib.Tactic

/-!
# Tests for Stein fillable contact structures

* The standard structure of the three-sphere is Stein fillable, by the unit ball of `ℂ²` with
  `|z|² + |w|²`; with the opposite orientation it is not.
* A manifold with a Stein fillable structure is compact and its form is positive contact, so the
  standard structure of `ℝ³` is not fillable.
* The Levi form of `|z|² + |w|²` is positive, those of `|z|² - |w|²` and of a linear function
  are not; that of `2 (re z)² - (im z)² + |w|²` is positive, though this function is not convex.
  The Levi form may be read in any chart of the complex surface.
* The real basis `1, i` in each factor is positive and with a factor conjugated it is not; the
  unit ball is a Stein domain and a half space is not.
-/

noncomputable section

namespace Manifold3

namespace SteinFillableSanity

open scoped Manifold ContDiff Topology
open Set Module Manifold HeegaardFloer.ContactSanity Manifold3.TiltedForm Manifold3.ContactSanity

/-- The function `a |z|² + b |w|²` on `ℂ²`. -/
def quad (a b : ℝ) (p : ℂ × ℂ) : ℝ :=
  a * (p.1.re ^ 2 + p.1.im ^ 2) + b * (p.2.re ^ 2 + p.2.im ^ 2)

/-- The differential of `a |z|² + b |w|²` at `p`, as a function linear in `p`. -/
def quadDeriv (a b : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  let p₁ := ContinuousLinearMap.fst ℝ ℂ ℂ
  let p₂ := ContinuousLinearMap.snd ℝ ℂ ℂ
  (2 * a) • ((Complex.reCLM.comp p₁).smulRight (Complex.reCLM.comp p₁) +
      (Complex.imCLM.comp p₁).smulRight (Complex.imCLM.comp p₁)) +
    (2 * b) • ((Complex.reCLM.comp p₂).smulRight (Complex.reCLM.comp p₂) +
      (Complex.imCLM.comp p₂).smulRight (Complex.imCLM.comp p₂))

/-- The differential in coordinates. -/
theorem quadDeriv_apply (a b : ℝ) (p n : ℂ × ℂ) : quadDeriv a b p n =
    2 * a * (p.1.re * n.1.re + p.1.im * n.1.im) + 2 * b * (p.2.re * n.2.re + p.2.im * n.2.im) := by
  simp [quadDeriv]
  ring

/-- The differential of the quadratic function. -/
theorem hasFDerivAt_quad (a b : ℝ) (p : ℂ × ℂ) : HasFDerivAt (quad a b) (quadDeriv a b p) p := by
  let p₁ := ContinuousLinearMap.fst ℝ ℂ ℂ
  let p₂ := ContinuousLinearMap.snd ℝ ℂ ℂ
  have h := (((Complex.reCLM.comp p₁).hasFDerivAt (x := p)).pow 2 |>.add
    (((Complex.imCLM.comp p₁).hasFDerivAt (x := p)).pow 2)).const_mul a |>.add
    ((((Complex.reCLM.comp p₂).hasFDerivAt (x := p)).pow 2 |>.add
      (((Complex.imCLM.comp p₂).hasFDerivAt (x := p)).pow 2)).const_mul b)
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun n => ?_)
  rw [quadDeriv_apply]
  simp [p₁, p₂]
  ring

/-- The second derivative of the quadratic function. -/
theorem fderiv_fderiv_quad (a b : ℝ) (p : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ (quad a b)) p = quadDeriv a b := by
  rw [show fderiv ℝ (quad a b) = fun q => quadDeriv a b q from
    funext fun q => (hasFDerivAt_quad a b q).fderiv]
  exact (quadDeriv a b).fderiv

/-- The sum of the squares of the real coordinates of a non-zero vector is positive. -/
theorem sum_sq_pos {v : ℂ × ℂ} (hv : v ≠ 0) :
    0 < v.1.re ^ 2 + v.1.im ^ 2 + (v.2.re ^ 2 + v.2.im ^ 2) := by
  refine lt_of_le_of_ne (by positivity) fun h => hv ?_
  have := sq_nonneg v.1.re; have := sq_nonneg v.1.im
  have := sq_nonneg v.2.re; have := sq_nonneg v.2.im
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    · simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im]
      nlinarith

/-- Example and non-examples: `|z|² + |w|²` is strictly plurisubharmonic, `|z|² - |w|²` and `re z`
are not. -/
theorem isStrictlyPlurisubharmonicAt_values (x : ℂ × ℂ) :
    IsSteinFillable.IsStrictlyPlurisubharmonicAt (quad 1 1) x ∧
      ¬ IsSteinFillable.IsStrictlyPlurisubharmonicAt (quad 1 (-1)) x ∧
      ¬ IsSteinFillable.IsStrictlyPlurisubharmonicAt (fun p : ℂ × ℂ => p.1.re) x := by
  refine ⟨fun v hv => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, Function.comp_id, id_eq, fderiv_fderiv_quad,
      quadDeriv_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    nlinarith [sum_sq_pos hv]
  · have := h (0, 1) (by simp)
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, Function.comp_id, id_eq, fderiv_fderiv_quad,
      quadDeriv_apply] at this
    norm_num at this
  · have := h (1, 0) (by simp)
    have hl : fderiv ℝ (fun p : ℂ × ℂ => p.1.re) =
        fun _ => Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
      funext fun q => ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt).fderiv
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_symm, Function.comp_id, id_eq, hl] at this
    simp at this

/-- The function `2 (re z)² - (im z)² + |w|²` on `ℂ²`. -/
def saddle (p : ℂ × ℂ) : ℝ :=
  2 * p.1.re ^ 2 - p.1.im ^ 2 + (p.2.re ^ 2 + p.2.im ^ 2)

/-- The differential of the saddle function at `p`, as a function linear in `p`. -/
def saddleDeriv : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  let p₁ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  quadDeriv 2 1 - (6 : ℝ) • p₁.smulRight p₁

/-- The differential of the saddle function in coordinates. -/
theorem saddleDeriv_apply (p n : ℂ × ℂ) : saddleDeriv p n =
    4 * p.1.re * n.1.re - 2 * p.1.im * n.1.im + 2 * (p.2.re * n.2.re + p.2.im * n.2.im) := by
  simp [saddleDeriv, quadDeriv_apply]
  ring

/-- The differential of the saddle function. -/
theorem hasFDerivAt_saddle (p : ℂ × ℂ) : HasFDerivAt saddle (saddleDeriv p) p := by
  have h := (hasFDerivAt_quad 2 1 p).sub ((((Complex.imCLM.comp
    (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := p)).pow 2).const_mul 3)
  refine (HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun n => ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => ?_)
  · simp [saddleDeriv]
    ring
  · simp [saddle, quad]
    ring

/-- A strictly plurisubharmonic function need not be convex: `2 (re z)² - (im z)² + |w|²` is
strictly plurisubharmonic, though its second derivative on `(i, 0)` is negative. -/
theorem isStrictlyPlurisubharmonicAt_saddle (x : ℂ × ℂ) :
    IsSteinFillable.IsStrictlyPlurisubharmonicAt saddle x := by
  intro v hv
  have hs : fderiv ℝ (fderiv ℝ saddle) x = saddleDeriv := by
    rw [show fderiv ℝ saddle = fun q => saddleDeriv q from
      funext fun q => (hasFDerivAt_saddle q).fderiv]
    exact saddleDeriv.fderiv
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    Function.comp_id, id_eq, hs, saddleDeriv_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [sum_sq_pos hv]

/-- The Levi form of a function after a holomorphic map is the Levi form of the function at the
image point, on the image of the vector under the differential. -/
theorem levi_comp {f : ℂ × ℂ → ℝ} {g : ℂ × ℂ → ℂ × ℂ} {y : ℂ × ℂ} (hf : ContDiffAt ℝ 2 f (g y))
    (hg : ContDiffAt ℂ 2 g y) (v : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) y v v +
        fderiv ℝ (fderiv ℝ (f ∘ g)) y (Complex.I • v) (Complex.I • v) =
      fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℂ g y v) (fderiv ℂ g y v) +
        fderiv ℝ (fderiv ℝ f) (g y) (Complex.I • fderiv ℂ g y v)
          (Complex.I • fderiv ℂ g y v) := by
  have hd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have h1 : fderiv ℝ g =ᶠ[𝓝 y] fun z => (fderiv ℂ g z).restrictScalars ℝ :=
    hd.mono fun z hz => hz.fderiv_restrictScalars ℝ
  have h2 : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun z => (fderiv ℝ f (g z)).comp
      ((fderiv ℂ g z).restrictScalars ℝ) := by
    have hf' := hg.continuousAt.eventually (hf.eventually (by simp))
    filter_upwards [hf', hd, h1] with z hz hz' hz1
    rw [← hz1]
    exact fderiv_comp z (hz.differentiableAt (by simp)) (hz'.restrictScalars ℝ)
  have hgg : HasFDerivAt (fderiv ℂ g) (fderiv ℂ (fderiv ℂ g) y) y :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (g y)) (g y) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hg1 : HasFDerivAt g ((fderiv ℂ g y).restrictScalars ℝ) y :=
    hd.self_of_nhds.hasFDerivAt.restrictScalars ℝ
  have hgr : HasFDerivAt (fun z => (fderiv ℂ g z).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ (ℂ × ℂ) (ℂ × ℂ) ℝ ℝ).comp
        ((fderiv ℂ (fderiv ℂ g) y).restrictScalars ℝ)) y :=
    (ContinuousLinearMap.restrictScalarsL ℂ (ℂ × ℂ) (ℂ × ℂ) ℝ ℝ).hasFDerivAt.comp y
      (hgg.restrictScalars ℝ)
  have h3 := ((hff.comp y hg1).clm_comp hgr).fderiv
  have h4 : ∀ w : ℂ × ℂ, fderiv ℝ (fderiv ℝ (f ∘ g)) y w w =
      fderiv ℝ (fderiv ℝ f) (g y) (fderiv ℂ g y w) (fderiv ℂ g y w) +
        fderiv ℝ f (g y) (fderiv ℂ (fderiv ℂ g) y w w) := by
    intro w
    rw [h2.fderiv_eq]
    exact (congrArg (fun L => L w w) h3).trans (add_comm _ _)
  have h5 : fderiv ℂ (fderiv ℂ g) y (Complex.I • v) (Complex.I • v) =
      -fderiv ℂ (fderiv ℂ g) y v v := by
    rw [map_smul, map_smul, smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [h4, h4, h5, map_neg, map_smul]
  ring

/-- A change of chart of a complex surface is holomorphic. -/
theorem contDiffAt_changeOfChart {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {x : V} {e e' : OpenPartialHomeomorph V (ℂ × ℂ)}
    (he : e ∈ atlas (ℂ × ℂ) V) (he' : e' ∈ atlas (ℂ × ℂ) V) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : ContDiffAt ℂ 2 (e' ∘ e.symm) (e x) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω e.symm (e x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω e' (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he')).contMDiffAt
      (e'.open_source.mem_nhds hx')
  exact (h2.comp (e x) h1).contDiffAt.of_le le_top

/-- The Levi form of a function is positive in one chart when it is positive in another. -/
theorem levi_pos {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ} {x : V} {e e' : OpenPartialHomeomorph V (ℂ × ℂ)}
    (he : e ∈ atlas (ℂ × ℂ) V) (he' : e' ∈ atlas (ℂ × ℂ) V) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hρ : ContDiffAt ℝ 2 (ρ ∘ e.symm) (e x))
    (h : ∀ v : ℂ × ℂ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (ρ ∘ e.symm)) (e x) v v +
      fderiv ℝ (fderiv ℝ (ρ ∘ e.symm)) (e x) (Complex.I • v) (Complex.I • v)) {v : ℂ × ℂ}
    (hv : v ≠ 0) : 0 < fderiv ℝ (fderiv ℝ (ρ ∘ e'.symm)) (e' x) v v +
      fderiv ℝ (fderiv ℝ (ρ ∘ e'.symm)) (e' x) (Complex.I • v) (Complex.I • v) := by
  have hg := contDiffAt_changeOfChart he' he hx' hx
  have hh := contDiffAt_changeOfChart he he' hx hx'
  have hgx : (e ∘ e'.symm) (e' x) = e x := congrArg e (e'.left_inv hx')
  have hnear : ∀ᶠ z in 𝓝 (e' x), e'.symm z ∈ e.source ∧ z ∈ e'.target :=
    ((e'.continuousAt_symm (e'.map_source hx')).eventually
      (e.open_source.mem_nhds (by rwa [e'.left_inv hx']))).and
        (e'.open_target.mem_nhds (e'.map_source hx'))
  have h1 : ρ ∘ e'.symm =ᶠ[𝓝 (e' x)] (ρ ∘ e.symm) ∘ e ∘ e'.symm :=
    hnear.mono fun z hz => (congrArg ρ (e.left_inv hz.1)).symm
  have h2 : (e' ∘ e.symm) ∘ e ∘ e'.symm =ᶠ[𝓝 (e' x)] id := hnear.mono fun z hz =>
    (congrArg e' (e.left_inv hz.1)).trans (e'.right_inv hz.2)
  have h3 : fderiv ℂ (e ∘ e'.symm) (e' x) v ≠ 0 := fun h0 => hv <| by
    have h4 := fderiv_comp (e' x) (g := e' ∘ e.symm) (f := e ∘ e'.symm)
      ((hgx ▸ hh).differentiableAt (by simp)) (hg.differentiableAt (by simp))
    rw [h2.fderiv_eq, fderiv_id] at h4
    have h5 := congrArg (fun L => L v) h4
    simpa [h0] using h5
  rw [h1.fderiv.fderiv_eq, levi_comp (hgx ▸ hρ) hg, hgx]
  exact h _ h3

/-- Strict plurisubharmonicity may be read in any chart of the complex surface: the transition
maps are holomorphic, so the Levi form does not depend on the coordinates. -/
theorem isStrictlyPlurisubharmonicAt_iff {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {x : V} {e : OpenPartialHomeomorph V (ℂ × ℂ)}
    (he : e ∈ atlas (ℂ × ℂ) V) (hx : x ∈ e.source) :
    IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x ↔ ∀ v : ℂ × ℂ, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (ρ ∘ e.symm)) (e x) v v +
        fderiv ℝ (fderiv ℝ (ρ ∘ e.symm)) (e x) (Complex.I • v) (Complex.I • v) := by
  have hc : ContDiffAt ℝ 2 (ρ ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) := by
    have h : ContDiffAt ℝ ∞ (ρ ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) := by
      simpa [contDiffWithinAt_univ, chartAt_self_eq] using (contMDiffAt_iff.1 (hρ x)).2
    exact h.of_le (by norm_cast)
  have hg := contDiffAt_changeOfChart he (chart_mem_atlas _ x) hx (mem_chart_source _ x)
  have he' : ContDiffAt ℝ 2 (ρ ∘ e.symm) (e x) := by
    refine (ContDiffAt.comp (e x) (g := ρ ∘ (chartAt (ℂ × ℂ) x).symm) ?_
      (hg.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
    · rwa [Function.comp_apply, e.left_inv hx]
    · filter_upwards [(e.continuousAt_symm (e.map_source hx)).eventually
        ((chartAt (ℂ × ℂ) x).open_source.mem_nhds (by
          rw [e.left_inv hx]
          exact mem_chart_source _ x))] with z hz
      exact (congrArg ρ ((chartAt (ℂ × ℂ) x).left_inv hz)).symm
  exact ⟨fun h v hv => levi_pos (chart_mem_atlas _ x) he (mem_chart_source _ x) hx hc h hv,
    fun h v hv => levi_pos he (chart_mem_atlas _ x) hx (mem_chart_source _ x) he' h hv⟩

/-- The determinant of four vectors in real coordinates. -/
theorem isPositiveFrame_iff (u : Fin 4 → ℂ × ℂ) : IsSteinFillable.IsPositiveFrame u ↔
    0 < frameDet !₂[(u 0).1.re, (u 0).1.im, (u 0).2.re, (u 0).2.im]
      !₂[(u 1).1.re, (u 1).1.im, (u 1).2.re, (u 1).2.im]
      !₂[(u 2).1.re, (u 2).1.im, (u 2).2.re, (u 2).2.im]
      !₂[(u 3).1.re, (u 3).1.im, (u 3).2.re, (u 3).2.im] := by
  rw [IsSteinFillable.IsPositiveFrame, frameDet, Manifold3.det_basisFun_fin_four]
  refine (congrArg ((0 : ℝ) < ·) ?_).to_iff
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The real basis `1, i` of the two factors is positive; with one factor conjugated it is not. -/
theorem isPositiveFrame_values :
    IsSteinFillable.IsPositiveFrame ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] ∧
      ¬ IsSteinFillable.IsPositiveFrame ![(1, 0), (Complex.I, 0), (0, 1), (0, -Complex.I)] ∧
      IsSteinFillable.IsPositiveFrame ![(⟨-2, 3⟩, 0), (⟨-1, 1⟩, 0), (0, 1), (0, Complex.I)] := by
  rw [isPositiveFrame_iff, isPositiveFrame_iff, isPositiveFrame_iff]
  simp only [frameDet, Manifold3.det_basisFun_fin_four, Matrix.cons_val]
  norm_num

/-- At a boundary point with outward normal `1` in the first factor the boundary frame is
`i, 1, i`, not with the last two swapped, and the complex tangencies are cooriented by the
imaginary part of the first factor, not by its negative. -/
theorem boundary_values :
    IsSteinFillable.IsBoundaryFrame (fun n => n.1.re) ![(Complex.I, 0), (0, 1), (0, Complex.I)] ∧
      ¬ IsSteinFillable.IsBoundaryFrame (fun n => n.1.re)
        ![(Complex.I, 0), (0, Complex.I), (0, 1)] ∧
      IsSteinFillable.IsComplexTangency (fun n => n.1.re) id (fun v : ℂ × ℂ => v.1.im) ∧
      ¬ IsSteinFillable.IsComplexTangency (fun n => n.1.re) id (fun v : ℂ × ℂ => -v.1.im) := by
  refine ⟨fun n hn => ?_, fun h => ?_, fun v => by simp, fun h => ?_⟩
  · rw [isPositiveFrame_iff]
    simp only [frameDet, Manifold3.det_basisFun_fin_four, Matrix.cons_val, Fin.cons_zero,
      show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl,
      show (2 : Fin 4) = Fin.succ (1 : Fin 3) from rfl,
      show (3 : Fin 4) = Fin.succ (2 : Fin 3) from rfl, Fin.cons_succ]
    simpa using hn
  · have h1 := h (1, 0) (by simp)
    rw [isPositiveFrame_iff] at h1
    simp only [frameDet, Manifold3.det_basisFun_fin_four, Matrix.cons_val_zero,
      Matrix.cons_val] at h1
    simp only [show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl,
      show (2 : Fin 4) = Fin.succ (1 : Fin 3) from rfl,
      show (3 : Fin 4) = Fin.succ (2 : Fin 3) from rfl, Fin.cons_zero, Fin.cons_succ,
      Matrix.cons_val] at h1
    norm_num at h1
  · have h1 := h (Complex.I, 0)
    simp at h1
    norm_num at h1

/-- Four-space as `ℂ²`, the coordinates `0, 2` and `1, 3` being the two factors. -/
def toComplex : E4 →L[ℝ] ℂ × ℂ :=
  let e : Fin 4 → E4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  ((e 0).smulRight (1 : ℂ) + (e 2).smulRight Complex.I).prod
    ((e 1).smulRight (1 : ℂ) + (e 3).smulRight Complex.I)

/-- The coordinates of a point. -/
theorem toComplex_apply (y : E4) :
    toComplex y = (⟨y 0, y 2⟩, ⟨y 1, y 3⟩) := by
  simp [toComplex, Prod.ext_iff, Complex.ext_iff]

/-- The three-sphere in `ℂ²`. -/
def inclusion (x : S3) : ℂ × ℂ :=
  toComplex (x : E4)

/-- Its differential. -/
theorem mfderiv_inclusion (x : S3) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) inclusion x v = toComplex (img x v) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have h := mfderiv_comp x (I := 𝓡 3) (g := toComplex) (f := (Subtype.val : S3 → E4))
    (toComplex.contMDiff.mdifferentiableAt h0)
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt h0)
  rw [show inclusion = toComplex ∘ (Subtype.val : S3 → E4) from rfl, h, mfderiv_eq_fderiv,
    toComplex.fderiv]
  rfl

/-- The differential of `|z|² + |w|²` at a point of the sphere. -/
theorem mfderiv_quad (x : S3) (n : ℂ × ℂ) :
    (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (quad 1 1) (inclusion x) n) =
      2 * ((x : E4) 0 * n.1.re + (x : E4) 2 * n.1.im + ((x : E4) 1 * n.2.re +
        (x : E4) 3 * n.2.im)) := by
  show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (quad 1 1) (inclusion x) n = _
  rw [mfderiv_eq_fderiv, (hasFDerivAt_quad 1 1 _).fderiv]
  exact (quadDeriv_apply 1 1 _ n).trans (by rw [inclusion, toComplex_apply]; ring)

/-- The coordinates of a point of the sphere have squares with sum one. -/
theorem sum_sq (x : S3) :
    (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (x : E4)
  rw [norm_eq_of_mem_sphere x, Fin.sum_univ_four] at h
  linarith

/-- For three vectors orthogonal to a unit vector `X` the determinant after `N` is the component
of `N` along `X` times the determinant after `X`. -/
theorem frameDet_of_orthogonal {X A B C : E4} (N : E4)
    (hx : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 = 1)
    (ha : X 0 * A 0 + X 1 * A 1 + X 2 * A 2 + X 3 * A 3 = 0)
    (hb : X 0 * B 0 + X 1 * B 1 + X 2 * B 2 + X 3 * B 3 = 0)
    (hc : X 0 * C 0 + X 1 * C 1 + X 2 * C 2 + X 3 * C 3 = 0) :
    frameDet N A B C =
      (X 0 * N 0 + X 1 * N 1 + X 2 * N 2 + X 3 * N 3) * frameDet X A B C := by
  have key : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * frameDet N A B C =
      (X 0 * N 0 + X 1 * N 1 + X 2 * N 2 + X 3 * N 3) * frameDet X A B C +
        (X 0 * A 0 + X 1 * A 1 + X 2 * A 2 + X 3 * A 3) * frameDet N X B C -
        (X 0 * B 0 + X 1 * B 1 + X 2 * B 2 + X 3 * B 3) * frameDet N X A C +
        (X 0 * C 0 + X 1 * C 1 + X 2 * C 2 + X 3 * C 3) * frameDet N X A B := by
    simp only [frameDet, Manifold3.det_basisFun_fin_four]
    ring
  rw [hx, ha, hb, hc] at key
  linarith

/-- Example and non-example: the unit ball is a Stein domain, the half space `re z ≤ 1` is not. -/
theorem isSteinDomain_values :
    IsSteinFillable.IsSteinDomain (quad 1 1) 1 ∧
      ¬ IsSteinFillable.IsSteinDomain (fun p : ℂ × ℂ => p.1.re) 1 := by
  refine ⟨⟨?_, ?_, fun x _ => (isStrictlyPlurisubharmonicAt_values x).1, fun x hx h => ?_⟩,
    fun h => (isStrictlyPlurisubharmonicAt_values 0).2.2 (h.2.2.1 0 (by simp))⟩
  · have hre : ContDiff ℝ ∞ (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
    exact (by unfold quad; fun_prop : ContDiff ℝ ∞ (quad 1 1)).contMDiff
  · refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by unfold quad; fun_prop) continuous_const)
      (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1) |>.subset fun p hp => ?_)
    have hp' : p.1.re ^ 2 + p.1.im ^ 2 + (p.2.re ^ 2 + p.2.im ^ 2) ≤ 1 := by
      simpa [quad] using hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, ← sq_le_one_iff₀ (norm_nonneg _),
      ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    constructor <;> nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im, sq_nonneg p.2.re,
      sq_nonneg p.2.im]
  · have h2 : fderiv ℝ (quad 1 1) x x = 0 := by
      rw [mfderiv_eq_fderiv] at h
      rw [show fderiv ℝ (quad 1 1) x = 0 from h]; rfl
    rw [(hasFDerivAt_quad 1 1 x).fderiv, quadDeriv_apply] at h2
    have hx' : x.1.re ^ 2 + x.1.im ^ 2 + (x.2.re ^ 2 + x.2.im ^ 2) = 1 := by
      simpa [quad] using hx
    nlinarith

/-- Example: the standard structure of the three-sphere is Stein fillable, by the unit ball. -/
theorem isSteinFillable_sphere :
    IsSteinFillable (-Manifold.sphereOrientation 3) tiltedForm := by
  refine ⟨isContactForm_tiltedForm, ℂ × ℂ, inferInstance, inferInstance, inferInstance,
    inferInstance, quad 1 1, 1, inclusion, isSteinDomain_values.1, ?_, ?_, fun y => ?_, ?_,
    fun y b hb n hn => ?_, fun y v => ?_⟩
  · refine (toComplex.continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun x y hxy => Subtype.ext ?_) |>.isEmbedding
    simp only [Function.comp_apply, toComplex_apply, Prod.ext_iff, Complex.ext_iff] at hxy
    ext i; fin_cases i
    exacts [hxy.1.1, hxy.2.1, hxy.1.2, hxy.2.2]
  · have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
    exact toComplex.contMDiff.comp (contMDiff_coe_sphere (n := 3))
  · intro v w hvw
    rw [mfderiv_inclusion, mfderiv_inclusion, toComplex_apply, toComplex_apply] at hvw
    refine injective_mvfderiv_coe_sphere_three y ?_
    show img y v = img y w
    ext i; fin_cases i
    exacts [congrArg (fun p : ℂ × ℂ => p.1.re) hvw, congrArg (fun p : ℂ × ℂ => p.2.re) hvw,
      congrArg (fun p : ℂ × ℂ => p.1.im) hvw, congrArg (fun p : ℂ × ℂ => p.2.im) hvw]
  · refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
    · rintro ⟨x, rfl⟩
      show quad 1 1 (toComplex (x : E4)) = 1
      rw [toComplex_apply]
      have := sum_sq x
      simp only [quad]
      linarith
    · have hp' : p.1.re ^ 2 + p.1.im ^ 2 + (p.2.re ^ 2 + p.2.im ^ 2) = 1 := by
        simpa [quad] using hp
      refine ⟨⟨!₂[p.1.re, p.2.re, p.1.im, p.2.im], ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
        simp
        linarith
      · show toComplex _ = p
        rw [toComplex_apply]
        simp
  · replace hn := lt_of_lt_of_eq hn (mfderiv_quad y n)
    have hF := frameDet_neg hb
    rw [isPositiveFrame_iff]
    simp only [Fin.cons_zero, show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl,
      show (2 : Fin 4) = Fin.succ (1 : Fin 3) from rfl,
      show (3 : Fin 4) = Fin.succ (2 : Fin 3) from rfl, Fin.cons_succ, mfderiv_inclusion,
      toComplex_apply]
    simp only [show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
      show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
    have key := frameDet_of_orthogonal !₂[n.1.re, n.2.re, n.1.im, n.2.im]
      (sum_sq y) (inner_img y (b (finCongr finrank_euclideanSpace_fin.symm 0)))
      (inner_img y (b (finCongr finrank_euclideanSpace_fin.symm 1)))
      (inner_img y (b (finCongr finrank_euclideanSpace_fin.symm 2)))
    have hneg := mul_neg_of_pos_of_neg hn hF
    rw [frameDet, Manifold3.det_basisFun_fin_four] at key ⊢
    simp only [Matrix.cons_val] at key hneg ⊢
    linear_combination key + (1 / 2) * hneg
  · show 0 < tiltedForm y (fun _ => v) ↔
      (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (quad 1 1) (inclusion y)
        (Complex.I • (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) inclusion y v))) < 0
    rw [mfderiv_quad, tiltedForm_apply y v _ rfl, mfderiv_inclusion, toComplex_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    constructor <;> intro h <;> nlinarith

/-- A manifold with a Stein fillable structure is compact, and its form is positive contact. -/
theorem isSteinFillable_compact {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsSteinFillable o α) :
    CompactSpace M ∧ IsContactForm o α := by
  obtain ⟨hα, V, _, _, _, _, ρ, c, ι, ⟨hρ, hK, -, -⟩, hι, -, -, hr, -⟩ := h
  refine ⟨⟨hι.isInducing.isCompact_iff.2 ?_⟩, hα⟩
  rw [image_univ, hr]
  exact hK.of_isClosed_subset (isClosed_eq hρ.continuous continuous_const) fun x hx => hx.le

/-- Non-example: the standard contact structure of `ℝ³` is not Stein fillable. -/
theorem not_isSteinFillable_space :
    ¬ IsSteinFillable (Orientation.euclidean 3) (RadialForm.radialForm (fun _ => 1) fun _ => 1) :=
  fun h => by
    have := (isSteinFillable_compact h).1
    exact not_compactSpace_iff.2 inferInstance this

/-- Non-example: with the other orientation the sphere's structure is not Stein fillable. -/
theorem not_isSteinFillable_sphere :
    ¬ IsSteinFillable (Manifold.sphereOrientation 3) tiltedForm := fun h => by
  let x : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨b, hb⟩ := sphereOrientation_exists_basis_at_single 3 x rfl
  have hpos := (isSteinFillable_compact h).2.2 x b
    (sphereOrientation_positive_basis_at_single 3 x rfl b hb.1)
  have hneg := frameDet_pos (sphereOrientation_positive_basis_at_single 3 x rfl b hb.1)
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hv, wedgeOne_apply_two] at hpos
  simp only [ContinuousLinearMap.mul_apply'] at hpos
  rw [extDeriv_tiltedForm, extDeriv_tiltedForm, extDeriv_tiltedForm,
    tiltedForm_apply x _ _ rfl, tiltedForm_apply x _ _ rfl, tiltedForm_apply x _ _ rfl] at hpos
  rw [frameDet, Manifold3.det_basisFun_fin_four] at hneg
  simp only [Matrix.cons_val] at hneg hpos
  nlinarith

end SteinFillableSanity

end Manifold3

end

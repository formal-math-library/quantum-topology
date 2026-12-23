/-
A connection with anti-self-dual curvature on the line times space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Liouville
import Canon.Lemmas.InstantonFloer.Webs.FlatCylinder

/-!
# A curved connection on the flat cylinder

For a holomorphic function `h` the form `Re h dx₂ + Im h dx₃` on the line times space, with `h` at
`t + i x₁` and with values in the multiples of one generator of the rotations, has anti-self-dual
curvature, by the equations of Cauchy and Riemann.  Here `h w = exp (-w ^ 2)`, which decays at both
ends with all derivatives.
-/

noncomputable section

namespace Supplements

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open InstantonWeb.FlatCylinder

namespace CurvedConnection

/-- The holomorphic function of the example. -/
def gauss (w : ℂ) : ℂ := Complex.exp (-w ^ 2)

/-- Its derivative. -/
def gaussDeriv (w : ℂ) : ℂ := -2 * w * gauss w

/-- The function is holomorphic, with this derivative. -/
theorem hasDerivAt_gauss (w : ℂ) : HasDerivAt gauss (gaussDeriv w) w := by
  refine ((hasDerivAt_id w).pow 2).neg.cexp.congr_deriv ?_
  simp [gaussDeriv, gauss]
  ring

/-- The real part of the derivative on the real line. -/
theorem re_gaussDeriv (t : ℝ) : (gaussDeriv t).re = -2 * t * Real.exp (-t ^ 2) := by
  have h : gaussDeriv t = ((-2 * t * Real.exp (-t ^ 2) : ℝ) : ℂ) := by simp [gaussDeriv, gauss]
  rw [h, Complex.ofReal_re]

/-- The function is smooth, over the real and over the complex numbers. -/
theorem contDiff_gauss {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] :
    ContDiff 𝕜 ∞ gauss :=
  Complex.contDiff_exp.comp (contDiff_id.pow 2).neg

/-- The coefficients of the form: the real part on `dx₂` and the imaginary part on `dx₃`. -/
def coefficient : Fin 4 → ℂ →L[ℝ] ℝ := ![0, 0, Complex.reCLM, Complex.imCLM]

/-- The complex numbers to which `t + i x₁` takes the axes. -/
def direction : Fin 4 → ℂ := ![1, Complex.I, 0, 0]

/-- The complex coordinate `t + i x₁`. -/
def complexPart : Coord 4 →L[ℝ] ℂ :=
  ∑ κ, (EuclideanSpace.proj κ : Coord 4 →L[ℝ] ℝ).smulRight (direction κ)

/-- The components of the form. -/
def component (μ : Fin 4) (z : Coord 4) : End3 :=
  coefficient μ (gauss (complexPart z)) • generator

/-- The components are smooth. -/
theorem contDiff_component (μ : Fin 4) : ContDiff ℝ ∞ (component μ) :=
  (((coefficient μ).contDiff.comp contDiff_gauss).comp complexPart.contDiff).smul contDiff_const

/-- The derivatives of the components. -/
theorem hasFDerivAt_component (μ : Fin 4) (z : Coord 4) :
    HasFDerivAt (component μ) (((coefficient μ).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ (gaussDeriv (complexPart z))).restrictScalars ℝ).comp
        complexPart)).smulRight generator) z :=
  ((coefficient μ).hasFDerivAt.comp z (((hasDerivAt_gauss _).hasFDerivAt.restrictScalars ℝ).comp z
    complexPart.hasFDerivAt)).smul_const generator

open Classical in
/-- The form on the line times space. -/
def form : FrameOneForm lineCharts :=
  fun j z μ => if z 0 ∈ window j then component μ z else 0

/-- In a chart the form has these components. -/
theorem form_eq {j : Option Bool} {z : Coord 4} (hz : z 0 ∈ window j) (μ : Fin 4) :
    form j z μ = component μ z := if_pos hz

/-- The form is a connection on the trivial bundle. -/
theorem isConnection_form : lineTrivial.IsConnection form := by
  refine ⟨fun j μ => (contDiff_component μ).contDiffOn.congr fun z hz => form_eq hz.1 μ,
    fun j z hz => funext fun μ => if_neg fun h => hz ⟨h, trivial⟩, fun j z μ => ?_,
    fun i j U ψ hl r hr _ μ => ?_⟩
  · unfold form component
    split
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · obtain ⟨e, e'⟩ := lineCharts_lift hl hr
    have hi : r 0 ∈ window i := (hl.2.1 hr).1
    have hj : r 0 ∈ window j := e ▸ (hl.2.2.1 hr).1
    simp [e, e', form_eq hi, form_eq hj, lineTrivial, pderiv, Matrix.one_apply, zero_smul_end]

/-- The connection on the trivial bundle, marked everywhere. -/
def connection : MarkedConnection lineCharts univ ∅ where
  bundle := lineTrivial
  form := form
  isConnection := isConnection_form
  spin := lineLift
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- The form on space at the time `t`. -/
def sliceForm (t : ℝ) : FrameOneForm (smoothAtlas 3) :=
  fun _ x μ => component μ.succ (joinTime t x)

/-- The entries of the curvature. -/
def entry (z : Coord 4) (μ ν : Fin 4) : ℝ :=
  coefficient ν (direction μ * gaussDeriv (complexPart z)) -
    coefficient μ (direction ν * gaussDeriv (complexPart z))

/-- The components commute, as they are multiples of one generator. -/
theorem component_mul_comm (μ ν : Fin 4) (z : Coord 4) :
    component μ z * component ν z = component ν z * component μ z :=
  ContinuousLinearMap.ext fun v => by
    simp only [component, mul_apply_eq_comp, smul_apply, map_smul]
    exact smul_comm _ _ _

/-- The curvature of the form. -/
theorem curvature_form {j : Option Bool} {z : Coord 4} (hz : z 0 ∈ window j) (μ ν : Fin 4) :
    curvature form j z μ ν = entry z μ ν • generator := by
  have h (κ l : Fin 4) : pderiv κ (fun y => form j y l) z =
      coefficient l (direction κ * gaussDeriv (complexPart z)) • generator := by
    have ev : (fun y => form j y l) =ᶠ[𝓝 z] component l := by
      filter_upwards [((isOpen_window j).preimage (PiLp.continuous_apply 2 _ 0)).mem_nhds hz] with
        y hy using form_eq hy l
    rw [pderiv, ev.fderiv_eq, (hasFDerivAt_component l z).fderiv]
    simp [complexPart]
  simp only [curvature, h, form_eq hz, component_mul_comm μ ν, entry]
  module

/-- The curvature of the form at one time has the spatial entries. -/
theorem curvature_sliceForm (t : ℝ) (i : (smoothAtlas 3).Index) (x : Coord 3) (μ ν : Fin 3) :
    curvature (sliceForm t) i x μ ν = entry (joinTime t x) μ.succ ν.succ • generator := by
  let L : Coord 3 →L[ℝ] Coord 4 :=
    ∑ κ, (EuclideanSpace.proj κ : Coord 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single κ.succ 1)
  have e : joinTime t = fun y => joinTime t 0 + L y := funext fun y => coord_ext fun k => by
    cases k using Fin.cases <;> simp [joinTime, L, Pi.single_apply]
  have h (κ l : Fin 3) : pderiv κ (fun y => sliceForm t i y l) x =
      coefficient l.succ (direction κ.succ * gaussDeriv (complexPart (joinTime t x))) •
        generator := by
    have hL : HasFDerivAt (joinTime t) L x := e ▸ L.hasFDerivAt.const_add _
    rw [pderiv]
    erw [((hasFDerivAt_component l.succ _).comp x hL).fderiv]
    simp [complexPart, L]
  simp only [curvature, h]
  simp only [sliceForm, component_mul_comm μ.succ ν.succ, entry]
  module

/-- In a disc of radius one about `w` the function is at most a constant times `exp (-|Re w|)`. -/
theorem norm_gauss_le {R : ℝ} {w z : ℂ} (hw : |w.im| ≤ R) (hz : z ∈ Metric.sphere w 1) :
    ‖gauss z‖ ≤ Real.exp ((R + 1) ^ 2 + 5 / 4) * Real.exp (-|w.re|) := by
  have hd : ‖z - w‖ = 1 := by rwa [Metric.mem_sphere, dist_eq_norm] at hz
  have h1 : |w.re| - |z.re| ≤ 1 := (abs_sub_abs_le_abs_sub _ _).trans
    (by rw [abs_sub_comm]; exact hd ▸ Complex.abs_re_le_norm (z - w))
  have h2 : |z.im| - |w.im| ≤ 1 :=
    (abs_sub_abs_le_abs_sub _ _).trans (hd ▸ Complex.abs_im_le_norm (z - w))
  have h3 : |z.im| ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have h4 : (-z ^ 2).re = |z.im| ^ 2 - |z.re| ^ 2 := by
    rw [sq_abs, sq_abs]
    simp [sq]
  rw [gauss, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (|z.re| - 1 / 2)]

/-- So are its derivatives. -/
theorem norm_iteratedFDeriv_gauss_le (k : ℕ) {R : ℝ} {w : ℂ} (hw : |w.im| ≤ R) :
    ‖iteratedFDeriv ℝ k gauss w‖ ≤
      k.factorial * (Real.exp ((R + 1) ^ 2 + 5 / 4) * Real.exp (-|w.re|)) := by
  have h : ContDiffAt ℂ k gauss w := contDiff_gauss.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [← h.restrictScalars_iteratedFDeriv, Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos
    (contDiff_gauss (𝕜 := ℂ).differentiable (by simp)).diffContOnCl fun z hz => norm_gauss_le hw hz

/-- A path that agrees with the form far out is exponentially small there. -/
theorem isExpSmall_of_eq {O T : Set ℝ} (hO : IsOpen O) (hT : T ⊆ O)
    {u : ℝ → FramePair (smoothAtlas 3)}
    (h : ∀ t ∈ O, ∀ i x, (u t).1 i x = 0 ∧ ∀ μ, (u t).2 i x μ = sliceForm t i x μ) :
    IsExpSmall T u := by
  refine ⟨1, one_pos, fun i C hC _ k => ?_⟩
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  let L : ℝ × Coord 3 →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (1 : ℂ) +
    ((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ (Coord 3))).smulRight
      Complex.I
  let Φ (μ : Fin 3) : ℂ →L[ℝ] End3 := (coefficient μ.succ).smulRight generator
  refine ⟨(∑ μ, ‖Φ μ‖) * (k.factorial * Real.exp ((R + 1) ^ 2 + 5 / 4)) * ‖L‖ ^ k,
    fun t ht x hx => ?_⟩
  have hO' := (hO.preimage continuous_fst).mem_nhds (x := (t, x)) (hT ht)
  refine ⟨?_, fun μ => ?_⟩
  · have e : (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [hO'] with p hp using (h _ hp i _).1
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
    positivity
  · have e : (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) =ᶠ[𝓝 (t, x)] Φ μ ∘ gauss ∘ L := by
      filter_upwards [hO'] with p hp
      rw [(h _ hp i _).2 μ]
      simp [Φ, L, sliceForm, component, complexPart, joinTime, direction, Fin.sum_univ_succ]
    have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hx' : |(L (t, x)).im| ≤ R := by
      simpa [L] using (PiLp.norm_apply_le x 0).trans (hR x hx)
    have h1 := (Φ μ).norm_iteratedFDeriv_comp_left (x := (t, x)) (n := k)
      (contDiff_gauss.comp L.contDiff).contDiffAt hk
    rw [L.iteratedFDeriv_comp_right contDiff_gauss _ hk] at h1
    have h2 := ((iteratedFDeriv ℝ k gauss (L (t, x))).norm_compContinuousLinearMap_le
      fun _ => L).trans (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_gauss_le k hx')
        (by positivity))
    have h3 : ‖Φ μ‖ ≤ ∑ μ, ‖Φ μ‖ := Finset.single_le_sum (f := fun μ => ‖Φ μ‖)
      (fun ν _ => (Φ ν).opNorm_nonneg) (Finset.mem_univ μ)
    rw [show (L (t, x)).re = t by simp [L], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h2
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds, neg_one_mul]
    exact (h1.trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))).trans_eq (by ring)

end CurvedConnection

end Supplements

end

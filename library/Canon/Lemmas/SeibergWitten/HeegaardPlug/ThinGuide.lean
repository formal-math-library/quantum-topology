/-
The one-forms of guides in thin layers.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.REG.SmoothOperations
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLength

/-!
# The one-forms of guides in thin layers

We look at guides in layers `0 < t < 2 * μ`, in the time `τ = t / μ`. Their curves are nearly
holomorphic there: the error is of order one in `μ`. Then the one-form that turns the lines is of
order one in `μ`, its part along the first coordinate is of order two, and the new field differs
from the lines by the order one.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsThinGuide`: families of guides in thin layers.

## Main results

* `SeibergWitten.HeegaardPlug.IsThinGuide.exists_form_eq`: the one-forms.
* `SeibergWitten.HeegaardPlug.exists_norm_curlField_le`: the fields.
-/

open Complex FloerAnalysis Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-! ### Lengths -/

theorem quarterTurn_ofReal_mul (ν a : ℂ) (r : ℝ) :
    quarterTurn ν (r * a) = r * quarterTurn ν a := by
  simp only [quarterTurn, re_ofReal_mul, im_ofReal_mul]
  push_cast
  ring

/-- The square of a length, as a sum of squares. -/
theorem turnSq_eq {ν : ℂ} (hν : ν.im ≠ 0) (u : ℂ × ℝ) :
    turnSq ν u = ν.im * (u.1.re - ν.re / ν.im * u.1.im) ^ 2 + u.1.im ^ 2 / ν.im + u.2 ^ 2 := by
  simp only [turnSq, quarterTurn, mul_im, mul_re, conj_re, conj_im, sub_re, sub_im, add_re, add_im,
    ofReal_re, ofReal_im, one_re, one_im, ← ofReal_div]
  field_simp
  ring

/-- The change of the square of a length. -/
theorem fderiv_turnSq {ν : ℂ} (hν : ν.im ≠ 0) (u a : ℂ × ℝ) :
    fderiv ℝ (turnSq ν) u a / 2 = (conj u.1 * quarterTurn ν a.1).im + u.2 * a.2 := by
  have h1 : HasFDerivAt (fun u : ℂ × ℝ => u.1.re) (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) u :=
    reCLM.hasFDerivAt.comp u hasFDerivAt_fst
  have h2 : HasFDerivAt (fun u : ℂ × ℝ => u.1.im) (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) u :=
    imCLM.hasFDerivAt.comp u hasFDerivAt_fst
  have h3 := ((((h1.sub (h2.const_mul (ν.re / ν.im))).pow 2).const_mul ν.im).add
    ((h2.pow 2).mul_const ν.im⁻¹)).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).pow 2)
  have h4 := h3.congr_of_eventuallyEq (f₁ := turnSq ν) (Filter.Eventually.of_forall fun u => by
    rw [turnSq_eq hν, div_eq_mul_inv]
    rfl)
  rw [h4.fderiv]
  simp [quarterTurn]
  field_simp
  ring

/-! ### Thin layers -/

/-- The points `(s, τ)` with `0 < τ < 2`. -/
def thinLayer : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 2

/-- The points `(s, z, τ)` with `0 < τ < 2` and `|z.im| < r`. -/
def thinStrip (r : ℝ) : Set (ℝ × ℂ × ℝ) := univ ×ˢ {z | |z.im| < r} ×ˢ Ioo 0 2

theorem isOpen_thinLayer : IsOpen thinLayer := isOpen_univ.prod isOpen_Ioo

theorem isOpen_thinStrip (r : ℝ) : IsOpen (thinStrip r) :=
  isOpen_univ.prod ((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod
    isOpen_Ioo)

/-- The functions `f i`, multiplied by the factor `W s`, are bounded in the layer, with all
derivatives. -/
def HasThinBounds {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (W : ℝ → ℝ)
    (f : ι → ℝ × ℝ → Y) : Prop :=
  HasUniformDerivBounds ⊤ (fun i x => W x.1 • f i x) thinLayer

/-- The factor one. -/
theorem hasThinBounds_one {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ι → ℝ × ℝ → Y} : HasThinBounds (fun _ => 1) f ↔ HasUniformDerivBounds ⊤ f thinLayer := by
  simp only [HasThinBounds, one_smul]

/-- The change in the time has the same factors. -/
theorem HasThinBounds.fderiv_snd {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : ℝ → ℝ}
    {f : ι → ℝ × ℝ → Y} (hW : HasThinBounds W f) (hf : HasUniformDerivBounds ⊤ f thinLayer) :
    HasThinBounds W fun i x => fderiv ℝ (f i) x (0, 1) := by
  refine (hW.fderiv_apply isOpen_thinLayer (0, 1)).congr fun i x hx => ?_
  have h1 := (((hf.1 i).contDiffAt (isOpen_thinLayer.mem_nhds hx)).differentiableAt (by simp))
  have h2 := (((hW.1 i).contDiffAt (isOpen_thinLayer.mem_nhds hx)).differentiableAt (by simp))
  refine (congrArg (W x.1 • ·) h1.lineDeriv_eq_fderiv.symm).trans
    (Eq.trans ?_ h2.lineDeriv_eq_fderiv)
  simp [lineDeriv, deriv_fun_const_smul_field]

/-- The change in the first coordinate, for exponential factors. -/
theorem bounds_exp_smul_fderiv {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {c : ℝ} {f : ι → ℝ × X → Y} {s : Set (ℝ × X)}
    (hs : IsOpen s) (hf : HasUniformDerivBounds ⊤ f s)
    (hc : HasUniformDerivBounds ⊤ (fun i x => Real.exp (c * x.1) • f i x) s) :
    HasUniformDerivBounds ⊤ (fun i x => Real.exp (c * x.1) • fderiv ℝ (f i) x (1, 0)) s := by
  refine ((hc.fderiv_apply hs (1, 0)).sub (hc.clm_comp (c • ContinuousLinearMap.id ℝ Y)
    hs.uniqueDiffOn) hs.uniqueDiffOn).congr fun i x hx => ?_
  have h1 := ((hf.1 i).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun x : ℝ × X => Real.exp (c * x.1)) _ x :=
    (hasFDerivAt_fst.const_mul c).exp
  refine eq_sub_of_add_eq (Eq.trans ?_
    (DFunLike.congr_fun (h2.smul h1.hasFDerivAt).fderiv (1, 0)).symm)
  simp [smul_smul, mul_comm]

/-- The second coordinate and the time are bounded, with their derivatives. -/
theorem bounds_thinStrip {ι : Type*} (r : ℝ) :
    HasUniformDerivBounds ⊤ (fun (_ : ι) x => (x.2.1.im, x.2.2)) (thinStrip r) :=
  ((HasUniformDerivBounds.of_clm (ContinuousLinearMap.id ℝ (ℝ × ℝ))
    ((Metric.isBounded_Ioo (-r) r).prod (Metric.isBounded_Ioo 0 2))
    (isOpen_Ioo.prod isOpen_Ioo).uniqueDiffOn).comp_affine (isOpen_Ioo.prod isOpen_Ioo).uniqueDiffOn
    (isOpen_thinStrip r).uniqueDiffOn (fun _ => (imCLM.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))) (fun _ => 0) (fun _ => le_rfl)
    fun _ x hx => by simpa using ⟨abs_lt.1 hx.2.1, hx.2.2⟩).congr fun _ _ _ => (zero_add _).symm

/-- The guides `E i` in the layers `0 < t < 2 * μ i`. In the time `τ = t / μ i` the quarter turn
takes `1` to `ν (z, τ)`, and the curve is `ξ i (s, τ)`. Its speed is `b i`, and `μ i * e i` is the
error in the equation of a holomorphic curve. -/
structure IsThinGuide {ι : Type*} (w δ σ : ℝ) (ν : ℂ × ℝ → ℂ) (μ : ι → ℝ) (E : ι → Guide)
    (ξ b e : ι → ℝ × ℝ → ℂ) : Prop where
  pos : 0 < δ
  contDiffOn_turn : ContDiffOn ℝ ∞ ν ({z | |z.im| < δ} ×ˢ univ)
  im_pos (z : ℂ) (τ : ℝ) (hz : |z.im| < δ) : 0 < (ν (z, τ)).im
  mem_Ioo (i : ι) : μ i ∈ Ioo 0 1
  sign_eq (i : ι) : (E i).sign = σ
  period_eq (i : ι) : (E i).period = w
  turn_eq (i : ι) (z : ℂ) (τ : ℝ) (hz : |z.im| < δ) (hτ : τ ∈ Ioo 0 2) :
    (E i).turn (z, μ i * τ) = ν (z, τ)
  curve_eq (i : ι) (x : ℝ × ℝ) (hx : x ∈ thinLayer) : (E i).curve (x.1, μ i * x.2) = ξ i x
  abs_im_le (i : ι) (x : ℝ × ℝ) (hx : x ∈ thinLayer) : |(ξ i x).im| ≤ δ / 2
  bounds_curve : HasUniformDerivBounds ⊤ ξ thinLayer
  bounds_speed : HasUniformDerivBounds ⊤ b thinLayer
  bounds_error : HasUniformDerivBounds ⊤ e thinLayer
  fderiv_eq (i : ι) (x : ℝ × ℝ) (hx : x ∈ thinLayer) : fderiv ℝ (ξ i) x (0, 1) = μ i * b i x
  equation (i : ι) (x : ℝ × ℝ) (hx : x ∈ thinLayer) :
    b i x + σ * quarterTurn (ν (ξ i x, x.2)) (fderiv ℝ (ξ i) x (1, 0)) = μ i * e i x

/-- The derivative of a map in other linear coordinates. -/
private theorem fderiv_of_comp_eq {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X ≃L[ℝ] X') {F : X' → Y} {G : X → Y} {U : Set X} (hU : IsOpen U)
    (h : ∀ x ∈ U, F (L x) = G x) {x : X} (hx : x ∈ U) (u : X) :
    fderiv ℝ F (L x) (L u) = fderiv ℝ G x u := by
  have h1 : F ∘ L =ᶠ[𝓝 x] G := Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => h y hy
  rw [← h1.fderiv_eq, L.comp_right_fderiv]
  rfl

/-- The derivatives of a function of `(s, t)` in the time `t / m`. -/
private theorem fderiv_eq_of_stretch {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F G : ℝ × ℝ → Y} {m : ℝ} (hm : m ≠ 0) (h : ∀ x ∈ thinLayer, F (x.1, m * x.2) = G x)
    {x : ℝ × ℝ} (hx : x ∈ thinLayer) :
    fderiv ℝ F (x.1, m * x.2) (1, 0) = fderiv ℝ G x (1, 0) ∧
      m • fderiv ℝ F (x.1, m * x.2) (0, 1) = fderiv ℝ G x (0, 1) := by
  have h1 := fderiv_of_comp_eq ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 m hm))) isOpen_thinLayer h hx
  have h2 : fderiv ℝ F (x.1, m * x.2) (1, m * 0) = fderiv ℝ G x (1, 0) := h1 (1, 0)
  have h3 : fderiv ℝ F (x.1, m * x.2) (0, m * 1) = fderiv ℝ G x (0, 1) := h1 (0, 1)
  refine ⟨by simpa using h2, ?_⟩
  rw [← h3, ← map_smul]
  simp

namespace IsThinGuide

variable {ι : Type*} {w δ σ : ℝ} {ν : ℂ × ℝ → ℂ} {μ : ι → ℝ} {E : ι → Guide} {ξ b e : ι → ℝ × ℝ → ℂ}

/-- A part of a family. -/
theorem comp_index {κ : Type*} (h : IsThinGuide w δ σ ν μ E ξ b e) (j : κ → ι) :
    IsThinGuide w δ σ ν (fun i => μ (j i)) (fun i => E (j i)) (fun i => ξ (j i)) (fun i => b (j i))
      fun i => e (j i) where
  pos := h.pos
  contDiffOn_turn := h.contDiffOn_turn
  im_pos := h.im_pos
  mem_Ioo i := h.mem_Ioo (j i)
  sign_eq i := h.sign_eq (j i)
  period_eq i := h.period_eq (j i)
  turn_eq i := h.turn_eq (j i)
  curve_eq i := h.curve_eq (j i)
  abs_im_le i := h.abs_im_le (j i)
  bounds_curve := h.bounds_curve.comp_index j
  bounds_speed := h.bounds_speed.comp_index j
  bounds_error := h.bounds_error.comp_index j
  fderiv_eq i := h.fderiv_eq (j i)
  equation i := h.equation (j i)

theorem abs_im_lt (h : IsThinGuide w δ σ ν μ E ξ b e) (i : ι) {x : ℝ × ℝ} (hx : x ∈ thinLayer) :
    |(ξ i x).im| < δ :=
  (h.abs_im_le i x hx).trans_lt (half_lt_self h.pos)

theorem fderiv_curve (h : IsThinGuide w δ σ ν μ E ξ b e) (i : ι) {x : ℝ × ℝ} (hx : x ∈ thinLayer) :
    fderiv ℝ (E i).curve (x.1, μ i * x.2) (1, 0) = fderiv ℝ (ξ i) x (1, 0) ∧
      fderiv ℝ (E i).curve (x.1, μ i * x.2) (0, 1) = b i x := by
  have hμ := (h.mem_Ioo i).1.ne'
  obtain ⟨h1, h2⟩ := fderiv_eq_of_stretch hμ (h.curve_eq i) hx
  rw [h.fderiv_eq i x hx, real_smul] at h2
  exact ⟨h1, mul_left_cancel₀ (ofReal_ne_zero.2 hμ) h2⟩

/-- The sizes of the layers are bounded. -/
theorem bounds_size (h : IsThinGuide w δ σ ν μ E ξ b e) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (s : Set X) : HasUniformDerivBounds ⊤ (fun i (_ : X) => μ i) s :=
  .of_const (C := 1) fun i => by
    rw [Real.norm_of_nonneg (h.mem_Ioo i).1.le]
    exact (h.mem_Ioo i).2.le

/-- A smooth function of the points of the curve, and of functions with bounds, has bounds. -/
theorem bounds_comp (h : IsThinGuide w δ σ ν μ E ξ b e) {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [ProperSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : ι → ℝ × ℝ → Y} (hg : HasUniformDerivBounds ⊤ g thinLayer) {φ : (ℂ × ℝ) × Y → Z}
    (hφ : ContDiffOn ℝ ∞ φ (({z | |z.im| < δ} ×ˢ univ) ×ˢ univ)) :
    HasUniformDerivBounds ⊤ (fun i x => φ ((ξ i x, x.2), g i x)) thinLayer := by
  have ho : UniqueDiffOn ℝ thinLayer := isOpen_thinLayer.uniqueDiffOn
  have hτ : HasUniformDerivBounds ⊤ (fun (_ : ι) x => x.2) thinLayer :=
    ((HasUniformDerivBounds.of_clm (ContinuousLinearMap.id ℝ ℝ) (Metric.isBounded_Ioo 0 2)
      isOpen_Ioo.uniqueDiffOn).comp_affine isOpen_Ioo.uniqueDiffOn ho
      (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) (fun _ => 0) (fun _ => le_rfl)
      fun _ x hx => by simpa using hx.2).congr fun _ _ _ => by simp
  exact ((h.bounds_curve.prodMk hτ ho).prodMk hg ho).comp_contDiffOn ho
    (((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ).prod
      isOpen_univ) hφ (C := ({z : ℂ | |z.im| ≤ δ / 2} ×ˢ univ) ×ˢ univ)
    (((isClosed_le (continuous_abs.comp continuous_im) continuous_const).prod isClosed_univ).prod
      isClosed_univ) (prod_mono (prod_mono (fun z hz => lt_of_le_of_lt hz (half_lt_self h.pos))
      subset_rfl) subset_rfl) fun i x hx => ⟨⟨h.abs_im_le i x hx, trivial⟩, trivial⟩

/-- The product of two vectors depends smoothly on them and on the point. -/
theorem contDiffOn_product (h : IsThinGuide w δ σ ν μ E ξ b e) :
    ContDiffOn ℝ ∞ (fun q : (ℂ × ℝ) × ℂ × ℂ => (conj q.2.1 * quarterTurn (ν q.1) q.2.2).im)
      (({z | |z.im| < δ} ×ˢ univ) ×ˢ univ) := by
  refine imCLM.contDiff.comp_contDiffOn
    ((conjCLE.contDiff.comp_contDiffOn contDiffOn_snd.fst).mul fun q hq => ?_)
  exact (contDiffAt_quarterTurn (h.im_pos _ _ hq.1.1).ne' q.2.2).comp_contDiffWithinAt q
    (((h.contDiffOn_turn.comp contDiffOn_fst fun _ hp => hp.1) q hq).prodMk
      contDiffWithinAt_snd.snd)

theorem differentiableAt_product (h : IsThinGuide w δ σ ν μ E ξ b e) (i : ι) {x : ℝ × ℝ}
    (hx : x ∈ thinLayer) (u v : ℂ) :
    DifferentiableAt ℝ (fun z => (conj u * quarterTurn (ν (z, x.2)) v).im) (ξ i x) := by
  have hVo : IsOpen {z : ℂ | |z.im| < δ} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  exact ((h.contDiffOn_product.contDiffAt (x := ((ξ i x, x.2), u, v))
    (((hVo.prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨⟨h.abs_im_lt i hx, trivial⟩, trivial⟩)).comp (ξ i x)
    (f := fun z : ℂ => ((z, x.2), u, v)) (by fun_prop)).differentiableAt (by simp)

/-- The products of two families of vectors have bounds. -/
theorem bounds_product (h : IsThinGuide w δ σ ν μ E ξ b e) {u v : ι → ℝ × ℝ → ℂ}
    (hu : HasUniformDerivBounds ⊤ u thinLayer) (hv : HasUniformDerivBounds ⊤ v thinLayer) :
    HasUniformDerivBounds ⊤
      (fun i x => (conj (u i x) * quarterTurn (ν (ξ i x, x.2)) (v i x)).im) thinLayer :=
  h.bounds_comp (hu.prodMk hv isOpen_thinLayer.uniqueDiffOn) h.contDiffOn_product

/-- The changes of these products with the point of the curve have bounds. -/
theorem bounds_fderiv_product (h : IsThinGuide w δ σ ν μ E ξ b e) {u v : ι → ℝ × ℝ → ℂ}
    (hu : HasUniformDerivBounds ⊤ u thinLayer) (hv : HasUniformDerivBounds ⊤ v thinLayer) (a : ℂ) :
    HasUniformDerivBounds ⊤ (fun i x => fderiv ℝ (fun z =>
      (conj (u i x) * quarterTurn (ν (z, x.2)) (v i x)).im) (ξ i x) a) thinLayer := by
  refine h.bounds_comp (hu.prodMk hv isOpen_thinLayer.uniqueDiffOn)
    (φ := fun q : (ℂ × ℝ) × ℂ × ℂ => fderiv ℝ (fun z =>
      (conj q.2.1 * quarterTurn (ν (z, q.1.2)) q.2.2).im) q.1.1 a) fun q hq => ?_
  have hVo : IsOpen (({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (ℂ × ℂ))) :=
    ((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ).prod
      isOpen_univ
  have h1 : ContDiffAt ℝ ∞ (fun p : ((ℂ × ℝ) × ℂ × ℂ) × ℂ =>
      (conj p.1.2.1 * quarterTurn (ν (p.2, p.1.1.2)) p.1.2.2).im) (q, q.1.1) :=
    (h.contDiffOn_product.contDiffAt (hVo.mem_nhds hq)).comp (q, q.1.1)
      (f := fun p : ((ℂ × ℝ) × ℂ × ℂ) × ℂ => ((p.2, p.1.1.2), p.1.2)) (by fun_prop)
  exact ((ContDiffAt.fderiv h1 contDiffAt_fst.fst le_rfl).clm_apply
    contDiffAt_const).contDiffWithinAt

/-- If the layers are thin, the surface of the curve is transverse to the pages. -/
theorem exists_half_le (h : IsThinGuide w δ σ ν μ E ξ b e) :
    ∃ ε > 0, ∀ i, μ i < ε → ∀ x ∈ thinLayer,
      1 / 2 ≤ 1 - σ * (conj (fderiv ℝ (ξ i) x (1, 0)) * b i x).im := by
  obtain ⟨K, hK, hK1⟩ := (h.bounds_curve.fderiv_apply isOpen_thinLayer (1, 0)).exists_norm_le
  obtain ⟨K', hK', hK1'⟩ := h.bounds_error.exists_norm_le
  refine ⟨1 / (2 * (|σ| * (K * K') + 1)), by positivity, fun i hi x hx => ?_⟩
  set a := fderiv ℝ (ξ i) x (1, 0)
  set N := ν (ξ i x, x.2)
  have hN : 0 < N.im := h.im_pos _ _ (h.abs_im_lt i hx)
  have h1 : b i x = μ i * e i x - σ * quarterTurn N a := by rw [← h.equation i x hx]; ring
  have h2 : 0 ≤ turnSq N (a, 0) := by rw [turnSq_eq hN.ne']; positivity
  have h3 : 1 - σ * (conj a * b i x).im =
      1 + σ ^ 2 * turnSq N (a, 0) - μ i * (σ * (conj a * e i x).im) := by
    rw [h1, turnSq]
    simp only [mul_im, sub_im, sub_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have h4 : |σ * (conj a * e i x).im| ≤ |σ| * (K * K') := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans ?_) (abs_nonneg _)
    rw [norm_mul, norm_conj]
    exact mul_le_mul (hK1 i x hx) (hK1' i x hx) (norm_nonneg _) hK
  have h5 : μ i * (|σ| * (K * K') + 1) ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hi
    linarith
  have h6 := (h.mem_Ioo i).1
  have h7 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4) h6.le
  have h8 : 0 ≤ σ ^ 2 * turnSq N (a, 0) := by positivity
  rw [h3]
  linarith

/-- **The vectors** that make the surfaces holomorphic. They have the bounds of the error. -/
theorem exists_vector_eq (h : IsThinGuide w δ σ ν μ E ξ b e)
    (hn : ∀ i, ∀ x ∈ thinLayer, 1 / 2 ≤ 1 - σ * (conj (fderiv ℝ (ξ i) x (1, 0)) * b i x).im) :
    ∃ (v : ι → ℝ × ℝ → ℂ) (p : ι → ℝ × ℝ → ℝ),
      (∀ W, HasThinBounds W e → HasThinBounds W v ∧ HasThinBounds W p) ∧ ∀ i, ∀ x ∈ thinLayer,
        (E i).vector (x.1, μ i * x.2) = (μ i * v i x, 1 - μ i ^ 2 * p i x) ∧
          0 < 1 - μ i ^ 2 * p i x := by
  have ho : UniqueDiffOn ℝ thinLayer := isOpen_thinLayer.uniqueDiffOn
  have hre : ContDiff ℝ ∞ re := reCLM.contDiff
  have him : ContDiff ℝ ∞ im := imCLM.contDiff
  have hconj : ContDiff ℝ ∞ (starRingEnd ℂ) := conjCLE.contDiff
  let n (i : ι) (x : ℝ × ℝ) : ℝ := 1 - σ * (conj (fderiv ℝ (ξ i) x (1, 0)) * b i x).im
  have hn1 : HasUniformDerivBounds ⊤ n thinLayer :=
    ((h.bounds_curve.fderiv_apply isOpen_thinLayer (1, 0)).prodMk h.bounds_speed ho).comp_contDiff
      ho (φ := fun p : ℂ × ℂ => 1 - σ * (conj p.1 * p.2).im) (by fun_prop)
  let q (i : ι) (x : ℝ × ℝ) : ℝ := (conj (e i x) * quarterTurn (ν (ξ i x, x.2)) (e i x)).im
  have hq (i : ι) (x : ℝ × ℝ) : q i x = turnSq (ν (ξ i x, x.2)) (e i x, 0) := by
    rw [turnSq, zero_pow two_ne_zero, add_zero]
  have hN (i : ι) (x : ℝ × ℝ) (hx : x ∈ thinLayer) : 0 < (ν (ξ i x, x.2)).im :=
    h.im_pos _ _ (h.abs_im_lt i hx)
  let L (i : ι) (x : ℝ × ℝ) : ℝ := √(μ i ^ 2 * q i x + n i x ^ 2)
  have hL (i : ι) (x : ℝ × ℝ) (hx : x ∈ thinLayer) : 1 / 4 ≤ μ i ^ 2 * q i x + n i x ^ 2 := by
    have h1 : 0 ≤ μ i ^ 2 * q i x := mul_nonneg (by positivity) (by
      have h1 := hN i x hx
      rw [hq i x, turnSq_eq h1.ne']
      positivity)
    have h2 : 1 / 2 ≤ n i x := hn i x hx
    nlinarith
  refine ⟨fun i x => (L i x)⁻¹ • e i x, fun i x => q i x / (L i x * (L i x + n i x)),
    fun W hW => ?_, fun i x hx => ?_⟩
  · have hVo : IsOpen {p : ℝ × ℝ × ℝ × ℂ × ℝ | 0 < p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2 ∧
        0 < p.2.2.1} := by
      rw [ofPred_and]
      refine IsOpen.inter (isOpen_lt continuous_const ?_) (isOpen_lt continuous_const ?_) <;>
        fun_prop
    have hCc : IsClosed {p : ℝ × ℝ × ℝ × ℂ × ℝ | 1 / 4 ≤ p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2 ∧
        1 / 2 ≤ p.2.2.1} := by
      rw [ofPred_and]
      refine IsClosed.inter (isClosed_le continuous_const ?_) (isClosed_le continuous_const ?_) <;>
        fun_prop
    have h1 := ((h.bounds_size thinLayer).prodMk ((h.bounds_product h.bounds_error
      h.bounds_error).prodMk (hn1.prodMk (hW.prodMk (h.bounds_product h.bounds_error hW) ho) ho)
        ho) ho).comp_contDiffOn ho (φ := fun p : ℝ × ℝ × ℝ × ℂ × ℝ =>
      ((√(p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2))⁻¹ • p.2.2.2.1, p.2.2.2.2 /
        (√(p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2) * (√(p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2) + p.2.2.1))))
      hVo (fun p hp => ?_) hCc (fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      fun i x hx => ⟨hL i x hx, hn i x hx⟩
    · refine ⟨(h1.clm_comp (ContinuousLinearMap.fst ℝ ℂ ℝ) ho).congr fun i x _ => ?_,
        (h1.clm_comp (ContinuousLinearMap.snd ℝ ℂ ℝ) ho).congr fun i x _ => ?_⟩
      · exact smul_comm _ _ _
      · change W x.1 * (q i x / (L i x * (L i x + n i x))) =
          (conj (e i x) * quarterTurn (ν (ξ i x, x.2)) (W x.1 • e i x)).im /
            (L i x * (L i x + n i x))
        rw [real_smul, quarterTurn_ofReal_mul, mul_left_comm, im_ofReal_mul, mul_div_assoc]
    · have h1 : p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2 ≠ 0 := hp.1.ne'
      have h2 : √(p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
      have h3 : √(p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2) *
          (√(p.1 ^ 2 * p.2.1 + p.2.2.1 ^ 2) + p.2.2.1) ≠ 0 := by
        have := Real.sqrt_pos.2 hp.1
        have := hp.2
        positivity
      refine ContDiffAt.contDiffWithinAt ?_
      fun_prop (disch := assumption)
  · have h1 : 0 < L i x := Real.sqrt_pos.2 (by linarith [hL i x hx])
    have h2 : 0 < n i x := by linarith [hn i x hx]
    have h3 : L i x ^ 2 = μ i ^ 2 * q i x + n i x ^ 2 := Real.sq_sqrt (by linarith [hL i x hx])
    have h4 : 1 - μ i ^ 2 * (q i x / (L i x * (L i x + n i x))) = n i x / L i x := by
      rw [eq_div_iff h1.ne', sub_mul, one_mul, mul_assoc, div_mul_eq_mul_div, mul_comm (L i x),
        mul_div_mul_right _ _ h1.ne', ← mul_div_assoc, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
        eq_div_iff (by positivity)]
      linear_combination h3
    have h5 : turnSq (ν (ξ i x, x.2)) (μ i * e i x, n i x) = μ i ^ 2 * q i x + n i x ^ 2 := by
      simp only [hq, turnSq_eq (hN i x hx).ne', mul_re, mul_im, ofReal_re, ofReal_im]
      ring
    rw [h4]
    refine ⟨?_, by positivity⟩
    simp only [Guide.vector, h.curve_eq i x hx, h.turn_eq i _ _ (h.abs_im_lt i hx) hx.2,
      (h.fderiv_curve i hx).1, (h.fderiv_curve i hx).2, h.sign_eq, h.equation i x hx]
    rw [show 1 - σ * (conj (fderiv ℝ (ξ i) x (1, 0)) * b i x).im = n i x from rfl, h5]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, real_smul, L]
      ring
    · simp only [Prod.smul_snd, smul_eq_mul, L]
      ring

section

variable {v : ι → ℝ × ℝ → ℂ} {p : ι → ℝ × ℝ → ℝ}

theorem change_eq (h : IsThinGuide w δ σ ν μ E ξ b e) (hp : HasUniformDerivBounds ⊤ p thinLayer)
    {i : ι} (hvp : ∀ x ∈ thinLayer,
      (E i).vector (x.1, μ i * x.2) = (μ i * v i x, 1 - μ i ^ 2 * p i x)) {x : ℝ × ℝ}
    (hx : x ∈ thinLayer) :
    (E i).change (x.1, μ i * x.2) = -μ i * fderiv ℝ (p i) x (0, 1) := by
  have hμ := (h.mem_Ioo i).1.ne'
  have h1 := (fderiv_eq_of_stretch (F := fun y => ((E i).vector y).2) hμ
    (fun y hy => congrArg Prod.snd (hvp y hy)) hx).2
  have h2 : HasFDerivAt (p i) (fderiv ℝ (p i) x) x :=
    (((hp.1 i).contDiffAt (isOpen_thinLayer.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  rw [((h2.const_mul (μ i ^ 2)).const_sub 1).fderiv] at h1
  simp only [smul_eq_mul, neg_apply, smul_apply] at h1
  refine mul_left_cancel₀ hμ (h1.trans ?_)
  ring

theorem slope_eq (h : IsThinGuide w δ σ ν μ E ξ b e) {i : ι} {x : ℝ × ℝ} (hx : x ∈ thinLayer)
    (hvp : (E i).vector (x.1, μ i * x.2) = (μ i * v i x, 1 - μ i ^ 2 * p i x)) (a : ℂ) :
    (E i).slope (x.1, μ i * x.2) a = μ i ^ 2 * (fderiv ℝ (fun z =>
      (conj (v i x) * quarterTurn (ν (z, x.2)) (v i x)).im) (ξ i x) a / 2) := by
  have hVo : IsOpen {z : ℂ | |z.im| < δ} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have h3 := ((h.differentiableAt_product i hx (v i x) (v i x)).hasFDerivAt.const_mul
    (μ i ^ 2)).add_const ((1 - μ i ^ 2 * p i x) ^ 2)
  have h4 := h3.congr_of_eventuallyEq (f₁ := fun z => turnSq ((E i).turn (z, μ i * x.2))
    ((E i).vector (x.1, μ i * x.2))) (Filter.eventually_of_mem (hVo.mem_nhds (h.abs_im_lt i hx))
      fun z hz => by
        simp only [h.turn_eq i z x.2 hz hx.2, hvp, turnSq, quarterTurn_ofReal_mul, map_mul,
          conj_ofReal, mul_assoc, mul_left_comm _ (μ i : ℂ), im_ofReal_mul]
        ring)
  rw [Guide.slope, h.curve_eq i x hx, h4.fderiv]
  simp
  ring

theorem pairing_eq (h : IsThinGuide w δ σ ν μ E ξ b e) {i : ι} {x : ℝ × ℝ} (hx : x ∈ thinLayer)
    (hvp : (E i).vector (x.1, μ i * x.2) = (μ i * v i x, 1 - μ i ^ 2 * p i x)) (a : ℂ × ℝ) :
    (E i).pairing (x.1, μ i * x.2) a =
      μ i * (conj (v i x) * quarterTurn (ν (ξ i x, x.2)) a.1).im + (1 - μ i ^ 2 * p i x) * a.2 := by
  rw [Guide.pairing, h.curve_eq i x hx, h.turn_eq i _ _ (h.abs_im_lt i hx) hx.2,
    fderiv_turnSq (h.im_pos _ _ (h.abs_im_lt i hx)).ne', hvp]
  simp only [map_mul, conj_ofReal, mul_assoc, im_ofReal_mul]

/-- The number by which the tilt is divided. -/
theorem exists_pairing_eq (h : IsThinGuide w δ σ ν μ E ξ b e)
    (hv : HasUniformDerivBounds ⊤ v thinLayer) (hp : HasUniformDerivBounds ⊤ p thinLayer)
    (hvp : ∀ i, ∀ x ∈ thinLayer,
      (E i).vector (x.1, μ i * x.2) = (μ i * v i x, 1 - μ i ^ 2 * p i x)) :
    ∃ c : ι → ℝ × ℝ → ℝ, HasUniformDerivBounds ⊤ c thinLayer ∧ ∀ i, ∀ x ∈ thinLayer,
      (E i).pairing (x.1, μ i * x.2) ((b i x).im * I, 1) = 1 + μ i * c i x := by
  have ho : UniqueDiffOn ℝ thinLayer := isOpen_thinLayer.uniqueDiffOn
  have him : ContDiff ℝ ∞ im := imCLM.contDiff
  have ht := (h.bounds_size thinLayer).prodMk
    (h.bounds_speed.prodMk ((h.bounds_product (v := fun _ _ => I) hv
      (.of_const fun _ => le_rfl)).prodMk hp ho) ho) ho
  refine ⟨_, ht.comp_contDiff ho (φ := fun q : ℝ × ℂ × ℝ × ℝ =>
    q.2.1.im * q.2.2.1 - q.1 * q.2.2.2) (by fun_prop), fun i x hx => ?_⟩
  rw [h.pairing_eq hx (hvp i x hx), quarterTurn_ofReal_mul, mul_left_comm, im_ofReal_mul, mul_one]
  ring

/-- **The tilt** of the guides. -/
theorem exists_tilt_eq (h : IsThinGuide w δ σ ν μ E ξ b e)
    (hv : HasUniformDerivBounds ⊤ v thinLayer) (hp : HasUniformDerivBounds ⊤ p thinLayer)
    (hvp : ∀ i, ∀ x ∈ thinLayer,
      (E i).vector (x.1, μ i * x.2) = (μ i * v i x, 1 - μ i ^ 2 * p i x))
    (hc : ∀ i, ∀ x ∈ thinLayer, 1 / 2 ≤ (E i).pairing (x.1, μ i * x.2) ((b i x).im * I, 1)) :
    ∃ T : ι → ℝ × ℝ → ℂ,
      (∀ W, HasThinBounds W v → HasThinBounds W p → HasThinBounds W T) ∧
      ∀ i, ∀ x ∈ thinLayer, (E i).tilt (x.1, μ i * x.2) = μ i ^ 2 * T i x := by
  have ho : UniqueDiffOn ℝ thinLayer := isOpen_thinLayer.uniqueDiffOn
  have hre : ContDiff ℝ ∞ re := reCLM.contDiff
  have him : ContDiff ℝ ∞ im := imCLM.contDiff
  have hμ := h.bounds_size thinLayer
  let s (a : ℂ) (i : ι) (x : ℝ × ℝ) : ℝ := fderiv ℝ (fun z =>
    (conj (v i x) * quarterTurn (ν (z, x.2)) (v i x)).im) (ξ i x) a / 2
  have hs (a : ℂ) (W : ℝ → ℝ) (hW : HasThinBounds W v) : HasThinBounds W (s a) := by
    refine ((h.bounds_fderiv_product hv hW a).comp_contDiff ho (φ := fun t : ℝ => t / 2)
      (by fun_prop)).congr fun i x hx => ?_
    simp only [real_smul, quarterTurn_ofReal_mul, mul_left_comm _ (W x.1 : ℂ), im_ofReal_mul, s]
    rw [fderiv_const_mul (h.differentiableAt_product i hx (v i x) (v i x))]
    simp [mul_div_assoc]
  obtain ⟨c, hc1, hc2⟩ := h.exists_pairing_eq hv hp hvp
  have hinv : HasUniformDerivBounds ⊤ (fun i x => (1 + μ i * c i x)⁻¹) thinLayer := by
    refine ((hμ.prodMk hc1 ho).comp_contDiff ho (φ := fun q : ℝ × ℝ => 1 + q.1 * q.2)
      (by fun_prop)).comp_contDiffOn ho (φ := fun t : ℝ => t⁻¹) isOpen_Ioi
      (fun t ht => ContDiffAt.contDiffWithinAt ?_) (isClosed_Ici (a := 1 / 2))
      (Ici_subset_Ioi.2 one_half_pos) fun i x hx => (hc i x hx).trans_eq (hc2 i x hx)
    have : t ≠ 0 := ne_of_gt ht
    fun_prop (disch := assumption)
  let φ (q : ℝ × ℂ × (ℝ × ℝ) × ℝ × ℝ × ℝ) : ℂ := (-q.2.2.2.1 * q.2.2.1.1) • (1 : ℂ) +
    ((q.2.2.1.2 * (-q.2.2.2.2.2 - q.1 * (-q.2.2.2.1 * q.2.2.1.1) * q.2.1.re) - q.2.2.2.2.1) *
      q.2.2.1.1) • I
  refine ⟨fun i x => φ (μ i, b i x, ((1 + μ i * c i x)⁻¹,
    (conj (v i x) * quarterTurn (ν (ξ i x, x.2)) I).im), s 1 i x, s I i x, fderiv ℝ (p i) x (0, 1)),
    fun W hWv hWp => ?_, fun i x hx => ?_⟩
  · refine ((hμ.prodMk (h.bounds_speed.prodMk ((hinv.prodMk (h.bounds_product (v := fun _ _ => I) hv
      (.of_const fun _ => le_rfl)) ho).prodMk ((hs 1 W hWv).prodMk ((hs I W hWv).prodMk
        (hWp.fderiv_snd hp) ho) ho) ho) ho) ho).comp_contDiff ho (φ := φ) (by fun_prop)).congr
          fun i x _ => ?_
    simp only [φ, smul_eq_mul, smul_add, smul_smul]
    ring_nf
  · have h1 : (E i).slope (x.1, μ i * x.2) 1 = μ i ^ 2 * s 1 i x := h.slope_eq hx (hvp i x hx) 1
    have h2 : (E i).slope (x.1, μ i * x.2) I = μ i ^ 2 * s I i x := h.slope_eq hx (hvp i x hx) I
    simp only [Guide.tilt, (h.fderiv_curve i hx).2, hc2 i x hx, h1, h2,
      h.pairing_eq hx (hvp i x hx) (I, 0), h.change_eq hp (hvp i) hx, φ, ← ofReal_pow]
    apply Complex.ext
    · simp only [re_ofReal_mul, add_re, smul_re, one_re, I_re, smul_eq_mul]
      ring
    · simp only [im_ofReal_mul, add_im, smul_im, one_im, I_im, smul_eq_mul]
      ring

/-- Sine and cosine have bounded derivatives. -/
private theorem bounds_sin_cos {ι : Type*} :
    HasUniformDerivBounds ⊤ (fun (_ : ι) (x : ℝ) => (Real.sin x, Real.cos x)) univ := by
  refine HasUniformDerivBounds.prodMk ⟨fun _ => Real.contDiff_sin.contDiffOn, fun k _ => ⟨1, ?_⟩⟩
    ⟨fun _ => Real.contDiff_cos.contDiffOn, fun k _ => ⟨1, ?_⟩⟩ uniqueDiffOn_univ
  · intro _ x _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact Real.abs_iteratedDeriv_sin_le_one k x
  · intro _ x _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact Real.abs_iteratedDeriv_cos_le_one k x

/-- The one-forms, if the vectors and the tilts are known. -/
private theorem exists_form_eq_of_tilt (h : IsThinGuide w δ σ ν μ E ξ b e)
    (hp : HasUniformDerivBounds ⊤ p thinLayer) (hvp : ∀ i, ∀ x ∈ thinLayer,
      (E i).vector (x.1, μ i * x.2) = (μ i * v i x, 1 - μ i ^ 2 * p i x))
    {T : ι → ℝ × ℝ → ℂ}
    (hT : ∀ i, ∀ x ∈ thinLayer, (E i).tilt (x.1, μ i * x.2) = μ i ^ 2 * T i x) (r : ℝ) :
    ∃ A : ι → ℝ × ℂ × ℝ → ℝ × ℝ, (∀ W, HasThinBounds W v → HasThinBounds W p → HasThinBounds W T →
        HasUniformDerivBounds ⊤ (fun i x => W x.1 • A i x) (thinStrip r)) ∧
      ∀ i, ∀ x ∈ thinStrip r,
        (E i).form (x.1, x.2.1, μ i * x.2.2) = (μ i ^ 2 * (A i x).1, μ i * (A i x).2) := by
  have ho : UniqueDiffOn ℝ thinLayer := isOpen_thinLayer.uniqueDiffOn
  have ho' : UniqueDiffOn ℝ (thinStrip r) := (isOpen_thinStrip r).uniqueDiffOn
  have hre : ContDiff ℝ ∞ re := reCLM.contDiff
  have him : ContDiff ℝ ∞ im := imCLM.contDiff
  let π₀ : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)))
  have hpull {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : ι → ℝ × ℝ → Y}
      (hg : HasUniformDerivBounds ⊤ g thinLayer) :
      HasUniformDerivBounds ⊤ (fun i x => g i (x.1, x.2.2)) (thinStrip r) :=
    (hg.comp_affine ho ho' (fun _ => π₀) (fun _ => 0) (fun _ => le_rfl)
      fun _ x hx => by simpa [π₀] using ⟨trivial, hx.2.2⟩).congr fun _ _ _ => by simp [π₀]
  have hy : HasUniformDerivBounds ⊤ (fun (_ : ι) x => x.2.1.im) (thinStrip r) :=
    (bounds_thinStrip r).clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) ho'
  have hsc : HasUniformDerivBounds ⊤ (fun (_ : ι) (x : ℝ × ℂ × ℝ) =>
      (Real.sin (2 * π * x.2.1.re / w), Real.cos (2 * π * x.2.1.re / w))) (thinStrip r) :=
    (bounds_sin_cos.comp_affine uniqueDiffOn_univ ho'
      (fun _ => (2 * π / w) • reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)))) (fun _ => 0) (fun _ => le_rfl)
      fun _ _ _ => trivial).congr fun _ x _ => by simp [div_mul_eq_mul_div]
  let G (q : (ℝ × ℝ × ℝ) × ℂ × ℂ × ℂ × ℝ × ℝ) : ℝ := w / (2 * π) *
    (q.1.2.1 * Real.cos (2 * π * q.2.1.re / w) - q.1.2.2 * Real.sin (2 * π * q.2.1.re / w))
  let φ (q : (ℝ × ℝ × ℝ) × ℂ × ℂ × ℂ × ℝ × ℝ) : ℝ × ℝ :=
    (q.2.2.2.2.1 * q.1.1 - q.2.2.2.1.re * G q * (q.1.1 - q.2.1.im) -
      q.2.2.2.1.im * (q.1.1 - q.2.1.im) ^ 2 / 2,
      q.2.2.1.re * q.1.1 - (q.2.2.1.im - q.2.2.2.2.2 * q.2.1.im) * G q)
  have hφ : ContDiff ℝ ∞ φ := by
    simp only [φ, G, div_eq_mul_inv]
    fun_prop
  refine ⟨fun i x => φ ((x.2.1.im, Real.sin (2 * π * x.2.1.re / w),
    Real.cos (2 * π * x.2.1.re / w)), ξ i (x.1, x.2.2), v i (x.1, x.2.2), T i (x.1, x.2.2),
      p i (x.1, x.2.2), fderiv ℝ (p i) (x.1, x.2.2) (0, 1)), fun W hWv hWp hWT => ?_,
        fun i x hx => ?_⟩
  · refine (((hy.prodMk hsc ho').prodMk ((hpull h.bounds_curve).prodMk ((hpull hWv).prodMk
      ((hpull hWT).prodMk ((hpull hWp).prodMk (hpull (hWp.fderiv_snd hp)) ho') ho') ho') ho')
        ho').comp_contDiff ho' hφ).congr fun i x _ => ?_
    simp only [φ, G, Prod.smul_mk, smul_re, smul_im, smul_eq_mul]
    exact Prod.ext (by ring) (by ring)
  have hx' : (x.1, x.2.2) ∈ thinLayer := ⟨trivial, hx.2.2⟩
  have h1 : (E i).wave (x.1, x.2.1, μ i * x.2.2) = w / (2 * π) *
      (Real.sin (2 * π * x.2.1.re / w) * Real.cos (2 * π * (ξ i (x.1, x.2.2)).re / w) -
        Real.cos (2 * π * x.2.1.re / w) * Real.sin (2 * π * (ξ i (x.1, x.2.2)).re / w)) := by
    rw [Guide.wave, h.curve_eq i _ hx', h.period_eq, ← Real.sin_sub, sub_re]
    congr 2
    ring
  have h2 := hvp i _ hx'
  have h3 := hT i _ hx'
  have h4 := h.change_eq hp (hvp i) hx'
  have h5 := h.curve_eq i _ hx'
  simp only [Guide.form, h1, h2, h3, h4, h5, ← ofReal_pow, re_ofReal_mul, im_ofReal_mul, sub_im, φ,
    G]
  exact Prod.ext (by ring) (by ring)

/-- **The one-forms of guides in thin layers.** They are as small as the error. -/
theorem exists_form_eq (h : IsThinGuide w δ σ ν μ E ξ b e) (r : ℝ) :
    ∃ ε > 0, ∃ A : {i // μ i < ε} → ℝ × ℂ × ℝ → ℝ × ℝ, (∀ W, HasThinBounds W e →
        HasUniformDerivBounds ⊤ (fun i x => W x.1 • A i x) (thinStrip r)) ∧
      (∀ i : {i // μ i < ε}, ∀ x ∈ thinStrip r,
        (E i).form (x.1, x.2.1, μ i * x.2.2) = (μ i ^ 2 * (A i x).1, μ i * (A i x).2)) ∧
      ∀ i, μ i < ε → ∀ x ∈ thinLayer, 0 < ((E i).vector (x.1, μ i * x.2)).2 ∧
        (E i).pairing (x.1, μ i * x.2)
          ((fderiv ℝ (E i).curve (x.1, μ i * x.2) (0, 1)).im * I, 1) ≠ 0 := by
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_half_le
  have h' := h.comp_index (Subtype.val : {i // μ i < ε₁} → ι)
  obtain ⟨v, p, hWvp, hvp⟩ := h'.exists_vector_eq fun i => h1 i i.2
  obtain ⟨hv, hp⟩ := hWvp (fun _ => 1) (hasThinBounds_one.2 h'.bounds_error)
  rw [hasThinBounds_one] at hv hp
  obtain ⟨c, hc, hc1⟩ := h'.exists_pairing_eq hv hp fun i x hx => (hvp i x hx).1
  obtain ⟨K, hK, hK1⟩ := hc.exists_norm_le
  have h2 (i : {i // μ i < ε₁}) (hi : μ i < 1 / (2 * (K + 1))) (x : ℝ × ℝ) (hx : x ∈ thinLayer) :
      1 / 2 ≤ (E i).pairing (x.1, μ i * x.2) ((b i x).im * I, 1) := by
    rw [hc1 i x hx]
    have h3 := (abs_le.1 (hK1 i x hx)).1
    have h4 := (h.mem_Ioo i).1
    rw [lt_div_iff₀ (by positivity)] at hi
    nlinarith
  let j (i : {i // μ i < min ε₁ (1 / (2 * (K + 1)))}) : {i // μ i < ε₁} :=
    ⟨i, i.2.trans_le (min_le_left _ _)⟩
  obtain ⟨T, hWT, hT⟩ := (h'.comp_index j).exists_tilt_eq (hv.comp_index j) (hp.comp_index j)
    (fun i x hx => (hvp (j i) x hx).1) fun i => h2 (j i) (i.2.trans_le (min_le_right _ _))
  obtain ⟨A, hA, hA1⟩ := (h'.comp_index j).exists_form_eq_of_tilt (hp.comp_index j)
    (fun i x hx => (hvp (j i) x hx).1) hT r
  refine ⟨_, lt_min hε₁ (by positivity), A, fun W hW => ?_, hA1, fun i hi x hx => ?_⟩
  · obtain ⟨h3, h4⟩ := hWvp W (hW.comp_index Subtype.val)
    exact hA W (h3.comp_index j) (h4.comp_index j) (hWT W (h3.comp_index j) (h4.comp_index j))
  obtain ⟨h3, h4⟩ := hvp (j ⟨i, hi⟩) x hx
  have h5 := h2 (j ⟨i, hi⟩) (hi.trans_le (min_le_right _ _)) x hx
  refine ⟨?_, ?_⟩
  · rw [show (E i).vector (x.1, μ i * x.2) = _ from h3]
    exact h4
  · rw [(h.fderiv_curve i hx).2]
    exact (one_half_pos.trans_le h5).ne'

end

end IsThinGuide

/-- **The fields of small one-forms in thin layers** are near the lines. -/
theorem exists_norm_curlField_le {ι : Type*} {μ : ι → ℝ} {φ A : ι → ℝ × ℂ × ℝ → ℝ × ℝ} {r : ℝ}
    (hμ : ∀ i, μ i ∈ Ioo 0 1) (hA : HasUniformDerivBounds ⊤ A (thinStrip r))
    (hφ : ∀ i, ∀ x ∈ thinStrip r,
      φ i (x.1, x.2.1, μ i * x.2.2) = (μ i ^ 2 * (A i x).1, μ i * (A i x).2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ x ∈ thinStrip r, let y := (x.1, x.2.1, μ i * x.2.2)
      ContDiffAt ℝ ∞ (φ i) y ∧ ‖curlField (φ i) y - (0, 1)‖ ≤ K * μ i ∧
        ∀ (t : ℝ) (u : ℂ × ℝ), ‖fderiv ℝ (curlField (φ i)) y (t, u)‖ ≤ K * (|t| + ‖u‖) := by
  have ho := isOpen_thinStrip r
  have ho' : UniqueDiffOn ℝ (thinStrip r) := ho.uniqueDiffOn
  let L (i : ι) : (ℝ × ℂ × ℝ) ≃L[ℝ] ℝ × ℂ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (μ i) (hμ i).1.ne')))
  have hL (i : ι) (x : ℝ × ℂ × ℝ) : L i x = (x.1, x.2.1, μ i * x.2.2) := rfl
  let W (i : ι) (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
    (⟨(fderiv ℝ (A i) x (0, I, 0)).2, (fderiv ℝ (A i) x (0, 0, 1)).1 -
      (fderiv ℝ (A i) x (0, 1, 0)).2⟩, -(μ i * (fderiv ℝ (A i) x (0, I, 0)).1))
  have hW : HasUniformDerivBounds ⊤ W (thinStrip r) := by
    have hμ1 : HasUniformDerivBounds ⊤ (fun i _ => μ i) (thinStrip r) :=
      .of_const (C := 1) fun i => by
        rw [Real.norm_of_nonneg (hμ i).1.le]
        exact (hμ i).2.le
    have ht := hμ1.prodMk ((hA.fderiv_apply ho (0, I, 0)).prodMk ((hA.fderiv_apply ho
      (0, 0, 1)).prodMk (hA.fderiv_apply ho (0, 1, 0)) ho') ho') ho'
    refine (ht.comp_contDiff ho' (φ := fun q : ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ =>
        (q.2.1.2 • (1 : ℂ) + (q.2.2.1.1 - q.2.2.2.2) • I, -(q.1 * q.2.1.1))) (by fun_prop)).congr
      fun i x _ => Prod.ext ?_ rfl
    apply Complex.ext <;> simp [W]
  have hφ' (i : ι) (x : ℝ × ℂ × ℝ) (hx : x ∈ thinStrip r) (u : ℝ × ℂ × ℝ) :
      fderiv ℝ (φ i) (L i x) (L i u) =
        (μ i ^ 2 * (fderiv ℝ (A i) x u).1, μ i * (fderiv ℝ (A i) x u).2) := by
    rw [fderiv_of_comp_eq (L i) ho (hφ i) hx]
    have h1 := (((hA.1 i).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    rw [((h1.fst.const_mul (μ i ^ 2)).prodMk (h1.snd.const_mul (μ i))).fderiv]
    rfl
  have hV (i : ι) (x : ℝ × ℂ × ℝ) (hx : x ∈ thinStrip r) :
      curlField (φ i) (L i x) = (0, 1) + μ i • W i x := by
    have h1 := hφ' i x hx (0, I, 0)
    have h2 := hφ' i x hx (0, 1, 0)
    have h3 := hφ' i x hx (0, 0, 1)
    have h4 : L i (0, 0, 1) = μ i • ((0 : ℝ), (0 : ℂ), (1 : ℝ)) := by simp [hL]
    have h5 (z : ℂ) : L i (0, z, 0) = (0, z, 0) := by simp [hL]
    rw [h4, map_smul] at h3
    rw [h5] at h1 h2
    have h6 : (fderiv ℝ (φ i) (L i x) (0, 0, 1)).1 = μ i * (fderiv ℝ (A i) x (0, 0, 1)).1 := by
      refine mul_left_cancel₀ (hμ i).1.ne' ((congrArg Prod.fst h3).trans ?_)
      ring
    simp only [curlField, h1, h2, h6]
    refine Prod.ext ?_ ?_
    · apply Complex.ext
      · simp [W]
      · simp [W, mul_sub]
    · simp only [W, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  obtain ⟨K, hK, hK1⟩ := hW.exists_norm_le
  obtain ⟨K', hK', hK1'⟩ := hW.exists_norm_fderivWithin_le (by simp) ho.uniqueDiffOn
  refine ⟨max K K', hK.trans (le_max_left _ _), fun i x hx => ⟨?_, ?_, fun t u => ?_⟩⟩
  · have h1 : ContDiffAt ℝ ∞ (φ i ∘ L i) x := by
      have h2 := (hA.1 i).contDiffAt (ho.mem_nhds hx)
      exact ((contDiffAt_const.mul h2.fst).prodMk
        (contDiffAt_const.mul h2.snd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (ho.mem_nhds hx) (hφ i))
    rw [← hL, ← (L i).contDiffAt_comp_iff, (L i).symm_apply_apply]
    exact h1
  · rw [← hL, hV i x hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hμ i).1.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hK1 i x hx).trans (le_max_left _ _)) (hμ i).1.le
  · have h1 := fderiv_of_comp_eq (L i) ho (hV i) hx (t, u.1, (μ i)⁻¹ * u.2)
    have h2 : L i (t, u.1, (μ i)⁻¹ * u.2) = (t, u) := by simp [hL, (hμ i).1.ne']
    have h3 := (((hW.1 i).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h3' : HasFDerivAt (fun x => (0, 1) + μ i • W i x) (μ i • fderiv ℝ (W i) x) x :=
      (h3.const_smul (μ i)).const_add (0, 1)
    rw [h2, h3'.fderiv, smul_apply] at h1
    rw [← hL, h1, norm_smul, Real.norm_of_nonneg (hμ i).1.le]
    have h4 := hK1' i x hx
    rw [fderivWithin_of_isOpen ho hx] at h4
    have h5 : μ i * ‖(t, u.1, (μ i)⁻¹ * u.2)‖ ≤ |t| + ‖u‖ := by
      have h6 := (hμ i).1
      have h7 := (hμ i).2.le
      rw [Prod.norm_def, Prod.norm_def, mul_max_of_nonneg _ _ h6.le, mul_max_of_nonneg _ _ h6.le]
      refine max_le ?_ (max_le ?_ ?_)
      · exact (mul_le_of_le_one_left (norm_nonneg t) h7).trans
          (le_add_of_nonneg_right (norm_nonneg u))
      · exact ((mul_le_of_le_one_left (norm_nonneg _) h7).trans (norm_fst_le u)).trans
          (le_add_of_nonneg_left (abs_nonneg t))
      · rw [norm_mul, norm_inv, Real.norm_of_nonneg h6.le, mul_inv_cancel_left₀ h6.ne']
        exact (norm_snd_le u).trans (le_add_of_nonneg_left (abs_nonneg t))
    calc μ i * ‖fderiv ℝ (W i) x (t, u.1, (μ i)⁻¹ * u.2)‖
        ≤ μ i * (K' * ‖(t, u.1, (μ i)⁻¹ * u.2)‖) := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_of_opNorm_le _ h4 _) (hμ i).1.le
      _ = K' * (μ i * ‖(t, u.1, (μ i)⁻¹ * u.2)‖) := by ring
      _ ≤ max K K' * (|t| + ‖u‖) :=
          mul_le_mul (le_max_right _ _) h5 (by have := (hμ i).1; positivity)
            (hK.trans (le_max_left _ _))

end SeibergWitten.HeegaardPlug

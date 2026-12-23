import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.Compactification.OnePoint.Basic

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ConeMetric

section Coercive

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A symmetric smooth family of bilinear forms `G x` on `F` with `c ‖v‖² ≤ G x v v` for some
`c > 0` at each `x` is a smooth Riemannian metric on the vector space `F`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def ofCoercive (G : F → F →L[ℝ] F →L[ℝ] ℝ) (hG : ContDiff ℝ ∞ G)
    (hsymm : ∀ x v w, G x v w = G x w v)
    (hcoer : ∀ x, ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ G x v v) :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x) where
  inner x := G x
  symm x v w := hsymm x v w
  pos x v hv := by
    obtain ⟨c, hc, h⟩ := hcoer x
    have hv' : 0 < ‖(show F from v)‖ := norm_pos_iff.2 hv
    exact lt_of_lt_of_le (by positivity) (h v)
  isVonNBounded x := by
    obtain ⟨c, hc, h⟩ := hcoer x
    change Bornology.IsVonNBounded ℝ {v : F | G x v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ F (1 + c⁻¹)).subset fun v hv => ?_
    change G x v v < 1 at hv
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hle
    rw [not_lt] at hle
    have h1 : 1 ≤ 1 + c⁻¹ := le_add_of_nonneg_right (inv_nonneg.2 hc.le)
    have h2 : (1 + c⁻¹) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
    have h3 : c * (1 + c⁻¹) ^ 2 > 1 := by
      have : c * (1 + c⁻¹) ^ 2 = c + 2 + c⁻¹ := by field_simp; ring
      rw [this]
      have := inv_pos.2 hc
      linarith
    have h4 := h v
    nlinarith
  contMDiff x := by
    refine (contMDiffAt_section x).2 ?_
    refine (hG.contMDiff x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space,
      Trivialization.continuousLinearMapAt_apply]
    rw [Trivialization.linearMapAt_apply, if_pos (by simp [chartAt_self_eq])]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    rfl

/-- A smooth real function times a fixed vector is smooth.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem contDiff_smul_const {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (m : M) : ContDiff ℝ ∞ (fun x => f x • m) :=
  hf.smul contDiff_const

end Coercive

section Conformal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)

/-- The conformal form `f(x) B` at `x`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def conformalForm (f : F → ℝ) (x : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  f x • B

/-- The conformal form evaluates to `f(x) B v w`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem conformalForm_apply (f : F → ℝ) (x v w : F) :
    conformalForm B f x v w = f x * B v w :=
  rfl

/-- For a symmetric `B` with `B v v = ‖v‖²` and a smooth positive `f`, the conformal metric
`f(x) B` on `F`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def conformalMetric (hBs : ∀ v w, B v w = B w v) (hBn : ∀ v, B v v = ‖v‖ ^ 2) (f : F → ℝ)
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x) :=
  ofCoercive (conformalForm B f) (contDiff_smul_const hf B)
    (fun x v w => by rw [conformalForm_apply, conformalForm_apply, hBs])
    (fun x => ⟨f x, hpos x, fun v => by rw [conformalForm_apply, hBn]⟩)

/-- The conformal metric reads `f(x) B v w`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem conformalMetric_inner (hBs : ∀ v w, B v w = B w v) (hBn : ∀ v, B v v = ‖v‖ ^ 2)
    (f : F → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) (x v w : F) :
    (conformalMetric B hBs hBn f hf hpos).inner x v w = f x * B v w :=
  rfl

/-- The product form `dt² + f(y) B` at `(t, y)` on `ℝ × F`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def productForm (f : F → ℝ) (p : ℝ × F) : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ F)
      (ContinuousLinearMap.fst ℝ ℝ F) +
    f p.2 • B.bilinearComp (ContinuousLinearMap.snd ℝ ℝ F) (ContinuousLinearMap.snd ℝ ℝ F)

/-- The product form evaluates to `v.1 w.1 + f(y) B v.2 w.2` at `(t, y)`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem productForm_apply (f : F → ℝ) (p v w : ℝ × F) :
    productForm B f p v w = v.1 * w.1 + f p.2 * B v.2 w.2 :=
  rfl

/-- For a symmetric `B` with `B v v = ‖v‖²` and a smooth positive `f`, the product metric
`dt² + f(y) B` on `ℝ × F`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def productMetric (hBs : ∀ v w, B v w = B w v) (hBn : ∀ v, B v v = ‖v‖ ^ 2) (f : F → ℝ)
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × F) ∞ (ℝ × F)
      (fun p : ℝ × F => TangentSpace 𝓘(ℝ, ℝ × F) p) :=
  ofCoercive (productForm B f)
    (contDiff_const.add (contDiff_smul_const (hf.comp contDiff_snd)
      (B.bilinearComp (ContinuousLinearMap.snd ℝ ℝ F) (ContinuousLinearMap.snd ℝ ℝ F))))
    (fun p v w => by rw [productForm_apply, productForm_apply, hBs, mul_comm v.1])
    (fun p => ⟨min 1 (f p.2), lt_min one_pos (hpos p.2), fun v => by
      rw [productForm_apply, hBn, Prod.norm_def]
      have h1 := min_le_left 1 (f p.2)
      have h2 := min_le_right 1 (f p.2)
      have h0 : 0 ≤ min 1 (f p.2) := (lt_min one_pos (hpos p.2)).le
      have ha : ‖v.1‖ ^ 2 = v.1 * v.1 := by rw [Real.norm_eq_abs, sq_abs, sq]
      rcases le_total ‖v.1‖ ‖v.2‖ with h | h
      · rw [max_eq_right h]
        nlinarith [mul_self_nonneg v.1, sq_nonneg ‖v.2‖]
      · rw [max_eq_left h]
        nlinarith [mul_self_nonneg v.1, sq_nonneg ‖v.2‖]⟩)

/-- The product metric reads `v.1 w.1 + f(y) B v.2 w.2` at `(t, y)`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem productMetric_inner (hBs : ∀ v w, B v w = B w v) (hBn : ∀ v, B v v = ‖v‖ ^ 2)
    (f : F → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) (p v w : ℝ × F) :
    (productMetric B hBs hBn f hf hpos).inner p v w = v.1 * w.1 + f p.2 * B v.2 w.2 :=
  rfl

end Conformal

/-- The Euclidean form `B v w = re v re w + im v im w` on `ℂ` (the real inner product).

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def complexForm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.reCLM Complex.reCLM +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.imCLM Complex.imCLM

/-- The Euclidean form on `ℂ` evaluates to `re v re w + im v im w`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem complexForm_apply (v w : ℂ) : complexForm v w = v.re * w.re + v.im * w.im :=
  rfl

/-- The Euclidean form on `ℂ` is symmetric.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem complexForm_symm (v w : ℂ) : complexForm v w = complexForm w v := by
  rw [complexForm_apply, complexForm_apply, mul_comm v.re, mul_comm v.im]

/-- The Euclidean form on `ℂ` gives the square of the norm.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem complexForm_self (v : ℂ) : complexForm v v = ‖v‖ ^ 2 := by
  rw [complexForm_apply, Complex.sq_norm, Complex.normSq_apply]

/-- The conformal factor `(1 + |z|²)^(-5/4)` on `ℂ`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def coneFactor (z : ℂ) : ℝ := (1 + ‖z‖ ^ 2) ^ (-5 / 4 : ℝ)

/-- The conformal factor is positive.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem coneFactor_pos (z : ℂ) : 0 < coneFactor z :=
  Real.rpow_pos_of_pos (by positivity) _

/-- The conformal factor is smooth.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem contDiff_coneFactor : ContDiff ℝ ∞ coneFactor :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun z => by positivity

/-- The cone metric `(1 + |z|²)^(-5/4) |dz|²` on `ℂ`: smooth and positive on `ℂ`, with a cone point of angle `π/2` at `∞` of `OnePoint ℂ` (not proved here).

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def coneMetric : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun z : ℂ => TangentSpace 𝓘(ℝ, ℂ) z) :=
  conformalMetric complexForm complexForm_symm complexForm_self coneFactor contDiff_coneFactor
    coneFactor_pos

/-- The product metric `dt² + (1 + |z|²)^(-5/4) |dz|²` on `ℝ × ℂ`, the smooth part of
`ℝ × OnePoint ℂ`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
def productConeMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℂ) ∞ (ℝ × ℂ)
      (fun p : ℝ × ℂ => TangentSpace 𝓘(ℝ, ℝ × ℂ) p) :=
  productMetric complexForm complexForm_symm complexForm_self coneFactor contDiff_coneFactor
    coneFactor_pos

/-- Near `∞` the cone factor is asymptotic to `|z|^(-5/2) = (|z|²)^(-5/4)`: the metric is
asymptotic to `|z|^(-2(1 + a)) |dz|²` with `a = 1/4`, a cone of angle `2πa = π/2` at `∞` (the
round metric `4 (1 + |z|²)^(-2) |dz|²`, with `a = 1`, would make `∞` a smooth point).

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem tendsto_coneFactor_mul :
    Filter.Tendsto (fun z : ℂ => coneFactor z * (‖z‖ ^ 2) ^ (5 / 4 : ℝ)) (Filter.cocompact ℂ)
      (nhds 1) := by
  have hx : Filter.Tendsto (fun z : ℂ => ‖z‖ ^ 2) (Filter.cocompact ℂ) Filter.atTop :=
    (Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  have h1 : Filter.Tendsto (fun x : ℝ => (x⁻¹ + 1) ^ (-5 / 4 : ℝ)) Filter.atTop (nhds 1) := by
    have hc : ContinuousAt (fun y : ℝ => (y + 1) ^ (-5 / 4 : ℝ)) 0 :=
      (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by norm_num))
    have := hc.tendsto.comp tendsto_inv_atTop_zero
    simpa [Function.comp_def] using this
  have key : Filter.Tendsto (fun x : ℝ => (1 + x) ^ (-5 / 4 : ℝ) * x ^ (5 / 4 : ℝ))
      Filter.atTop (nhds 1) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hxx : x ^ (5 / 4 : ℝ) = x⁻¹ ^ (-5 / 4 : ℝ) := by
      rw [show (-5 / 4 : ℝ) = -(5 / 4) by norm_num, Real.rpow_neg (inv_nonneg.2 hx.le),
        Real.inv_rpow hx.le, inv_inv]
    rw [hxx, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  exact key.comp hx

/-- The speed of the ray `s ↦ (t, s)` of `ℝ × ℂ` for the product cone metric is
`(1 + s²)^(-5/8)`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem speed_ray (t s : ℝ) :
    √(productConeMetric.inner (t, (s : ℂ)) ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), (1 : ℂ))) =
      (1 + ‖s‖ ^ 2) ^ (-(5 / 4 : ℝ) / 2) := by
  have h : productConeMetric.inner (t, (s : ℂ)) ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), (1 : ℂ)) =
      (1 + ‖s‖ ^ 2) ^ (-5 / 4 : ℝ) := by
    change 0 * 0 + coneFactor (s : ℂ) * complexForm 1 1 = _
    rw [complexForm_self, norm_one, coneFactor, Complex.norm_real]
    ring
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The point `(t, ∞)` is at finite distance: the ray `s ↦ (t, s)` of `ℝ × ℂ`, running off to
`(t, ∞)` in `ℝ × OnePoint ℂ`, has finite length for the product cone metric (its speed is
integrable over `ℝ`).

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem integrable_speed_ray (t : ℝ) :
    MeasureTheory.Integrable fun s : ℝ =>
      √(productConeMetric.inner (t, (s : ℂ)) ((0 : ℝ), (1 : ℂ)) ((0 : ℝ), (1 : ℂ))) := by
  simp only [speed_ray]
  exact integrable_rpow_neg_one_add_norm_sq (by norm_num)

/-- For the flat metric `dt² + |dz|²` on `ℝ × ℂ` the ray `s ↦ (t, s)` has infinite length:
`∞` lies at infinite distance and is no cone point (only this ray is proved here).

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem not_integrable_speed_ray_flat (t : ℝ) :
    ¬ MeasureTheory.Integrable fun s : ℝ =>
      √((productMetric complexForm complexForm_symm complexForm_self (fun _ => (1 : ℝ))
        contDiff_const fun _ => one_pos).inner (t, (s : ℂ)) ((0 : ℝ), (1 : ℂ))
          ((0 : ℝ), (1 : ℂ))) := by
  have h : ∀ s : ℝ, √((productMetric complexForm complexForm_symm complexForm_self
      (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).inner (t, (s : ℂ)) ((0 : ℝ), (1 : ℂ))
        ((0 : ℝ), (1 : ℂ))) = 1 := fun s => by
    change √(0 * 0 + 1 * complexForm 1 1) = 1
    rw [complexForm_self, norm_one]
    norm_num
  simp only [h]
  rw [MeasureTheory.integrable_const_iff]
  rintro (h1 | h1)
  · exact one_ne_zero h1
  · exact absurd (MeasureTheory.measure_lt_top (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      Set.univ) (by simp)

/-- The complement of the smooth part `ℝ × ℂ` in `ℝ × OnePoint ℂ` is `ℝ × {∞}`: non-empty, and
of codimension 2.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem compl_range_toOrbifold :
    (Set.range fun p : ℝ × ℂ => (p.1, (p.2 : OnePoint ℂ)))ᶜ =
      (Set.univ : Set ℝ) ×ˢ {(OnePoint.infty : OnePoint ℂ)} := by
  ext ⟨t, y⟩
  constructor
  · intro h
    refine ⟨Set.mem_univ t, ?_⟩
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd ⟨(t, z), rfl⟩ h
  · rintro ⟨-, hy⟩ ⟨p, hp⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact OnePoint.coe_ne_infty p.2 (congrArg Prod.snd hp)

/-- The shift `(t, y) ↦ (t + c, y)` of `ℝ × ℂ` has derivative `(v₁, v₂) ↦ (v₁, v₂)`.

See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.7, unnumbered (prose).
Catalogue: none; auxiliary to qt-con-cylindrical-end-metric. -/
theorem mfderiv_shift (c : ℝ) (p v : ℝ × ℂ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1 + c, q.2)) p v =
      (v.1, v.2) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s : ℝ => (s + c, (0 : ℂ))) p.1
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (((hasFDerivAt_id p.1).add_const c).prodMk
      (hasFDerivAt_const (0 : ℂ) p.1))
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun y : ℂ => ((0 : ℝ), y)) p.2
      ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const (0 : ℝ) p.2).prodMk (hasFDerivAt_id p.2))
  have h := (h1.comp p (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) p)).add
    (h2.comp p (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) p))
  have h' : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ)
      (fun q : ℝ × ℂ => (q.1 + c, q.2)) p _ :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      show (q.1 + c, q.2) = (q.1 + c, (0 : ℂ)) + ((0 : ℝ), q.2)
      rw [Prod.mk_add_mk, add_zero, zero_add])
  rw [h'.mfderiv]
  change ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) v.1 +
    ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) v.2 = (v.1, v.2)
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply, Prod.mk_add_mk, add_zero, zero_add]

end ConeMetric

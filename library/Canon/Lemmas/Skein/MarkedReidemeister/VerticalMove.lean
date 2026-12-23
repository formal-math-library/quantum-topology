/-
Moving the cores of bands along the fibres of a fibre chart, with the bands following.
-/
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin

/-!
# Vertical moves of bands in a fibre chart

Let `χ` be a fibre chart of a map `p : M → F` and `b : ℝ × ℝ → M` a band whose core
`s ↦ b (s, 0)` has an immersed shadow where it runs in the chart.  The core is moved along the
fibres, the point of parameter `s` by the height `lam * δ s` in the chart, and the band follows:
in the chart the point of parameters `(s, u)` is moved by the height
`lam * θ u * (δ s + u * δ' s * ν s)`, where `θ` is a cut-off which is `1` near `0` and `ν s` is
the slope of the band: the coefficient for which the horizontal part of `∂_u b - ν ∂_s b` is
orthogonal to the horizontal part of the velocity `∂_s b` of the core.  With this correction the
moved band is immersed along its core for every `lam` and every `δ`.

## Main definitions

* `Skein.VerticalMove.bandFrame`, `Skein.VerticalMove.slope`: the differential of a band along its
  core read in a chart, and its slope.
* `Skein.VerticalMove.liftAmount`, `Skein.VerticalMove.liftBand`: the heights by which the points
  of the band are moved, and the moved band.

## Main results

* `Skein.VerticalMove.contMDiff_liftBand`: the moved band is smooth in the time and the
  parameters.
* `Skein.VerticalMove.injective_mfderiv_liftBand`: the moved band is immersed along its core.
* `Skein.VerticalMove.isTwistedBandGerm_liftBand`: the moved bands of a family of germs of
  annuli and Möbius bands are such germs, if no two points of the cores over one point of the
  base are moved to the same height.
* `Skein.VerticalMove.exists_cutoff`: a cut-off `θ` exists.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Skein.VerticalMove

open Fibred Reidemeister

/-! ### Two vectors of `ℝ³` lifted by different heights -/

/-- Let `T` and `n` be linearly independent vectors of `ℝ³`, the shadow of `T` being nonzero, and
let `k` be a vertical vector.  Then `T + c • k` and `n + (c ν) • k` are linearly independent for
every `c`, where `ν` is the coefficient for which the shadow of `n - ν T` is orthogonal to the
shadow of `T`. -/
theorem eq_zero_of_smul_add_smul_eq_zero {T n k : EuclideanSpace ℝ (Fin 3)}
    (hk : shadowL k = 0) (hT : shadowL T ≠ 0)
    (hind : ∀ α β : ℝ, α • T + β • n = 0 → α = 0 ∧ β = 0) (c α β : ℝ)
    (h : α • (T + c • k) + β • (n + (c * (inner ℝ (shadowL n) (shadowL T) /
      inner ℝ (shadowL T) (shadowL T))) • k) = 0) : α = 0 ∧ β = 0 := by
  set N : ℝ := inner ℝ (shadowL n) (shadowL T) with hN
  set D : ℝ := inner ℝ (shadowL T) (shadowL T) with hD
  have hD0 : D ≠ 0 := by
    rw [hD, Ne, inner_self_eq_zero]
    exact hT
  have h1 : α • shadowL T + β • shadowL n = 0 := by
    have := congrArg shadowL h
    simpa [map_add, map_smul, hk] using this
  have h2 : α * D + β * N = 0 := by
    have := congrArg (fun w => inner ℝ w (shadowL T)) h1
    simpa [inner_add_left, inner_smul_left, hN, hD] using this
  have h3 : α + β * (N / D) = 0 := by
    have : (α + β * (N / D)) * D = 0 := by
      field_simp
      linarith
    exact (mul_eq_zero.1 this).resolve_right hD0
  apply hind
  have h4 : α • T + β • n =
      α • (T + c • k) + β • (n + (c * (N / D)) • k) - (c * (α + β * (N / D))) • k := by
    module
  rw [h4, h, h3]
  simp

/-! ### The moved band -/

section Def

variable {M : Type*} {χ : EuclideanSpace ℝ (Fin 3) → M} {b : ℝ × ℝ → M} {θ δ : ℝ → ℝ}

/-- The differential, at the point of parameter `s` of the core, of the band `b` read in the
chart `χ`. -/
def bandFrame (χ : EuclideanSpace ℝ (Fin 3) → M) (b : ℝ × ℝ → M) (s : ℝ) :
    ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun q => fibreInv χ (b q)) (s, 0)

/-- The slope at the parameter `s` of the band `b` read in the chart `χ`: the number `ν` for
which the shadow of `∂_u b - ν ∂_s b` is orthogonal to the shadow of the velocity `∂_s b` of the
core; zero by default if that shadow vanishes. -/
def slope (χ : EuclideanSpace ℝ (Fin 3) → M) (b : ℝ × ℝ → M) (s : ℝ) : ℝ :=
  inner ℝ (shadowL (bandFrame χ b s (0, 1))) (shadowL (bandFrame χ b s (1, 0))) /
    inner ℝ (shadowL (bandFrame χ b s (1, 0))) (shadowL (bandFrame χ b s (1, 0)))

/-- The height by which the point of parameters `q = (s, u)` of the band `b` is moved at the
time `lam`: `lam * θ u * (δ s + u * δ' s * ν s)`, with `ν` the slope of the band. -/
def liftAmount (χ : EuclideanSpace ℝ (Fin 3) → M) (b : ℝ × ℝ → M) (θ δ : ℝ → ℝ) (lam : ℝ)
    (q : ℝ × ℝ) : ℝ :=
  lam * (θ q.2 * (δ q.1 + q.2 * (deriv δ q.1 * slope χ b q.1)))

open Classical in
/-- The band `b` moved along the fibres of the chart `χ`: the point of parameters `q` is moved
by the height `liftAmount χ b θ δ lam q` in the chart; where this height is zero the point is
not moved (so the definition does not refer to the chart there). -/
def liftBand (χ : EuclideanSpace ℝ (Fin 3) → M) (b : ℝ × ℝ → M) (θ δ : ℝ → ℝ) (lam : ℝ)
    (q : ℝ × ℝ) : M :=
  if liftAmount χ b θ δ lam q = 0 then b q
  else χ (fibreInv χ (b q) + heightLift (liftAmount χ b θ δ lam q))

/-- At the time `0` nothing is moved. -/
theorem liftAmount_zero (q : ℝ × ℝ) : liftAmount χ b θ δ 0 q = 0 := by
  simp [liftAmount]

/-- Nothing is moved at the parameters outside the support of `δ`. -/
theorem liftAmount_of_notMem_tsupport {q : ℝ × ℝ} (h : q.1 ∉ tsupport δ) (lam : ℝ) :
    liftAmount χ b θ δ lam q = 0 := by
  have h0 : δ =ᶠ[𝓝 q.1] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 h
  have h1 : δ q.1 = 0 := h0.eq_of_nhds
  have h2 : deriv δ q.1 = 0 := by
    rw [h0.deriv_eq]
    simp
  simp [liftAmount, h1, h2]

/-- Nothing is moved at the parameters outside the support of the cut-off. -/
theorem liftAmount_of_notMem_tsupport_cutoff {q : ℝ × ℝ} (h : q.2 ∉ tsupport θ) (lam : ℝ) :
    liftAmount χ b θ δ lam q = 0 := by
  simp [liftAmount, image_eq_zero_of_notMem_tsupport h]

/-- The core is moved by the height `lam * δ s`. -/
theorem liftAmount_core (hθ : θ 0 = 1) (lam s : ℝ) : liftAmount χ b θ δ lam (s, 0) = lam * δ s := by
  simp [liftAmount, hθ]

/-- Where the height of the move is zero, the moved band is the band. -/
theorem liftBand_of_eq_zero {lam : ℝ} {q : ℝ × ℝ} (h : liftAmount χ b θ δ lam q = 0) :
    liftBand χ b θ δ lam q = b q := by
  simp [liftBand, h]

/-- At the time `0` the band is not moved. -/
theorem liftBand_zero : liftBand χ b θ δ 0 = b := by
  funext q
  exact liftBand_of_eq_zero (liftAmount_zero q)

/-- The core of the moved band, where `δ` vanishes. -/
theorem liftBand_core_of_eq_zero (hθ : θ 0 = 1) {s : ℝ} (hs : δ s = 0) (lam : ℝ) :
    liftBand χ b θ δ lam (s, 0) = b (s, 0) :=
  liftBand_of_eq_zero (by rw [liftAmount_core hθ, hs, mul_zero])

/-! ### Going once around the band -/

/-- The frame of a band which closes up as an annulus has period `2π`. -/
theorem bandFrame_add_two_pi_of_periodic
    (hper : ∀ s u, b (s + 2 * Real.pi, u) = b (s, u)) (s : ℝ) :
    bandFrame χ b (s + 2 * Real.pi) = bandFrame χ b s := by
  have h : (fun q : ℝ × ℝ => fibreInv χ (b (q + ((2 * Real.pi, 0) : ℝ × ℝ)))) =
      fun q => fibreInv χ (b q) := by
    funext q
    rw [show q + ((2 * Real.pi, 0) : ℝ × ℝ) = (q.1 + 2 * Real.pi, q.2) by ext <;> simp, hper]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => fibreInv χ (b q))
    (x := ((s, 0) : ℝ × ℝ)) ((2 * Real.pi, 0) : ℝ × ℝ)
  rw [h] at h2
  rw [bandFrame, bandFrame, h2]
  congr 1
  ext <;> simp

/-- The frame of a band which closes up as a Möbius band: after one turn the direction across
the band is reversed. -/
theorem bandFrame_add_two_pi_of_antiperiodic
    (hanti : ∀ s u, b (s + 2 * Real.pi, u) = b (s, -u)) (s : ℝ) (v : ℝ × ℝ) :
    bandFrame χ b (s + 2 * Real.pi) v = bandFrame χ b s (v.1, -v.2) := by
  set R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ) with hR
  have hRv : ∀ q : ℝ × ℝ, R q = (q.1, -q.2) := fun q => rfl
  have h : (fun q : ℝ × ℝ => fibreInv χ (b (q + ((2 * Real.pi, 0) : ℝ × ℝ)))) =
      (fun q => fibreInv χ (b q)) ∘ R := by
    funext q
    rw [show q + ((2 * Real.pi, 0) : ℝ × ℝ) = (q.1 + 2 * Real.pi, q.2) by ext <;> simp, hanti]
    rfl
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => fibreInv χ (b q))
    (x := ((s, 0) : ℝ × ℝ)) ((2 * Real.pi, 0) : ℝ × ℝ)
  rw [h, R.comp_right_fderiv] at h2
  have h3 : ((s, 0) : ℝ × ℝ) + (2 * Real.pi, 0) = (s + 2 * Real.pi, 0) := by ext <;> simp
  have h4 : R ((s, 0) : ℝ × ℝ) = (s, 0) := by rw [hRv]; simp
  rw [h3, h4] at h2
  rw [bandFrame, bandFrame, ← h2]
  rfl

/-- The slope of a band which closes up as an annulus has period `2π`. -/
theorem slope_add_two_pi_of_periodic (hper : ∀ s u, b (s + 2 * Real.pi, u) = b (s, u))
    (s : ℝ) : slope χ b (s + 2 * Real.pi) = slope χ b s := by
  rw [slope, slope, bandFrame_add_two_pi_of_periodic hper]

/-- The slope of a band which closes up as a Möbius band changes sign after one turn. -/
theorem slope_add_two_pi_of_antiperiodic (hanti : ∀ s u, b (s + 2 * Real.pi, u) = b (s, -u))
    (s : ℝ) : slope χ b (s + 2 * Real.pi) = -slope χ b s := by
  have h1 : bandFrame χ b (s + 2 * Real.pi) (1, 0) = bandFrame χ b s (1, 0) := by
    rw [bandFrame_add_two_pi_of_antiperiodic hanti]
    simp
  have h2 : bandFrame χ b (s + 2 * Real.pi) (0, 1) = -bandFrame χ b s (0, 1) := by
    rw [bandFrame_add_two_pi_of_antiperiodic hanti, ← map_neg]
    simp
  rw [slope, slope, h1, h2, map_neg, inner_neg_left, neg_div]

/-- The derivative of a periodic function is periodic. -/
theorem deriv_add_of_periodic {c : ℝ} (hδ : Function.Periodic δ c) (s : ℝ) :
    deriv δ (s + c) = deriv δ s := by
  have h := deriv_comp_add_const δ c s
  rw [← h]
  congr 1
  funext x
  exact hδ x

/-- The moved annulus closes up as an annulus. -/
theorem liftBand_add_two_pi_of_periodic (hper : ∀ s u, b (s + 2 * Real.pi, u) = b (s, u))
    (hδ : Function.Periodic δ (2 * Real.pi)) (lam s u : ℝ) :
    liftBand χ b θ δ lam (s + 2 * Real.pi, u) = liftBand χ b θ δ lam (s, u) := by
  have h : liftAmount χ b θ δ lam (s + 2 * Real.pi, u) = liftAmount χ b θ δ lam (s, u) := by
    simp only [liftAmount, hδ s, deriv_add_of_periodic hδ, slope_add_two_pi_of_periodic hper]
  simp only [liftBand, h, hper]

/-- The moved Möbius band closes up as a Möbius band, if the cut-off is even. -/
theorem liftBand_add_two_pi_of_antiperiodic
    (hanti : ∀ s u, b (s + 2 * Real.pi, u) = b (s, -u))
    (hδ : Function.Periodic δ (2 * Real.pi)) (hθ : ∀ u, θ (-u) = θ u) (lam s u : ℝ) :
    liftBand χ b θ δ lam (s + 2 * Real.pi, u) = liftBand χ b θ δ lam (s, -u) := by
  have h : liftAmount χ b θ δ lam (s + 2 * Real.pi, u) = liftAmount χ b θ δ lam (s, -u) := by
    simp only [liftAmount, hδ s, deriv_add_of_periodic hδ, slope_add_two_pi_of_antiperiodic hanti,
      hθ]
    ring
  simp only [liftBand, h, hanti]

end Def

/-! ### The frame and the slope of a band in a chart -/

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {b : ℝ × ℝ → M} {θ δ : ℝ → ℝ}

/-- The band read in the chart is smooth at the points which it maps into the chart. -/
theorem contDiffAt_fibreInv_comp (hχ : IsFibreChart o p e χ)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {q : ℝ × ℝ} (hq : b q ∈ range χ) :
    ContDiffAt ℝ ∞ (fun q => fibreInv χ (b q)) q :=
  contMDiffAt_iff_contDiffAt.1 ((hχ.contMDiffAt_fibreInv hq).comp q hb.contMDiffAt)

/-- The frame of a band depends smoothly on the parameter of the core, where the core runs in
the chart. -/
theorem contDiffAt_bandFrame (hχ : IsFibreChart o p e χ) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    {s : ℝ} (hs : b (s, 0) ∈ range χ) : ContDiffAt ℝ ∞ (bandFrame χ b) s := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ fun q => fibreInv χ (b q)) (s, 0) :=
    (contDiffAt_fibreInv_comp hχ hb hs).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ)) s :=
    contDiffAt_id.prodMk contDiffAt_const
  exact h1.comp s h2

/-- The slope of a band depends smoothly on the parameter of the core, where the core runs in
the chart and has an immersed shadow. -/
theorem contDiffAt_slope (hχ : IsFibreChart o p e χ) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    {s : ℝ} (hs : b (s, 0) ∈ range χ) (himm : shadowL (bandFrame χ b s (1, 0)) ≠ 0) :
    ContDiffAt ℝ ∞ (slope χ b) s := by
  have hfr := contDiffAt_bandFrame hχ hb hs
  have h10 : ContDiffAt ℝ ∞ (fun t => shadowL (bandFrame χ b t (1, 0))) s :=
    shadowL.contDiff.contDiffAt.comp s (hfr.clm_apply contDiffAt_const)
  have h01 : ContDiffAt ℝ ∞ (fun t => shadowL (bandFrame χ b t (0, 1))) s :=
    shadowL.contDiff.contDiffAt.comp s (hfr.clm_apply contDiffAt_const)
  refine (h01.inner ℝ h10).div (h10.inner ℝ h10) ?_
  rw [Ne, inner_self_eq_zero]
  exact himm

/-- The derivative of `δ` times the slope of the band is a smooth function of the parameter of
the core, if on the support of `δ` the core runs in the chart and has an immersed shadow. -/
theorem contDiff_deriv_mul_slope (hχ : IsFibreChart o p e χ) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hδ : ContDiff ℝ ∞ δ) (hsupp : ∀ s ∈ tsupport δ, b (s, 0) ∈ range χ)
    (himm : ∀ s ∈ tsupport δ, shadowL (bandFrame χ b s (1, 0)) ≠ 0) :
    ContDiff ℝ ∞ fun s => deriv δ s * slope χ b s := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s ∈ tsupport δ
  · exact (contDiff_infty_iff_deriv.1 hδ).2.contDiffAt.mul
      (contDiffAt_slope hχ hb (hsupp s hs) (himm s hs))
  · have h0 : δ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hs
    have h1 : (fun t => deriv δ t * slope χ b t) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [h0.eventually_nhds] with t ht
      have ht' : δ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := ht
      rw [ht'.deriv_eq]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-! ### The moved band is smooth -/

/-- The heights by which the points of the band are moved depend smoothly on the time and on the
parameters. -/
theorem contDiff_liftAmount (hχ : IsFibreChart o p e χ) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hθ : ContDiff ℝ ∞ θ) (hδ : ContDiff ℝ ∞ δ) (hsupp : ∀ s ∈ tsupport δ, b (s, 0) ∈ range χ)
    (himm : ∀ s ∈ tsupport δ, shadowL (bandFrame χ b s (1, 0)) ≠ 0) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => liftAmount χ b θ δ z.1 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2 := contDiff_snd.comp contDiff_snd
  exact contDiff_fst.mul ((hθ.comp h2).mul ((hδ.comp h1).add
    (h2.mul ((contDiff_deriv_mul_slope hχ hb hδ hsupp himm).comp h1))))

/-- At the points which the band maps into the chart, the moved band is given by the chart. -/
theorem liftBand_of_mem_range (hχ : IsFibreChart o p e χ) {q : ℝ × ℝ} (hq : b q ∈ range χ)
    (lam : ℝ) :
    liftBand χ b θ δ lam q = χ (fibreInv χ (b q) + heightLift (liftAmount χ b θ δ lam q)) := by
  by_cases h : liftAmount χ b θ δ lam q = 0
  · rw [liftBand_of_eq_zero h, h, map_zero, add_zero, hχ.apply_fibreInv hq]
  · simp [liftBand, h]

/-- The core of the moved band, in the chart: the core of `b` moved by the height
`lam * δ s`. -/
theorem liftBand_core (hχ : IsFibreChart o p e χ) (hθ : θ 0 = 1) {s : ℝ}
    (hs : b (s, 0) ∈ range χ) (lam : ℝ) :
    liftBand χ b θ δ lam (s, 0) = χ (fibreInv χ (b (s, 0)) + heightLift (lam * δ s)) := by
  rw [liftBand_of_mem_range hχ hs, liftAmount_core hθ]

/-- **The moved band is smooth**, jointly in the time and the parameters, if on the support of
`δ` the core runs in the chart with an immersed shadow, and the band maps the parameters `(s, u)`
with `s` in the support of `δ` and `u` in the support of the cut-off `θ` into the chart. -/
theorem contMDiff_liftBand (hχ : IsFibreChart o p e χ) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hθ : ContDiff ℝ ∞ θ) (hδ : ContDiff ℝ ∞ δ) (hsupp : ∀ s ∈ tsupport δ, b (s, 0) ∈ range χ)
    (himm : ∀ s ∈ tsupport δ, shadowL (bandFrame χ b s (1, 0)) ≠ 0)
    (hθsupp : ∀ s ∈ tsupport δ, ∀ u ∈ tsupport θ, b (s, u) ∈ range χ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun z : ℝ × ℝ × ℝ => liftBand χ b θ δ z.1 z.2 := by
  intro z
  have hcont : Continuous fun z : ℝ × ℝ × ℝ => b z.2 := hb.continuous.comp continuous_snd
  by_cases hz : b z.2 ∈ range χ
  · -- in the chart
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => fibreInv χ (b z.2) +
        heightLift (liftAmount χ b θ δ z.1 z.2)) z :=
      ((contDiffAt_fibreInv_comp hχ hb hz).comp z contDiffAt_snd).add
        (heightLift.contDiff.comp (contDiff_liftAmount hχ hb hθ hδ hsupp himm)).contDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => χ (fibreInv χ (b z.2) +
        heightLift (liftAmount χ b θ δ z.1 z.2))) z :=
      hχ.contMDiff.contMDiffAt.comp z h1.contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hχ.isOpen_range.mem_nhds hz)] with w hw
    exact liftBand_of_mem_range hχ hw w.1
  · -- outside the chart nothing moves
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => b z.2) z :=
      (hb.comp contDiff_snd.contMDiff).contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    by_cases hs : z.2.1 ∈ tsupport δ
    · have hu : z.2.2 ∉ tsupport θ := fun hu => hz (hθsupp _ hs _ hu)
      have hopen : IsOpen {w : ℝ × ℝ × ℝ | w.2.2 ∉ tsupport θ} :=
        (isClosed_tsupport θ).isOpen_compl.preimage (continuous_snd.comp continuous_snd)
      filter_upwards [hopen.mem_nhds hu] with w hw
      exact liftBand_of_eq_zero (liftAmount_of_notMem_tsupport_cutoff hw w.1)
    · have hopen : IsOpen {w : ℝ × ℝ × ℝ | w.2.1 ∉ tsupport δ} :=
        (isClosed_tsupport δ).isOpen_compl.preimage (continuous_fst.comp continuous_snd)
      filter_upwards [hopen.mem_nhds hs] with w hw
      exact liftBand_of_eq_zero (liftAmount_of_notMem_tsupport hw w.1)

/-! ### The moved band is immersed along its core -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace F] in
/-- The vertical vectors of `ℝ³` have no shadow. -/
theorem shadowL_heightLift (d : ℝ) : shadowL (heightLift d) = 0 := by
  ext i
  fin_cases i <;> simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]

/-- **The moved band is immersed along its core**: if the band `b` has injective differential at
the point of parameter `s` of its core, so has the moved band, at every time. -/
theorem injective_mfderiv_liftBand (hχ : IsFibreChart o p e χ)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (hθ : ContDiff ℝ ∞ θ) (hδ : ContDiff ℝ ∞ δ)
    (hsupp : ∀ s ∈ tsupport δ, b (s, 0) ∈ range χ)
    (himm : ∀ s ∈ tsupport δ, shadowL (bandFrame χ b s (1, 0)) ≠ 0)
    (hθsupp : ∀ s ∈ tsupport δ, ∀ u ∈ tsupport θ, b (s, u) ∈ range χ)
    (hθ1 : θ =ᶠ[𝓝 0] fun _ => (1 : ℝ)) (lam : ℝ) {s : ℝ}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (liftBand χ b θ δ lam) (s, 0)) := by
  by_cases hs : s ∈ tsupport δ
  swap
  · -- nothing moves near the parameter
    have hopen : IsOpen {q : ℝ × ℝ | q.1 ∉ tsupport δ} :=
      (isClosed_tsupport δ).isOpen_compl.preimage continuous_fst
    have hev : liftBand χ b θ δ lam =ᶠ[𝓝 (s, 0)] b := by
      filter_upwards [hopen.mem_nhds hs] with q hq
      exact liftBand_of_eq_zero (liftAmount_of_notMem_tsupport hq lam)
    rw [hev.mfderiv_eq]
    exact hinj
  -- in the chart
  have hx : b (s, 0) ∈ range χ := hsupp s hs
  have hGsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (liftBand χ b θ δ lam) (s, 0) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((lam, q) : ℝ × ℝ × ℝ) :=
      contDiff_const.prodMk contDiff_id
    exact ((contMDiff_liftBand hχ hb hθ hδ hsupp himm hθsupp).comp h1.contMDiff).contMDiffAt
  have hGx : liftBand χ b θ δ lam (s, 0) ∈ range χ := by
    rw [liftBand_of_mem_range hχ hx]
    exact mem_range_self _
  rw [hχ.injective_mfderiv_iff hGsm hGx]
  -- the frame of `b`
  have hA : HasFDerivAt (fun q => fibreInv χ (b q)) (bandFrame χ b s) (s, 0) :=
    ((contDiffAt_fibreInv_comp hχ hb hx).differentiableAt (by simp)).hasFDerivAt
  have hAinj : Function.Injective (bandFrame χ b s) :=
    (hχ.injective_mfderiv_iff hb.contMDiffAt hx).1 hinj
  -- the heights near the core
  set w : ℝ → ℝ := fun t => deriv δ t * slope χ b t with hw
  have hwd : DifferentiableAt ℝ w s :=
    (contDiff_deriv_mul_slope hχ hb hδ hsupp himm).differentiable (by simp) s
  set φ : ℝ × ℝ → ℝ := fun q => lam * (δ q.1 + q.2 * w q.1) with hφ
  set L : ℝ × ℝ →L[ℝ] ℝ := lam • (deriv δ s • ContinuousLinearMap.fst ℝ ℝ ℝ +
    w s • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hφd : HasFDerivAt φ L (s, 0) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => δ q.1)
        (deriv δ s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
      (hδ.differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt (s, (0 : ℝ)) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 * w q.1)
        (w s • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
      have hw1 : HasFDerivAt (fun q : ℝ × ℝ => w q.1)
          (deriv w s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) := by
        have hd : HasDerivAt w (deriv w s) ((s, (0 : ℝ)) : ℝ × ℝ).1 := hwd.hasDerivAt
        exact hd.comp_hasFDerivAt (s, (0 : ℝ)) hasFDerivAt_fst
      have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))).mul hw1
      exact h3.congr_fderiv (by simp)
    exact (h1.add h2).const_mul lam
  have hev : (fun y => fibreInv χ (liftBand χ b θ δ lam y)) =ᶠ[𝓝 (s, 0)]
      fun y => fibreInv χ (b y) + heightLift (φ y) := by
    have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s, 0), θ y.2 = 1 :=
      (continuous_snd.tendsto ((s, 0) : ℝ × ℝ)).eventually hθ1
    filter_upwards [hb.continuous.continuousAt.preimage_mem_nhds (hχ.isOpen_range.mem_nhds hx),
      h1] with y hy hy1
    rw [liftBand_of_mem_range hχ hy, hχ.fibreInv_apply]
    simp only [liftAmount, hy1, one_mul, hφ, hw]
  have hder : HasFDerivAt (fun y => fibreInv χ (liftBand χ b θ δ lam y))
      (bandFrame χ b s + heightLift.comp L) (s, 0) :=
    (hA.add (heightLift.hasFDerivAt.comp (s, 0) hφd)).congr_of_eventuallyEq hev
  rw [hder.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨α, β⟩ := v
  have hsplit : ((α, β) : ℝ × ℝ) = α • ((1, 0) : ℝ × ℝ) + β • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hind : ∀ α β : ℝ, α • bandFrame χ b s (1, 0) + β • bandFrame χ b s (0, 1) = 0 →
      α = 0 ∧ β = 0 := by
    intro α β h
    have h1 : bandFrame χ b s (α, β) = 0 := by
      have h2 : ((α, β) : ℝ × ℝ) = α • ((1, 0) : ℝ × ℝ) + β • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [h2, map_add, map_smul, map_smul, h]
    have h3 := hAinj (h1.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have hkey : α • (bandFrame χ b s (1, 0) + (lam * deriv δ s) • heightLift 1) +
      β • (bandFrame χ b s (0, 1) + ((lam * deriv δ s) *
        (inner ℝ (shadowL (bandFrame χ b s (0, 1))) (shadowL (bandFrame χ b s (1, 0))) /
          inner ℝ (shadowL (bandFrame χ b s (1, 0))) (shadowL (bandFrame χ b s (1, 0))))) •
        heightLift 1) = 0 := by
    have hLv : L (α, β) = lam * (deriv δ s * α + w s * β) := by
      simp [hL]
      ring
    have h1 : heightLift (L (α, β)) = (lam * (deriv δ s * α + w s * β)) • heightLift 1 := by
      rw [hLv]
      conv_rhs => rw [← map_smul, smul_eq_mul, mul_one]
    have h2 : (bandFrame χ b s + heightLift.comp L) (α, β) =
        α • bandFrame χ b s (1, 0) + β • bandFrame χ b s (0, 1) +
          (lam * (deriv δ s * α + w s * β)) • heightLift 1 := by
      change bandFrame χ b s (α, β) + heightLift (L (α, β)) = _
      rw [h1]
      conv_lhs => rw [hsplit, map_add, map_smul, map_smul]
    rw [h2] at hv
    rw [← hv]
    simp only [hw, slope]
    module
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul_eq_zero (shadowL_heightLift 1) (himm s hs) hind
    (lam * deriv δ s) α β hkey
  rw [h1, h2]
  rfl

end Band

/-! ### Families of bands -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {g : Fin n → ℝ × ℝ → M} {θ : ℝ → ℝ} {δ : Fin n → ℝ → ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace F] in
/-- The closed support of a periodic function is invariant under the translation by the
period. -/
theorem add_mem_tsupport_iff {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) (s : ℝ) :
    s + c ∈ tsupport f ↔ s ∈ tsupport f := by
  have h1 : (Homeomorph.addRight c) ⁻¹' Function.support f = Function.support f := by
    ext x
    simp [Function.mem_support, hf x]
  have h2 : (Homeomorph.addRight c) ⁻¹' tsupport f = tsupport f := by
    rw [tsupport, Homeomorph.preimage_closure, h1]
  conv_rhs => rw [← h2]
  rfl

/-- **The moved cores are disjoint and embedded**, if the cores of the bands `g i` are, and if
two different parameter points of the cores which lie in the chart over the same point of the
base are never moved to the same height. -/
theorem injOn_liftBand_core (hχ : IsFibreChart o p e χ) (hθ : θ 0 = 1)
    (hinj : InjOn (fun x : Fin n × ℝ => g x.1 (x.2, 0)) {x | x.2 ∈ Ico 0 (2 * Real.pi)})
    (hsupp : ∀ i, ∀ s ∈ tsupport (δ i), g i (s, 0) ∈ range χ) (lam : ℝ)
    (hne : ∀ i j s t, s ∈ Ico 0 (2 * Real.pi) → t ∈ Ico 0 (2 * Real.pi) → (i, s) ≠ (j, t) →
      g i (s, 0) ∈ range χ → g j (t, 0) ∈ range χ → p (g i (s, 0)) = p (g j (t, 0)) →
      fibreInv χ (g i (s, 0)) 2 + lam * δ i s ≠ fibreInv χ (g j (t, 0)) 2 + lam * δ j t) :
    InjOn (fun x : Fin n × ℝ => liftBand χ (g x.1) θ (δ x.1) lam (x.2, 0))
      {x | x.2 ∈ Ico 0 (2 * Real.pi)} := by
  -- a core point outside the chart is not moved
  have hout : ∀ i s, g i (s, 0) ∉ range χ →
      liftBand χ (g i) θ (δ i) lam (s, 0) = g i (s, 0) := by
    intro i s hs
    refine liftBand_core_of_eq_zero hθ ?_ lam
    by_contra h0
    exact hs (hsupp i s (subset_tsupport _ h0))
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht heq
  simp only at heq
  by_contra hneq
  by_cases hi : g i (s, 0) ∈ range χ
  · by_cases hj : g j (t, 0) ∈ range χ
    · rw [liftBand_core hχ hθ hi, liftBand_core hχ hθ hj] at heq
      have hvec := hχ.injective heq
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hvec
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hvec
      have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hvec
      simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply] at h0 h1 h2
      refine hne i j s t hs ht hneq hi hj ?_ h2
      rw [← hχ.apply_fibreInv hi, ← hχ.apply_fibreInv hj, hχ.proj, hχ.proj, h0, h1]
    · rw [hout j t hj] at heq
      refine hj ?_
      rw [← heq, liftBand_core hχ hθ hi]
      exact mem_range_self _
  · rw [hout i s hi] at heq
    by_cases hj : g j (t, 0) ∈ range χ
    · refine hi ?_
      rw [heq, liftBand_core hχ hθ hj]
      exact mem_range_self _
    · rw [hout j t hj] at heq
      exact hneq (hinj hs ht heq)

/-- **The moved bands are germs of bands.**  Let `g` be germs of annuli and Möbius bands and let
the cores be moved in the fibre chart `χ` by the heights `lam * δ i s`, where the functions
`δ i` are smooth of period `2π`, on their supports the cores run in the chart with immersed
shadows, and the bands map the parameters `(s, u)` with `s` in the support of `δ i` and `u` in
the support of the even cut-off `θ` into the chart.  If no two different points of the cores
over one point of the base are moved to the same height, the moved bands are germs of annuli and
Möbius bands. -/
theorem isTwistedBandGerm_liftBand (hχ : IsFibreChart o p e χ) (hg : IsTwistedBandGerm I g)
    (hθ : ContDiff ℝ ∞ θ) (hθ1 : θ =ᶠ[𝓝 0] fun _ => (1 : ℝ)) (hθeven : ∀ u, θ (-u) = θ u)
    (hδ : ∀ i, ContDiff ℝ ∞ (δ i)) (hδper : ∀ i, Function.Periodic (δ i) (2 * Real.pi))
    (hsupp : ∀ i, ∀ s ∈ tsupport (δ i), g i (s, 0) ∈ range χ)
    (himm : ∀ i, ∀ s ∈ tsupport (δ i), shadowL (bandFrame χ (g i) s (1, 0)) ≠ 0)
    (hθsupp : ∀ i, ∀ s ∈ tsupport (δ i), ∀ u ∈ tsupport θ, g i (s, u) ∈ range χ) (lam : ℝ)
    (hne : ∀ i j s t, s ∈ Ico 0 (2 * Real.pi) → t ∈ Ico 0 (2 * Real.pi) → (i, s) ≠ (j, t) →
      g i (s, 0) ∈ range χ → g j (t, 0) ∈ range χ → p (g i (s, 0)) = p (g j (t, 0)) →
      fibreInv χ (g i (s, 0)) 2 + lam * δ i s ≠ fibreInv χ (g j (t, 0)) 2 + lam * δ j t) :
    IsTwistedBandGerm I fun i => liftBand χ (g i) θ (δ i) lam := by
  obtain ⟨hsm, hrule, himmg, hinj, hint⟩ := hg
  have hθ0 : θ 0 = 1 := hθ1.eq_of_nhds
  refine ⟨fun i => ?_, fun i => ?_, fun i s => ?_, ?_, fun i s => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((lam, q) : ℝ × ℝ × ℝ) :=
      contDiff_const.prodMk contDiff_id
    exact (contMDiff_liftBand hχ (hsm i) hθ (hδ i) (hsupp i) (himm i) (hθsupp i)).comp
      h1.contMDiff
  · rcases hrule i with h | h
    · exact Or.inl fun s u => liftBand_add_two_pi_of_periodic h (hδper i) lam s u
    · exact Or.inr fun s u => liftBand_add_two_pi_of_antiperiodic h (hδper i) hθeven lam s u
  · exact injective_mfderiv_liftBand hχ (hsm i) hθ (hδ i) (hsupp i) (himm i) (hθsupp i) hθ1 lam
      (himmg i s)
  · exact injOn_liftBand_core hχ hθ0 hinj hsupp lam hne
  · change I.IsInteriorPoint (liftBand χ (g i) θ (δ i) lam (s, 0))
    by_cases hs : g i (s, 0) ∈ range χ
    · rw [liftBand_core hχ hθ0 hs]
      exact hχ.isInteriorPoint _
    · have h0 : δ i s = 0 := by
        by_contra h0
        exact hs (hsupp i s (subset_tsupport _ h0))
      rw [liftBand_core_of_eq_zero hθ0 h0]
      exact hint i s

/-- **A cut-off for the moved bands.**  If on the supports of the periodic functions `δ i` the
cores of the bands `g i` run in the chart, there is a smooth even function `θ`, equal to `1`
near `0`, such that the bands map the parameters `(s, u)` with `s` in the support of `δ i` and
`u` in the support of `θ` into the chart. -/
theorem exists_cutoff (hχ : IsFibreChart o p e χ) (hg : IsTwistedBandGerm I g)
    (hδper : ∀ i, Function.Periodic (δ i) (2 * Real.pi))
    (hsupp : ∀ i, ∀ s ∈ tsupport (δ i), g i (s, 0) ∈ range χ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (θ =ᶠ[𝓝 0] fun _ => (1 : ℝ)) ∧ (∀ u, θ (-u) = θ u) ∧
      ∀ i, ∀ s ∈ tsupport (δ i), ∀ u ∈ tsupport θ, g i (s, u) ∈ range χ := by
  obtain ⟨hsm, hrule, -, -, -⟩ := hg
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have key : ∀ i, ∃ ε > 0, ∀ s ∈ tsupport (δ i), ∀ u : ℝ, |u| < ε → g i (s, u) ∈ range χ := by
    intro i
    have hK : IsCompact (tsupport (δ i) ∩ Icc 0 (2 * Real.pi)) :=
      isCompact_Icc.inter_left (isClosed_tsupport _)
    have hS : IsCompact ((fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) ''
        (tsupport (δ i) ∩ Icc 0 (2 * Real.pi))) :=
      hK.image (continuous_id.prodMk continuous_const)
    have hV : IsOpen {q : ℝ × ℝ | g i q ∈ range χ} :=
      hχ.isOpen_range.preimage (hsm i).continuous
    have hSV : (fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) '' (tsupport (δ i) ∩ Icc 0 (2 * Real.pi)) ⊆
        {q : ℝ × ℝ | g i q ∈ range χ} := by
      rintro _ ⟨s, hs, rfl⟩
      exact hsupp i s hs.1
    obtain ⟨ε, hε, hsub⟩ := hS.exists_thickening_subset_open hV hSV
    refine ⟨ε, hε, fun s hs u hu => ?_⟩
    -- reduce the parameter to the interval `[0, 2π)`
    set k : ℤ := toIcoDiv hp 0 s with hk
    set s₀ : ℝ := toIcoMod hp 0 s with hs₀
    have hsk : s = s₀ + k * (2 * Real.pi) := by
      have := toIcoMod_add_toIcoDiv_zsmul hp 0 s
      rw [zsmul_eq_mul] at this
      exact this.symm
    have hs₀mem : s₀ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      have := toIcoMod_mem_Ico hp 0 s
      simpa using this
    have hs₀supp : s₀ ∈ tsupport (δ i) := by
      rw [← add_mem_tsupport_iff ((hδper i).int_mul k), ← hsk]
      exact hs
    obtain ⟨c, hc, hgk⟩ := exists_sign_forall_apply_add_int_mul (hrule i) k
    have hmem : g i (s₀, c * u) ∈ range χ := by
      refine hsub (Metric.mem_thickening_iff.2 ⟨(s₀, 0), ⟨s₀, ⟨hs₀supp, hs₀mem.1, hs₀mem.2.le⟩,
        rfl⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_mul]
      rcases hc with rfl | rfl <;> simpa using hu
    rw [hsk, hgk]
    exact hmem
  choose ε' hε' hε'mem using key
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i, ε ≤ ε' i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ε',
        (Finset.lt_inf'_iff _).2 fun i _ => hε' i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  set f : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩ with hf
  refine ⟨f, f.contDiff, f.eventuallyEq_one, fun u => f.neg u, fun i s hs u hu => ?_⟩
  refine hε'mem i s hs u (lt_of_lt_of_le ?_ (hεle i))
  rw [f.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs] at hu
  have : f.rOut = ε / 2 := rfl
  linarith

end Family

end Skein.VerticalMove

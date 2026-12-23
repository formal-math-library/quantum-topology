/-
The window clauses of an event in affine charts with shortened rows, from one nondegenerate
crossing.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventOfChart
import Canon.Lemmas.Analysis.CrossingWindow

/-!
# The window of a crossing in affine charts with shortened rows

A family of framed curves `γ`, `ν` of space, smooth near the time `s₀` and the parameter `t₀`,
crosses the core of the charts `RibbonGraphB.affineChart K w n x₀` at `(s₀, t₀)`: the offset
`((γ y).1, (γ y).2.1) - K (y.1, (γ y).2.2)` of the curve from the core at its height vanishes
there. The crossing is nondegenerate if the derivative of the offset in the time and the
parameter is invertible and the curve is not tangent to the plane of the normals.

`RibbonGraphB.exists_chartWindow` turns such a crossing into the clauses of
`RibbonGraphB.Diagram.ChartEvent` on the window of the crossing ribbon, for the charts whose
rows are shortened by a factor `μ₀` near the height of the crossing and a tube of a fixed
half-width `r`, whenever `μ₀ r` is small: the first coordinate in the charts is strictly
monotone on the window and runs from beyond one side of the tube to beyond the other, the
depth is at most a multiple of `μ₀ r`, the flat parts of the framing vectors lie in a half-plane,
and over the cable the ribbon lies on one side of the plane of the rows at the time
`s₀ - c μ₀ r` and on the other side at the time `s₀ + c μ₀ r`. The constants do not depend on
`μ₀`, on `r`, or on the family outside a neighbourhood of `(s₀, t₀)`.

The proof reads the coordinates in the shortened charts off those in the charts `K`, `w`, `n`
(`RibbonGraphB.chartCoord_smul_row`, `RibbonGraphB.chartFrame_smul_row`), where the statement is
`CrossingWindow.exists_window` for the first two coordinates of the family; the derivative of
the offset is expressed through them in `RibbonGraphB.fderiv_offset`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-! ### The plane -/

/-- The determinant of a linear map of the plane is the determinant of the images of the two
vectors of the standard basis. -/
theorem det_eq_det₂ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : L.det = det₂ (L (1, 0)) (L (0, 1)) := by
  have h := LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, ContinuousLinearMap.coe_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one, det₂]
  ring

/-- Multiplying the first of two vectors of the plane by `μ` multiplies the determinant by `μ`. -/
theorem det₂_smul_left (μ : ℝ) (u v : ℝ × ℝ) : det₂ (μ • u) v = μ * det₂ u v := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Multiplying the second of two vectors of the plane by `μ` multiplies the determinant by `μ`. -/
theorem det₂_smul_right (μ : ℝ) (u v : ℝ × ℝ) : det₂ u (μ • v) = μ * det₂ u v := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant of `p • w + q • n` and `a • w + b • n` is `p * b - q * a` times the determinant
of `w` and `n`. -/
theorem det₂_smul_add_smul_add (p q a b : ℝ) (w n : ℝ × ℝ) :
    det₂ (p • w + q • n) (a • w + b • n) = (p * b - q * a) * det₂ w n := by
  simp only [det₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  ring

/-- The derivative of a map of the plane after a change of the second variable. -/
theorem fderiv_comp_snd {G : ℝ × ℝ → ℝ × ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {y : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G (y.1, φ y.2)) (hφ : HasDerivAt φ φ' y.2) (v : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => G (y.1, φ y.2)) y v =
      fderiv ℝ G (y.1, φ y.2) (v.1, v.2 * φ') := by
  have hm : HasFDerivAt (fun y : ℝ × ℝ => (y.1, φ y.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ φ').comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) y :=
    hasFDerivAt_fst.prodMk (hφ.hasFDerivAt.comp y hasFDerivAt_snd)
  have h := hG.hasFDerivAt.comp y hm
  have h' : fderiv ℝ (fun y : ℝ × ℝ => G (y.1, φ y.2)) y = _ := h.fderiv
  rw [h']
  simp

/-- A change of the second variable multiplies the determinant of the derivative of a map of
the plane by the derivative of the change. -/
theorem det_fderiv_comp_snd {G : ℝ × ℝ → ℝ × ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {y : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G (y.1, φ y.2)) (hφ : HasDerivAt φ φ' y.2) :
    (fderiv ℝ (fun y : ℝ × ℝ => G (y.1, φ y.2)) y).det =
      φ' * (fderiv ℝ G (y.1, φ y.2)).det := by
  rw [det_eq_det₂, det_eq_det₂, fderiv_comp_snd hG hφ, fderiv_comp_snd hG hφ]
  simp only [zero_mul, one_mul]
  have e : (((0 : ℝ), φ') : ℝ × ℝ) = φ' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_smul, det₂_smul_right]

/-! ### Charts with shortened rows -/

/-- The coordinates of a point in the charts whose rows at its height are shortened by the
factor `μ₀`: the first coordinate, counted from `x₀`, is divided by `μ₀`. -/
theorem chartCoord_smul_row {K w w' n : ℝ × ℝ → ℝ × ℝ} {x₀ s μ₀ : ℝ} {P : ℝ × ℝ × ℝ}
    (hμ : μ₀ ≠ 0) (hw : w' (s, P.2.2) = μ₀ • w (s, P.2.2)) :
    chartCoord K w' n x₀ (s, P) =
      (x₀ + ((chartCoord K w n x₀ (s, P)).1 - x₀) / μ₀, (chartCoord K w n x₀ (s, P)).2) := by
  simp only [chartCoord, hw, det₂_smul_left, add_sub_cancel_left]
  rw [mul_div_mul_left _ _ hμ, div_div, mul_comm μ₀]

/-- The vector that the derivative of the charts with the rows shortened by the factor `μ₀`
near a height carries to a given vector: its first coordinate is divided by `μ₀`. -/
theorem chartFrame_smul_row {K w w' n : ℝ × ℝ → ℝ × ℝ} {x₀ s μ₀ : ℝ} {q : ℝ × ℝ × ℝ}
    (V : ℝ × ℝ × ℝ) (hμ : μ₀ ≠ 0) (hw : w' (s, q.2.2) = μ₀ • w (s, q.2.2))
    (hw' : fderiv ℝ w' (s, q.2.2) (0, 1) = μ₀ • fderiv ℝ w (s, q.2.2) (0, 1)) :
    chartFrame K w' n x₀ (s, (x₀ + (q.1 - x₀) / μ₀, q.2), V) =
      ((chartFrame K w n x₀ (s, q, V)).1 / μ₀, (chartFrame K w n x₀ (s, q, V)).2) := by
  have ht : chartTilt K w' n x₀ (s, (x₀ + (q.1 - x₀) / μ₀, q.2)) = chartTilt K w n x₀ (s, q) := by
    simp only [chartTilt, hw', add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hμ]
  simp only [chartFrame, ht, hw, det₂_smul_left]
  rw [mul_div_mul_left _ _ hμ, div_div, mul_comm μ₀]

namespace ChartDip

/-- Dividing the first coordinates of two vectors by `μ₀` divides the flat part of the second
modulo the first by `μ₀ ^ 2`. -/
theorem flat_div (τ f : ℝ × ℝ × ℝ) (μ₀ : ℝ) :
    flat (τ.1 / μ₀, τ.2) (f.1 / μ₀, f.2) = ((flat τ f).1 / μ₀ ^ 2, (flat τ f).2 / μ₀ ^ 2) := by
  simp only [flat]
  ext
  · ring
  · ring

/-- The flat part of a vector modulo another depends continuously on the two vectors. -/
theorem continuous_flat : Continuous fun z : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => flat z.1 z.2 := by
  unfold flat
  fun_prop

end ChartDip

/-! ### A crossing of the core -/

section Crossing

variable {K w n : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ} {U : Set ℝ} {γ ν : ℝ × ℝ → ℝ × ℝ × ℝ} {s₀ t₀ : ℝ}

/-- The coordinates of a smooth family of curves in the charts are smooth where the rows and
the normals are independent. -/
theorem contDiffAt_chartCoord_comp (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs₀ : s₀ ∈ U)
    (hγ : ContDiffAt ℝ ∞ γ (s₀, t₀))
    (hd : det₂ (w (s₀, (γ (s₀, t₀)).2.2)) (n (s₀, (γ (s₀, t₀)).2.2)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) := by
  have h1 : ContDiffAt ℝ ∞ (chartCoord K w n x₀) (s₀, γ (s₀, t₀)) :=
    contDiffAt_chartCoord hU hK hw hn hs₀ hd
  exact h1.comp (s₀, t₀) (contDiffAt_fst.prodMk hγ)

/-- Near a point where the rows and the normals are independent, they are independent along
a continuous family of curves. -/
theorem eventually_det₂_ne_zero (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ))
    (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs₀ : s₀ ∈ U) (hγ : ContinuousAt γ (s₀, t₀))
    (hd : det₂ (w (s₀, (γ (s₀, t₀)).2.2)) (n (s₀, (γ (s₀, t₀)).2.2)) ≠ 0) :
    ∀ᶠ y in 𝓝 (s₀, t₀), det₂ (w (y.1, (γ y).2.2)) (n (y.1, (γ y).2.2)) ≠ 0 := by
  have hmem : (U ×ˢ (univ : Set ℝ)) ∈ 𝓝 (s₀, (γ (s₀, t₀)).2.2) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hs₀, mem_univ _⟩
  have hp : ContinuousAt (fun y : ℝ × ℝ => (y.1, (γ y).2.2)) (s₀, t₀) :=
    continuousAt_fst.prodMk (continuous_snd.continuousAt.comp
      (continuous_snd.continuousAt.comp hγ))
  have hw' : ContinuousAt (fun y : ℝ × ℝ => w (y.1, (γ y).2.2)) (s₀, t₀) :=
    ContinuousAt.comp (f := fun y : ℝ × ℝ => (y.1, (γ y).2.2)) (hw.contDiffAt hmem).continuousAt hp
  have hn' : ContinuousAt (fun y : ℝ × ℝ => n (y.1, (γ y).2.2)) (s₀, t₀) :=
    ContinuousAt.comp (f := fun y : ℝ × ℝ => (y.1, (γ y).2.2)) (hn.contDiffAt hmem).continuousAt hp
  have hdet : ContinuousAt
      (fun y : ℝ × ℝ => det₂ (w (y.1, (γ y).2.2)) (n (y.1, (γ y).2.2))) (s₀, t₀) :=
    ContinuousAt.comp (f := fun y : ℝ × ℝ => (w (y.1, (γ y).2.2), n (y.1, (γ y).2.2)))
      (g := fun z : (ℝ × ℝ) × ℝ × ℝ => det₂ z.1 z.2)
      contDiff_det₂.continuous.continuousAt (hw'.prodMk hn')
  exact hdet.eventually_ne hd

/-- **The derivative of the offset of a family of curves from the cores of the charts** at a
point of the core: it is the combination of the row and the normal there with the derivatives
of the first two coordinates of the family in the charts. -/
theorem fderiv_offset (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs₀ : s₀ ∈ U)
    (hγ : ContDiffAt ℝ ∞ γ (s₀, t₀))
    (hd : det₂ (w (s₀, (γ (s₀, t₀)).2.2)) (n (s₀, (γ (s₀, t₀)).2.2)) ≠ 0)
    (h0 : ((γ (s₀, t₀)).1, (γ (s₀, t₀)).2.1) - K (s₀, (γ (s₀, t₀)).2.2) = 0) (v : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => ((γ y).1, (γ y).2.1) - K (y.1, (γ y).2.2)) (s₀, t₀) v =
      (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) v).1 •
          w (s₀, (γ (s₀, t₀)).2.2) +
        (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) v).2.1 •
          n (s₀, (γ (s₀, t₀)).2.2) := by
  have hcc := (contDiffAt_chartCoord_comp (x₀ := x₀) hU hK hw hn hs₀ hγ hd).differentiableAt
    (by simp)
  have hT := hcc.hasFDerivAt
  have hX : HasFDerivAt (fun y : ℝ × ℝ => (chartCoord K w n x₀ (y.1, γ y)).1 - x₀)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀))) (s₀, t₀) :=
    (hasFDerivAt_fst.comp (s₀, t₀) hT).sub_const x₀
  have hY : HasFDerivAt (fun y : ℝ × ℝ => (chartCoord K w n x₀ (y.1, γ y)).2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀)))) (s₀, t₀) :=
    hasFDerivAt_fst.comp (s₀, t₀) (hasFDerivAt_snd.comp (s₀, t₀) hT)
  have hmem : (U ×ˢ (univ : Set ℝ)) ∈ 𝓝 (s₀, (γ (s₀, t₀)).2.2) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hs₀, mem_univ _⟩
  have hp : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (y.1, (γ y).2.2)) (s₀, t₀) :=
    contDiffAt_fst.prodMk hγ.snd.snd
  have hW : DifferentiableAt ℝ (fun y : ℝ × ℝ => w (y.1, (γ y).2.2)) (s₀, t₀) :=
    (ContDiffAt.comp (f := fun y : ℝ × ℝ => (y.1, (γ y).2.2)) (s₀, t₀) (hw.contDiffAt hmem)
      hp).differentiableAt (by simp)
  have hN : DifferentiableAt ℝ (fun y : ℝ × ℝ => n (y.1, (γ y).2.2)) (s₀, t₀) :=
    (ContDiffAt.comp (f := fun y : ℝ × ℝ => (y.1, (γ y).2.2)) (s₀, t₀) (hn.contDiffAt hmem)
      hp).differentiableAt (by simp)
  have hX0 : (chartCoord K w n x₀ (s₀, γ (s₀, t₀))).1 - x₀ = 0 := by
    simp [chartCoord, h0, det₂]
  have hY0 : (chartCoord K w n x₀ (s₀, γ (s₀, t₀))).2.1 = 0 := by
    simp [chartCoord, h0, det₂]
  have hsum := (hX.smul hW.hasFDerivAt).add (hY.smul hN.hasFDerivAt)
  have heq : (fun y : ℝ × ℝ => ((γ y).1, (γ y).2.1) - K (y.1, (γ y).2.2)) =ᶠ[𝓝 (s₀, t₀)]
      fun y => ((chartCoord K w n x₀ (y.1, γ y)).1 - x₀) • w (y.1, (γ y).2.2) +
        (chartCoord K w n x₀ (y.1, γ y)).2.1 • n (y.1, (γ y).2.2) := by
    filter_upwards [eventually_det₂_ne_zero hU hw hn hs₀ hγ.continuousAt hd] with y hy
    have h := det₂_div_smul_add hy (((γ y).1, (γ y).2.1) - K (y.1, (γ y).2.2))
    simp only [chartCoord, add_sub_cancel_left]
    exact h.symm
  rw [(hsum.congr_of_eventuallyEq heq).fderiv]
  simp only [hX0, hY0, zero_smul, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    zero_add]

/-- At a point of a family of framed curves where the first coordinate in the charts moves
along the curve, the flat part of the framing vector in the charts does not vanish. -/
theorem flat_chartFrame_ne_zero (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ))
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ)) (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) (hs₀ : s₀ ∈ U)
    (hγ : ContDiffAt ℝ ∞ γ (s₀, t₀))
    (hd : det₂ (w (s₀, (γ (s₀, t₀)).2.2)) (n (s₀, (γ (s₀, t₀)).2.2)) ≠ 0)
    (hind : LinearIndependent ℝ ![deriv (fun t => γ (s₀, t)) t₀, ν (s₀, t₀)])
    (ha : (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) (0, 1)).1 ≠ 0) :
    ChartDip.flat (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) (0, 1))
      (chartFrame K w n x₀ (s₀, chartCoord K w n x₀ (s₀, γ (s₀, t₀)), ν (s₀, t₀))) ≠ 0 := by
  have hcc := (contDiffAt_chartCoord_comp (x₀ := x₀) hU hK hw hn hs₀ hγ hd).differentiableAt
    (by simp)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y))
    (s₀, t₀) (0, 1) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = chartFrame K w n x₀
    (s₀, chartCoord K w n x₀ (s₀, γ (s₀, t₀)), ν (s₀, t₀)) := ⟨_, rfl⟩
  rw [← hτ] at ha ⊢
  rw [← hf]
  -- the curve of the family in the charts
  have h1 : HasDerivAt (fun t : ℝ => (s₀, t)) ((0 : ℝ), (1 : ℝ)) t₀ :=
    (hasDerivAt_const t₀ s₀).prodMk (hasDerivAt_id t₀)
  have h2 : HasDerivAt (fun t : ℝ => chartCoord K w n x₀ (s₀, γ (s₀, t))) τ t₀ := by
    rw [hτ]
    exact hcc.hasFDerivAt.comp_hasDerivAt t₀ h1
  have hΦ : HasFDerivAt (fun p => affineChart K w n x₀ (s₀, p))
      (fderiv ℝ (fun p => affineChart K w n x₀ (s₀, p)) (chartCoord K w n x₀ (s₀, γ (s₀, t₀))))
      (chartCoord K w n x₀ (s₀, γ (s₀, t₀))) :=
    (((contDiff_affineChart hK hw hn hs₀).differentiable (by simp)) _).hasFDerivAt
  have h3 := hΦ.comp_hasDerivAt t₀ h2
  have hev : (fun t : ℝ => γ (s₀, t)) =ᶠ[𝓝 t₀]
      fun t => affineChart K w n x₀ (s₀, chartCoord K w n x₀ (s₀, γ (s₀, t))) := by
    have hc : ContinuousAt (fun t : ℝ => (s₀, t)) t₀ := h1.continuousAt
    have h := hc.eventually (eventually_det₂_ne_zero hU hw hn hs₀ hγ.continuousAt hd)
    filter_upwards [h] with t ht
    exact (affineChart_chartCoord ht).symm
  have h4 : deriv (fun t : ℝ => γ (s₀, t)) t₀ =
      fderiv ℝ (fun p => affineChart K w n x₀ (s₀, p))
        (chartCoord K w n x₀ (s₀, γ (s₀, t₀))) τ :=
    (h3.congr_of_eventuallyEq hev).deriv
  have h5 : fderiv ℝ (fun p => affineChart K w n x₀ (s₀, p))
      (chartCoord K w n x₀ (s₀, γ (s₀, t₀))) f = ν (s₀, t₀) := by
    rw [hf]
    exact fderiv_affineChart_chartFrame hU hK hw hn hs₀
      (p := chartCoord K w n x₀ (s₀, γ (s₀, t₀))) hd (ν (s₀, t₀))
  intro hflat
  have e1 : τ.1 ^ 2 * f.2.1 - f.1 * τ.1 * τ.2.1 = 0 := congrArg Prod.fst hflat
  have e2 : τ.1 ^ 2 * f.2.2 - f.1 * τ.1 * τ.2.2 = 0 := congrArg Prod.snd hflat
  have e1' : τ.1 * f.2.1 - f.1 * τ.2.1 = 0 := by
    have : τ.1 * (τ.1 * f.2.1 - f.1 * τ.2.1) = 0 := by
      rw [← e1]
      ring
    exact (mul_eq_zero.1 this).resolve_left ha
  have e2' : τ.1 * f.2.2 - f.1 * τ.2.2 = 0 := by
    have : τ.1 * (τ.1 * f.2.2 - f.1 * τ.2.2) = 0 := by
      rw [← e2]
      ring
    exact (mul_eq_zero.1 this).resolve_left ha
  have hcomb : (-f.1) • τ + τ.1 • f = 0 := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        Prod.snd_zero, Prod.fst_zero]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      linarith
  have himg := congrArg (fderiv ℝ (fun p => affineChart K w n x₀ (s₀, p))
    (chartCoord K w n x₀ (s₀, γ (s₀, t₀)))) hcomb
  rw [map_add, map_smul, map_smul, map_zero, ← h4, h5] at himg
  exact ha ((LinearIndependent.pair_iff.1 hind _ _ himg).2)


end Crossing

/-! ### The window -/

/-- **The window of a nondegenerate crossing in charts with shortened rows.** Let the charts
`K`, `w`, `n` be smooth for the times of an open set `U`, and let the family of framed curves
`γ`, `ν`, smooth at `(s₀, t₀)`, cross the core at the time `s₀ ∈ U` and the parameter `t₀`, at
the height `z`, where the rows and the normals are independent: the offset of the curve from
the core vanishes at `(s₀, t₀)`, its derivative there is invertible, its derivative along the
curve is independent of the normal, and the framing vector is independent of the velocity.
Let `ζ > 0`, let `N₀` be a neighbourhood of `(s₀, t₀)` and `cmin` a number.

Then there are signs `e` and `σ`, a unit vector `v₀` and positive constants `c ≥ cmin`, `C`,
`L`, `η`, `r₀` such that for all `μ₀ > 0` and `r > 0` with `μ₀ r ≤ r₀`, all rows `w'` that are
the rows `w` shortened by the factor `μ₀` at the heights within `ζ` of `z`, and all families
`γ'`, `ν'` that agree with `γ`, `ν` on `N₀`: the window `|t - t₀| ≤ C μ₀ r` is at most half as
long as `|t - t₀| ≤ η`; for every time `s` within `2 c μ₀ r` of `s₀`, which lies in `U`, and
every parameter `t` within `η` of `t₀`, the point `(s, t)` lies in `N₀`, the height of `γ' (s, t)`
is within `ζ` of `z`, the first coordinate of `γ' (s, ·)` in the charts `K`, `w'`, `n` has a
derivative of the sign `e` and the flat part of the framing vector `ν' (s, t)` in these charts
lies on the side `v₀`; the first coordinate passes from beyond `x₀ - e r` to beyond `x₀ + e r`
on the window, where the second coordinate is at most `L μ₀ r` in absolute value; and where the
first coordinate is within `r / 16` of `x₀` on the window, the second coordinate has the sign
`σ` at the time `s₀ - c μ₀ r` and the sign `-σ` at the time `s₀ + c μ₀ r`. -/
theorem exists_chartWindow {K w n : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hK : ContDiffOn ℝ ∞ K (U ×ˢ univ)) (hw : ContDiffOn ℝ ∞ w (U ×ˢ univ))
    (hn : ContDiffOn ℝ ∞ n (U ×ˢ univ)) {γ ν : ℝ × ℝ → ℝ × ℝ × ℝ} {s₀ t₀ z : ℝ}
    (hs₀ : s₀ ∈ U) (hγ : ContDiffAt ℝ ∞ γ (s₀, t₀)) (hν : ContDiffAt ℝ ∞ ν (s₀, t₀))
    (hz : (γ (s₀, t₀)).2.2 = z) (hd : det₂ (w (s₀, z)) (n (s₀, z)) ≠ 0)
    (h0 : ((γ (s₀, t₀)).1, (γ (s₀, t₀)).2.1) - K (s₀, (γ (s₀, t₀)).2.2) = 0)
    (hdet : (fderiv ℝ (fun y : ℝ × ℝ => ((γ y).1, (γ y).2.1) - K (y.1, (γ y).2.2))
      (s₀, t₀)).det ≠ 0)
    (htan : det₂ (fderiv ℝ (fun y : ℝ × ℝ => ((γ y).1, (γ y).2.1) - K (y.1, (γ y).2.2))
      (s₀, t₀) (0, 1)) (n (s₀, z)) ≠ 0)
    (hind : LinearIndependent ℝ ![deriv (fun t => γ (s₀, t)) t₀, ν (s₀, t₀)])
    {ζ : ℝ} (hζ : 0 < ζ) {N₀ : Set (ℝ × ℝ)} (hN₀ : N₀ ∈ 𝓝 (s₀, t₀)) (cmin : ℝ) :
    ∃ (e σ : ℝ) (v₀ : ℝ × ℝ) (c C L η r₀ : ℝ), (e = 1 ∨ e = -1) ∧ (σ = 1 ∨ σ = -1) ∧
      v₀.1 ^ 2 + v₀.2 ^ 2 = 1 ∧ cmin ≤ c ∧ 0 < c ∧ 0 < C ∧ 0 < L ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ μ₀ r : ℝ, 0 < μ₀ → 0 < r → μ₀ * r ≤ r₀ →
      ∀ (w' : ℝ × ℝ → ℝ × ℝ) (γ' ν' : ℝ × ℝ → ℝ × ℝ × ℝ),
        (∀ s ∈ U, ∀ z', |z' - z| ≤ ζ → w' (s, z') = μ₀ • w (s, z')) →
        (∀ y ∈ N₀, γ' y = γ y ∧ ν' y = ν y) →
        2 * (C * (μ₀ * r)) ≤ η ∧
        (∀ s ∈ Icc (s₀ - 2 * c * (μ₀ * r)) (s₀ + 2 * c * (μ₀ * r)), s ∈ U ∧
          (∀ t ∈ Icc (t₀ - η) (t₀ + η), (s, t) ∈ N₀ ∧ |(γ' (s, t)).2.2 - z| ≤ ζ ∧
            0 < e * deriv (fun t => (chartCoord K w' n x₀ (s, γ' (s, t))).1) t ∧
            0 < (ChartDip.flat (deriv (fun t => chartCoord K w' n x₀ (s, γ' (s, t))) t)
                (chartFrame K w' n x₀
                  (s, chartCoord K w' n x₀ (s, γ' (s, t)), ν' (s, t)))).1 * v₀.1 +
              (ChartDip.flat (deriv (fun t => chartCoord K w' n x₀ (s, γ' (s, t))) t)
                (chartFrame K w' n x₀
                  (s, chartCoord K w' n x₀ (s, γ' (s, t)), ν' (s, t)))).2 * v₀.2) ∧
          r ≤ e * (x₀ - (chartCoord K w' n x₀ (s, γ' (s, t₀ - C * (μ₀ * r)))).1) ∧
          r ≤ e * ((chartCoord K w' n x₀ (s, γ' (s, t₀ + C * (μ₀ * r)))).1 - x₀) ∧
          ∀ t ∈ Icc (t₀ - C * (μ₀ * r)) (t₀ + C * (μ₀ * r)),
            |(chartCoord K w' n x₀ (s, γ' (s, t))).2.1| ≤ L * (μ₀ * r)) ∧
        (∀ t ∈ Icc (t₀ - C * (μ₀ * r)) (t₀ + C * (μ₀ * r)),
          |(chartCoord K w' n x₀ (s₀ - c * (μ₀ * r), γ' (s₀ - c * (μ₀ * r), t))).1 - x₀| ≤
              r / 16 →
            0 < σ * (chartCoord K w' n x₀ (s₀ - c * (μ₀ * r), γ' (s₀ - c * (μ₀ * r), t))).2.1) ∧
        ∀ t ∈ Icc (t₀ - C * (μ₀ * r)) (t₀ + C * (μ₀ * r)),
          |(chartCoord K w' n x₀ (s₀ + c * (μ₀ * r), γ' (s₀ + c * (μ₀ * r), t))).1 - x₀| ≤
              r / 16 →
            σ * (chartCoord K w' n x₀ (s₀ + c * (μ₀ * r), γ' (s₀ + c * (μ₀ * r), t))).2.1 < 0 := by
  subst hz
  -- the coordinates of the family in the charts
  have hccD : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) :=
    contDiffAt_chartCoord_comp hU hK hw hn hs₀ hγ hd
  have hT := (hccD.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨T, hTdef⟩ : ∃ T, T = fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y))
    (s₀, t₀) := ⟨_, rfl⟩
  rw [← hTdef] at hT
  have hFD : ContDiffAt ℝ 1 (fun y : ℝ × ℝ => ((chartCoord K w n x₀ (y.1, γ y)).1 - x₀,
      (chartCoord K w n x₀ (y.1, γ y)).2.1)) (s₀, t₀) :=
    ((hccD.fst.sub contDiffAt_const).prodMk hccD.snd.fst).of_le (by simp)
  have hF0 : ((chartCoord K w n x₀ (s₀, γ (s₀, t₀))).1 - x₀,
      (chartCoord K w n x₀ (s₀, γ (s₀, t₀))).2.1) = (0 : ℝ × ℝ) := by
    simp [chartCoord, h0, det₂]
  have hFd : HasFDerivAt (fun y : ℝ × ℝ => ((chartCoord K w n x₀ (y.1, γ y)).1 - x₀,
      (chartCoord K w n x₀ (y.1, γ y)).2.1))
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp T).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp T)))
      (s₀, t₀) :=
    ((hasFDerivAt_fst.comp (s₀, t₀) hT).sub_const x₀).prodMk
      (hasFDerivAt_fst.comp (s₀, t₀) (hasFDerivAt_snd.comp (s₀, t₀) hT))
  have hab : fderiv ℝ (fun y : ℝ × ℝ => ((chartCoord K w n x₀ (y.1, γ y)).1 - x₀,
      (chartCoord K w n x₀ (y.1, γ y)).2.1)) (s₀, t₀) (0, 1) = ((T (0, 1)).1, (T (0, 1)).2.1) := by
    rw [hFd.fderiv]
    rfl
  have hpq : fderiv ℝ (fun y : ℝ × ℝ => ((chartCoord K w n x₀ (y.1, γ y)).1 - x₀,
      (chartCoord K w n x₀ (y.1, γ y)).2.1)) (s₀, t₀) (1, 0) = ((T (1, 0)).1, (T (1, 0)).2.1) := by
    rw [hFd.fderiv]
    rfl
  -- transversality
  have hgt := fderiv_offset (x₀ := x₀) hU hK hw hn hs₀ hγ hd h0 (0, 1)
  have hgs := fderiv_offset (x₀ := x₀) hU hK hw hn hs₀ hγ hd h0 (1, 0)
  rw [← hTdef] at hgt hgs
  have ha : (T (0, 1)).1 ≠ 0 := by
    intro h
    apply htan
    rw [hgt, det₂_smul_add_left, h, zero_mul]
  have hΔ : (T (0, 1)).1 * (T (1, 0)).2.1 - (T (0, 1)).2.1 * (T (1, 0)).1 ≠ 0 := by
    intro h
    apply hdet
    rw [det_eq_det₂, hgs, hgt, det₂_smul_add_smul_add]
    have : (T (1, 0)).1 * (T (0, 1)).2.1 - (T (1, 0)).2.1 * (T (0, 1)).1 = 0 := by linarith
    rw [this, zero_mul]
  obtain ⟨e, he, hea⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (T (0, 1)).1 := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨σ, hσ, hσΔ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * ((T (0, 1)).1 *
      ((T (0, 1)).1 * (T (1, 0)).2.1 - (T (0, 1)).2.1 * (T (1, 0)).1)) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero ha hΔ) with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  -- the side of the flat parts
  have hflat := flat_chartFrame_ne_zero (x₀ := x₀) hU hK hw hn hs₀ hγ hd hind (hTdef ▸ ha)
  rw [← hTdef] at hflat
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, φ₀ = ChartDip.flat (T (0, 1))
    (chartFrame K w n x₀ (s₀, chartCoord K w n x₀ (s₀, γ (s₀, t₀)), ν (s₀, t₀))) := ⟨_, rfl⟩
  rw [← hφ₀] at hflat
  have hsq : 0 < φ₀.1 ^ 2 + φ₀.2 ^ 2 := by
    by_contra h
    have h1 : φ₀.1 ^ 2 + φ₀.2 ^ 2 = 0 := le_antisymm (not_lt.1 h) (by positivity)
    have h2 : φ₀.1 = 0 := by nlinarith [sq_nonneg φ₀.1, sq_nonneg φ₀.2]
    have h3 : φ₀.2 = 0 := by nlinarith [sq_nonneg φ₀.1, sq_nonneg φ₀.2]
    exact hflat (Prod.ext h2 h3)
  have hdpos : 0 < Real.sqrt (φ₀.1 ^ 2 + φ₀.2 ^ 2) := Real.sqrt_pos.2 hsq
  have hdsq : Real.sqrt (φ₀.1 ^ 2 + φ₀.2 ^ 2) ^ 2 = φ₀.1 ^ 2 + φ₀.2 ^ 2 := Real.sq_sqrt hsq.le
  obtain ⟨d, hddef⟩ : ∃ d, d = Real.sqrt (φ₀.1 ^ 2 + φ₀.2 ^ 2) := ⟨_, rfl⟩
  rw [← hddef] at hdpos hdsq
  have hv₀ : (φ₀.1 / d) ^ 2 + (φ₀.2 / d) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hdsq, div_self hsq.ne']
  have hpos₀ : 0 < φ₀.1 * (φ₀.1 / d) + φ₀.2 * (φ₀.2 / d) := by
    have e1 : φ₀.1 * (φ₀.1 / d) + φ₀.2 * (φ₀.2 / d) = (φ₀.1 ^ 2 + φ₀.2 ^ 2) / d := by ring
    rw [e1]
    exact div_pos hsq hdpos
  -- the neighbourhood of the crossing
  have hd' : det₂ (w (s₀, (chartCoord K w n x₀ (s₀, γ (s₀, t₀))).2.2))
      (n (s₀, (chartCoord K w n x₀ (s₀, γ (s₀, t₀))).2.2)) ≠ 0 := hd
  have hfrc : ContinuousAt (fun y : ℝ × ℝ =>
      chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y)) (s₀, t₀) :=
    (ContDiffAt.comp (f := fun y : ℝ × ℝ => (y.1, chartCoord K w n x₀ (y.1, γ y), ν y))
      (s₀, t₀) (contDiffAt_chartFrame hU hK hw hn hs₀ hd')
      (contDiffAt_fst.prodMk (hccD.prodMk hν))).continuousAt
  have hderc : ContinuousAt (fun y : ℝ × ℝ =>
      fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1)) (s₀, t₀) :=
    (hccD.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hφc : ContinuousAt (fun y : ℝ × ℝ =>
      (ChartDip.flat (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1))
        (chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y))).1 * (φ₀.1 / d) +
      (ChartDip.flat (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1))
        (chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y))).2 * (φ₀.2 / d))
      (s₀, t₀) := by
    have h := ContinuousAt.comp (f := fun y : ℝ × ℝ =>
      (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1),
        chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y)))
      (g := fun z : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => ChartDip.flat z.1 z.2)
      ChartDip.continuous_flat.continuousAt (hderc.prodMk hfrc)
    exact (h.fst.mul continuousAt_const).add (h.snd.mul continuousAt_const)
  have hev : ∀ᶠ y in 𝓝 (s₀, t₀), y.1 ∈ U ∧ y ∈ N₀ ∧ |(γ y).2.2 - (γ (s₀, t₀)).2.2| < ζ ∧
      DifferentiableAt ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y ∧
      0 < (ChartDip.flat (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1))
          (chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y))).1 * (φ₀.1 / d) +
        (ChartDip.flat (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1))
          (chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y))).2 * (φ₀.2 / d) := by
    have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s₀, t₀), y.1 ∈ U :=
      continuous_fst.continuousAt.eventually (hU.mem_nhds hs₀)
    have h3 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s₀, t₀), |(γ y).2.2 - (γ (s₀, t₀)).2.2| < ζ := by
      have hc : ContinuousAt (fun y : ℝ × ℝ => (γ y).2.2) (s₀, t₀) :=
        continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp hγ.continuousAt)
      have := hc.eventually (Metric.ball_mem_nhds _ hζ)
      filter_upwards [this] with y hy
      rwa [Real.dist_eq] at hy
    have h4 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s₀, t₀),
        DifferentiableAt ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y :=
      ((hccD.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
        hy.differentiableAt (by simp)
    have h5 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s₀, t₀),
        0 < (ChartDip.flat
            (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1))
            (chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y))).1 * (φ₀.1 / d) +
          (ChartDip.flat
            (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) y (0, 1))
            (chartFrame K w n x₀ (y.1, chartCoord K w n x₀ (y.1, γ y), ν y))).2 * (φ₀.2 / d) := by
      refine hφc.eventually (lt_mem_nhds ?_)
      show 0 < (ChartDip.flat
            (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) (0, 1))
            (chartFrame K w n x₀ (s₀, chartCoord K w n x₀ (s₀, γ (s₀, t₀)), ν (s₀, t₀)))).1 *
              (φ₀.1 / d) +
          (ChartDip.flat
            (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s₀, t₀) (0, 1))
            (chartFrame K w n x₀ (s₀, chartCoord K w n x₀ (s₀, γ (s₀, t₀)), ν (s₀, t₀)))).2 *
              (φ₀.2 / d)
      rw [← hTdef, ← hφ₀]
      exact hpos₀
    filter_upwards [h1, hN₀, h3, h4, h5] with y k1 k2 k3 k4 k5 using ⟨k1, k2, k3, k4, k5⟩
  obtain ⟨N, hNsub, hNopen, hNmem⟩ := eventually_nhds_iff.1 hev
  obtain ⟨c, C, L, η, r₀, hcmin, hc, hC, hL, hη, hr₀, hwin⟩ :=
    CrossingWindow.exists_window hFD hF0 hab hpq he hea hσ hσΔ (hNopen.mem_nhds hNmem) cmin
  refine ⟨e, σ, (φ₀.1 / d, φ₀.2 / d), c, C, L, η, r₀, he, hσ, hv₀, hcmin, hc, hC, hL, hη, hr₀, ?_⟩
  intro μ₀ r hμ hr hle w' γ' ν' hsqz hfam
  obtain ⟨h2C, hmono, hends, hside₁, hside₂⟩ := hwin (μ₀ * r) (mul_pos hμ hr) hle
  have hCr : 0 < C * (μ₀ * r) := mul_pos hC (mul_pos hμ hr)
  have hcr : 0 < c * (μ₀ * r) := mul_pos hc (mul_pos hμ hr)
  -- the coordinates in the charts with the shortened rows
  have pt : ∀ s t, (s, t) ∈ N → chartCoord K w' n x₀ (s, γ' (s, t)) =
      (x₀ + ((chartCoord K w n x₀ (s, γ (s, t))).1 - x₀) / μ₀,
        (chartCoord K w n x₀ (s, γ (s, t))).2) := by
    intro s t hy
    obtain ⟨k1, k2, k3, -, -⟩ := hNsub _ hy
    rw [(hfam _ k2).1]
    exact chartCoord_smul_row hμ.ne' (hsqz s k1 _ k3.le)
  have near : ∀ s t, (s, t) ∈ N → ∀ᶠ t' in 𝓝 t, (s, t') ∈ N := fun s t hst =>
    (hNopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hst
  have hwin_mem : ∀ t ∈ Icc (t₀ - C * (μ₀ * r)) (t₀ + C * (μ₀ * r)),
      t ∈ Icc (t₀ - η) (t₀ + η) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs₁ : s₀ - c * (μ₀ * r) ∈ Icc (s₀ - 2 * c * (μ₀ * r)) (s₀ + 2 * c * (μ₀ * r)) :=
    ⟨by linarith, by linarith⟩
  have hs₂ : s₀ + c * (μ₀ * r) ∈ Icc (s₀ - 2 * c * (μ₀ * r)) (s₀ + 2 * c * (μ₀ * r)) :=
    ⟨by linarith, by linarith⟩
  have ht₀ : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  refine ⟨h2C, fun s hs => ⟨(hNsub _ (hmono s hs t₀ ht₀).1).1, fun t ht => ?_, ?_, ?_,
    fun t ht => ?_⟩, fun t ht hX => ?_, fun t ht hX => ?_⟩
  · -- the prolonged window
    obtain ⟨hN, hder⟩ := hmono s hs t ht
    obtain ⟨k1, k2, k3, k4, k5⟩ := hNsub _ hN
    have hγ' := (hfam _ k2).1
    have hν' := (hfam _ k2).2
    have E : (fun t' => chartCoord K w' n x₀ (s, γ' (s, t'))) =ᶠ[𝓝 t] fun t' =>
        (x₀ + ((chartCoord K w n x₀ (s, γ (s, t'))).1 - x₀) / μ₀,
          (chartCoord K w n x₀ (s, γ (s, t'))).2) := by
      filter_upwards [near s t hN] with t' ht'
      exact pt s t' ht'
    have h1 : HasDerivAt (fun t' : ℝ => (s, t')) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have hcc : HasDerivAt (fun t' : ℝ => chartCoord K w n x₀ (s, γ (s, t')))
        (fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y)) (s, t) (0, 1)) t :=
      k4.hasFDerivAt.comp_hasDerivAt t h1
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = fderiv ℝ (fun y : ℝ × ℝ => chartCoord K w n x₀ (y.1, γ y))
      (s, t) (0, 1) := ⟨_, rfl⟩
    rw [← hτ] at hcc k5
    have hcc1 : HasDerivAt (fun t' : ℝ => (chartCoord K w n x₀ (s, γ (s, t'))).1) τ.1 t := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
        (p := chartCoord K w n x₀ (s, γ (s, t)))).comp_hasDerivAt t hcc
      exact h
    have hcc2 : HasDerivAt (fun t' : ℝ => (chartCoord K w n x₀ (s, γ (s, t'))).2) τ.2 t := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
        (p := chartCoord K w n x₀ (s, γ (s, t)))).comp_hasDerivAt t hcc
      exact h
    have hx : HasDerivAt
        (fun t' : ℝ => x₀ + ((chartCoord K w n x₀ (s, γ (s, t'))).1 - x₀) / μ₀) (τ.1 / μ₀) t :=
      ((hcc1.sub_const x₀).div_const μ₀).const_add x₀
    have hD : HasDerivAt (fun t' : ℝ => chartCoord K w' n x₀ (s, γ' (s, t')))
        (τ.1 / μ₀, τ.2) t := (hx.prodMk hcc2).congr_of_eventuallyEq E
    have hD1 : HasDerivAt (fun t' : ℝ => (chartCoord K w' n x₀ (s, γ' (s, t'))).1)
        (τ.1 / μ₀) t := by
      refine hx.congr_of_eventuallyEq ?_
      filter_upwards [E] with t' ht'
      rw [ht']
    refine ⟨k2, ?_, ?_, ?_⟩
    · rw [hγ']
      exact k3.le
    · rw [hD1.deriv]
      have hF1 : deriv (fun t' : ℝ => (chartCoord K w n x₀ (s, γ (s, t'))).1 - x₀) t = τ.1 :=
        (hcc1.sub_const x₀).deriv
      have hder' : 0 < e * τ.1 := by
        rw [← hF1]
        exact hder
      rw [← mul_div_assoc]
      exact div_pos hder' hμ
    · rw [hD.deriv, pt s t hN, hν']
      have hw1 : w' (s, (chartCoord K w n x₀ (s, γ (s, t))).2.2) =
          μ₀ • w (s, (chartCoord K w n x₀ (s, γ (s, t))).2.2) := hsqz s k1 _ k3.le
      have hw2 : fderiv ℝ w' (s, (chartCoord K w n x₀ (s, γ (s, t))).2.2) (0, 1) =
          μ₀ • fderiv ℝ w (s, (chartCoord K w n x₀ (s, γ (s, t))).2.2) (0, 1) := by
        have hopen : IsOpen (U ×ˢ {z' : ℝ | |z' - (γ (s₀, t₀)).2.2| < ζ}) :=
          hU.prod (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
            continuous_const)
        have hev : w' =ᶠ[𝓝 (s, (γ (s, t)).2.2)] fun y => μ₀ • w y := by
          filter_upwards [hopen.mem_nhds ⟨k1, k3⟩] with y hy
          exact hsqz y.1 hy.1 y.2 (le_of_lt hy.2)
        have hmem : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, (γ (s, t)).2.2) :=
          (hU.prod isOpen_univ).mem_nhds ⟨k1, mem_univ _⟩
        have hdiff : DifferentiableAt ℝ w (s, (γ (s, t)).2.2) :=
          (hw.contDiffAt hmem).differentiableAt (by simp)
        show fderiv ℝ w' (s, (γ (s, t)).2.2) (0, 1) = μ₀ • fderiv ℝ w (s, (γ (s, t)).2.2) (0, 1)
        rw [hev.fderiv_eq, fderiv_fun_const_smul hdiff]
        rfl
      rw [chartFrame_smul_row (ν (s, t)) hμ.ne' hw1 hw2, ChartDip.flat_div]
      have hμ2 : 0 < μ₀ ^ 2 := by positivity
      have k5' := div_pos k5 hμ2
      dsimp only at k5' ⊢
      have e1 : ∀ A B a b m : ℝ, A / m * a + B / m * b = (A * a + B * b) / m := fun A B a b m => by
        ring
      rw [e1]
      exact k5'
  · -- the lower end of the window
    have ht₁ : t₀ - C * (μ₀ * r) ∈ Icc (t₀ - η) (t₀ + η) := hwin_mem _ ⟨le_rfl, by linarith⟩
    rw [pt s _ (hmono s hs _ ht₁).1]
    have h := (hends s hs).1
    dsimp only at h ⊢
    have e1 : ∀ X : ℝ, e * (x₀ - (x₀ + (X - x₀) / μ₀)) = e * -(X - x₀) / μ₀ := fun X => by ring
    rw [e1, le_div_iff₀ hμ]
    linarith
  · -- the upper end of the window
    have ht₂ : t₀ + C * (μ₀ * r) ∈ Icc (t₀ - η) (t₀ + η) := hwin_mem _ ⟨by linarith, le_rfl⟩
    rw [pt s _ (hmono s hs _ ht₂).1]
    have h := (hends s hs).2.1
    dsimp only at h ⊢
    have e1 : ∀ X : ℝ, e * (x₀ + (X - x₀) / μ₀ - x₀) = e * (X - x₀) / μ₀ := fun X => by ring
    rw [e1, le_div_iff₀ hμ]
    linarith
  · -- the depth on the window
    rw [pt s t (hmono s hs t (hwin_mem t ht)).1]
    exact (hends s hs).2.2 t ht
  · -- the side at the time `s₀ - c μ₀ r`
    rw [pt _ t (hmono _ hs₁ t (hwin_mem t ht)).1] at hX ⊢
    dsimp only at hX ⊢
    rw [add_sub_cancel_left, abs_div, abs_of_pos hμ, div_le_iff₀ hμ] at hX
    refine hside₁ t ht ?_
    dsimp only
    linarith
  · -- the side at the time `s₀ + c μ₀ r`
    rw [pt _ t (hmono _ hs₂ t (hwin_mem t ht)).1] at hX ⊢
    dsimp only at hX ⊢
    rw [add_sub_cancel_left, abs_div, abs_of_pos hμ, div_le_iff₀ hμ] at hX
    refine hside₂ t ht ?_
    dsimp only
    linarith

end RibbonGraphB

end

/-
Squared heights and flat fibre charts of a fibred three-manifold over a surface.
-/
import Canon.Lemmas.Skein.SignedHeight.BaseSign
import Canon.Lemmas.Skein.SignedHeight.Transition

/-!
# Squared heights and flat fibre charts

Let `p : M → F` be a map from an oriented three-manifold to a surface, fibred by fibre charts
(`Skein.Fibred.IsFibreChart`).  The heights of two fibre charts over the same chart of the
surface differ by an arbitrary fibrewise diffeomorphism of the line, so that a fibre chart does
not give a height which makes sense over a larger part of the surface.  This file names the
structure which does: a function `Q : M → ℝ`, the *squared height* over an open part `W` of the
surface, together with the fibre charts in which `Q` is the square of the third coordinate, the
*flat* charts.  Over a chart of the surface the height `±√Q` of a flat chart is determined up to
the sign; on a nonorientable surface there is no global choice of the sign, and `Q` is what
remains.

## Main definitions

* `Skein.SignedHeight.IsFlatChart J o p Q e ψ`: `(e, ψ)` is a fibre chart over a smooth chart
  `e` of the surface in which `Q` is the square of the height.
* `Skein.SignedHeight.IsSqHeight J o p W Q`: `Q` is a squared height over the open set `W` of
  the surface: every smooth chart of `W` onto the plane is the base of a flat chart, and such
  charts exist around every point of `W`.

## Main results

* `Skein.SignedHeight.IsFlatChart.height_eq`, `fibreInv_apply_two`, `fibreInv_eq`: the change of
  two flat charts is `(v, z) ↦ (τ v, ± z)`, the sign being the sign of the Jacobian determinant
  of the change `τ` of the base charts (`Skein.SignedHeight.baseSign`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SignedHeight

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]

/-- The pair `(e, ψ)` is a **flat chart** of the function `Q` on the three-manifold `M`: a fibre
chart of `p : M → F` over a chart `e` of the surface which is smooth with smooth inverse, in
which `Q` is the square of the third coordinate. -/
structure IsFlatChart (J : ModelWithCorners ℝ E' H') (o : Manifold.Orientation I M) (p : M → F)
    (Q : M → ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The chart is a fibre chart. -/
  isFibreChart : IsFibreChart o p e ψ
  /-- The chart of the surface is smooth. -/
  contMDiffOn : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source
  /-- The inverse of the chart of the surface is smooth. -/
  contMDiff_symm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm
  /-- In the chart the function is the square of the height. -/
  sq : ∀ q, Q (ψ q) = q 2 ^ 2

/-- The function `Q` on the three-manifold `M` is a **squared height** over the open subset `W`
of the surface `F`: around every point of `W` there is a flat chart of `Q` whose base lies in
`W`, and every smooth chart of a part of `W` onto the plane is the base of a flat chart of
`Q`. -/
structure IsSqHeight (J : ModelWithCorners ℝ E' H') (o : Manifold.Orientation I M) (p : M → F)
    (W : Set F) (Q : M → ℝ) : Prop where
  /-- The part of the surface is open. -/
  isOpen : IsOpen W
  /-- There are flat charts around every point. -/
  exists_chart_at : ∀ y ∈ W, ∃ e ψ, IsFlatChart J o p Q e ψ ∧ y ∈ e.source ∧ e.source ⊆ W
  /-- Every smooth chart onto the plane is the base of a flat chart. -/
  exists_chart : ∀ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
    ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source →
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target → e.target = univ →
    e.source ⊆ W → ∃ ψ, IsFlatChart J o p Q e ψ

variable {o : Manifold.Orientation I M} {p : M → F} {Q : M → ℝ}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The base of a flat chart is a smooth chart of the surface. -/
theorem IsFlatChart.isSmoothChart (h : IsFlatChart J o p Q e ψ) : IsSmoothChart J e :=
  ⟨h.contMDiffOn, h.contMDiff_symm.contMDiffOn⟩

/-! ### The change of flat charts -/

/-- An interior point of `M` over the domain of the base chart of a fibre chart is the point of
the chart over the image of its shadow at its height. -/
theorem eq_apply_of_isFibreChart (h : IsFibreChart o p e ψ) {x : M} (hx : I.IsInteriorPoint x)
    (hxe : p x ∈ e.source) :
    x = ψ (planeLift (e (p x)) + heightLift (fibreInv ψ x 2)) := by
  have hr : x ∈ range ψ := h.mem_range x hx hxe
  have h1 := planeLift_shadowL_add_heightLift (fibreInv ψ x)
  rw [← h.chart_proj_fibreInv hr] at h1
  rw [h1, h.apply_fibreInv hr]

namespace IsFlatChart

/-- **The heights of two flat charts differ by the sign of the change of base charts.**  Along
the fibre of a flat chart `(e, ψ)` over the point `v`, the height of a second flat chart
`(e', ψ')` is the height of the first times the sign of the change of charts from `e` to
`e'`. -/
theorem height_eq (h : IsFlatChart J o p Q e ψ) (h' : IsFlatChart J o p Q e' ψ')
    {v : EuclideanSpace ℝ (Fin 2)} (hv : e.symm v ∈ e'.source) (z : ℝ) :
    fibreInv ψ' (ψ (planeLift v + heightLift z)) 2 = baseSign e e' (e.symm v) * z := by
  set T : ℝ → ℝ := fun w => fibreInv ψ' (ψ (planeLift v + heightLift w)) 2 with hT
  have hsq : ∀ w, T w ^ 2 = w ^ 2 := by
    intro w
    have hr : ψ (planeLift v + heightLift w) ∈ range ψ' :=
      h'.isFibreChart.mem_range _ (h.isFibreChart.isInteriorPoint _)
        (by rw [h.isFibreChart.proj, shadow_planeLift_add_heightLift]; exact hv)
    have h1 := h'.sq (fibreInv ψ' (ψ (planeLift v + heightLift w)))
    rw [h'.isFibreChart.apply_fibreInv hr, h.sq, planeLift_add_heightLift_apply_two] at h1
    exact h1.symm
  obtain ⟨c, hc, hpos⟩ :=
    exists_hasDerivAt_transition_line h.isFibreChart h'.isFibreChart hv z
  have hTc : T z * c = z := by
    have h1 : HasDerivAt (fun w => T w * T w) (c * T z + T z * c) z := hc.mul hc
    have h2 : (fun w => T w * T w) = fun w : ℝ => w * w := by
      funext w
      have := hsq w
      nlinarith
    rw [h2] at h1
    have h3 : HasDerivAt (fun w : ℝ => w * w) (1 * z + z * 1) z :=
      (hasDerivAt_id z).mul (hasDerivAt_id z)
    have h4 := h1.unique h3
    linarith
  have hev : e (e.symm v) = v := e.right_inv (by rw [h.isFibreChart.target_eq]; trivial)
  show T z = baseSign e e' (e.symm v) * z
  rw [baseSign, hev]
  set d : ℝ := (fderiv ℝ (fun v => e' (e.symm v)) v).det with hd
  by_cases hz : z = 0
  · have h0 : T z = 0 := by
      have := hsq z
      rw [hz] at this
      rw [hz]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (by simpa using this)
    rw [h0, hz, mul_zero]
  have hc1 : c ^ 2 = 1 := by
    have h1 : (T z * c) ^ 2 = z ^ 2 := by rw [hTc]
    rw [mul_pow, hsq z] at h1
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    field_simp at h1
    linarith
  rcases lt_trichotomy d 0 with hneg | hzero | hpos'
  · have hcneg : c < 0 := by nlinarith
    have hcm : c = -1 := by nlinarith
    rw [Real.sign_of_neg hneg]
    rw [hcm] at hTc
    linarith
  · rw [hzero, zero_mul] at hpos
    exact absurd hpos (lt_irrefl 0)
  · have hcpos : 0 < c := by nlinarith
    have hcp : c = 1 := by nlinarith
    rw [Real.sign_of_pos hpos']
    rw [hcp] at hTc
    linarith

/-- The height in a flat chart of an interior point of `M` over the domains of two flat charts
is its height in the other chart times the sign of the change of base charts. -/
theorem fibreInv_apply_two (h : IsFlatChart J o p Q e ψ) (h' : IsFlatChart J o p Q e' ψ')
    {x : M} (hx : I.IsInteriorPoint x) (hxe : p x ∈ e.source) (hxe' : p x ∈ e'.source) :
    fibreInv ψ' x 2 = baseSign e e' (p x) * fibreInv ψ x 2 := by
  have h1 := eq_apply_of_isFibreChart h.isFibreChart hx hxe
  have h2 : e.symm (e (p x)) = p x := e.left_inv hxe
  have h3 := h.height_eq h' (v := e (p x)) (by rw [h2]; exact hxe') (fibreInv ψ x 2)
  rw [← h1, h2] at h3
  exact h3

/-- **The change of flat charts.**  An interior point of `M` over the domains of two flat
charts, read in the second chart, lies over the image of its shadow at its height in the first
chart times the sign of the change of base charts: the change of flat charts is
`(v, z) ↦ (τ v, ± z)`. -/
theorem fibreInv_eq (h : IsFlatChart J o p Q e ψ) (h' : IsFlatChart J o p Q e' ψ')
    {x : M} (hx : I.IsInteriorPoint x) (hxe : p x ∈ e.source) (hxe' : p x ∈ e'.source) :
    fibreInv ψ' x =
      planeLift (e' (p x)) + heightLift (baseSign e e' (p x) * fibreInv ψ x 2) := by
  have hr : x ∈ range ψ' := h'.isFibreChart.mem_range x hx hxe'
  rw [← h.fibreInv_apply_two h' hx hxe hxe', h'.isFibreChart.chart_proj_fibreInv hr]
  exact (planeLift_shadowL_add_heightLift _).symm

end IsFlatChart

end Skein.SignedHeight

/-
Link diagrams on a surface: graph pictures in affine coordinates of the plane chart.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPicture

/-!
# Graph pictures in affine coordinates

A graph picture of a link diagram in a window of a plane chart `e` is again a graph picture in
every smaller window of the chart `e` followed by an affine map
`(x, y) ↦ (α (x - x₀), β (y - y₀))` of the plane, with `α`, `β` nonzero, as long as the smaller
window contains the graphs over its range.  For `β < 0` the new chart turns the picture upside
down.

## Main definitions

* `Skein.SurfaceDiagram.planeAffine α β x₀ y₀`: the affine map
  `(x, y) ↦ (α (x - x₀), β (y - y₀))` of the plane, as a homeomorphism.

## Main results

* `Skein.SurfaceDiagram.IsGraphPicture.transAffine`: a graph picture in the affine coordinates.
* `Skein.SurfaceDiagram.AgreeOff.transAffine`: diagrams which agree outside a window of the chart
  agree outside every window of the affine coordinates whose preimage contains it.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-! ### The affine map -/

/-- The affine map of the plane, as a map, is smooth. -/
theorem contDiff_planeAffine_toFun (α β x₀ y₀ : ℝ) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[α * (z 0 - x₀), β * (z 1 - y₀)] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_const.mul ((contDiff_plane_apply 0).sub contDiff_const)
  · simpa using contDiff_const.mul ((contDiff_plane_apply 1).sub contDiff_const)

/-- The inverse of the affine map of the plane, as a map, is smooth. -/
theorem contDiff_planeAffine_invFun (α β x₀ y₀ : ℝ) :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[x₀ + w 0 / α, y₀ + w 1 / β] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_const.add ((contDiff_plane_apply 0).div_const α)
  · simpa using contDiff_const.add ((contDiff_plane_apply 1).div_const β)

/-- The affine map `(x, y) ↦ (α (x - x₀), β (y - y₀))` of the plane, for nonzero `α` and `β`,
as a homeomorphism. -/
def planeAffine (α β x₀ y₀ : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[α * (z 0 - x₀), β * (z 1 - y₀)]
  invFun w := !₂[x₀ + w 0 / α, y₀ + w 1 / β]
  left_inv z := by
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
      ring
  right_inv w := by
    ext i
    fin_cases i
    · simp
      field_simp
    · simp
      field_simp
  continuous_toFun := (contDiff_planeAffine_toFun α β x₀ y₀).continuous
  continuous_invFun := (contDiff_planeAffine_invFun α β x₀ y₀).continuous

section Affine

variable {α β x₀ y₀ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)

/-- The affine map of the plane at a point. -/
theorem planeAffine_apply (z : EuclideanSpace ℝ (Fin 2)) :
    planeAffine α β x₀ y₀ hα hβ z = !₂[α * (z 0 - x₀), β * (z 1 - y₀)] :=
  rfl

/-- The inverse of the affine map of the plane at a point. -/
theorem planeAffine_symm_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (planeAffine α β x₀ y₀ hα hβ).symm w = !₂[x₀ + w 0 / α, y₀ + w 1 / β] :=
  rfl

/-- The affine map of the plane is smooth. -/
theorem contDiff_planeAffine : ContDiff ℝ ∞ (planeAffine α β x₀ y₀ hα hβ) :=
  contDiff_planeAffine_toFun α β x₀ y₀

/-- The inverse of the affine map of the plane is smooth. -/
theorem contDiff_planeAffine_symm : ContDiff ℝ ∞ (planeAffine α β x₀ y₀ hα hβ).symm :=
  contDiff_planeAffine_invFun α β x₀ y₀

end Affine

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} {α β x₀ y₀ : ℝ}

/-- Smooth plane coordinates followed by an affine map of the plane are smooth plane
coordinates. -/
theorem IsSmoothChart.transAffine (he : IsSmoothChart (𝓡 2) e) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsSmoothChart (𝓡 2) (e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ)) :=
  he.transHomeomorph _ (contDiff_planeAffine hα hβ) (contDiff_planeAffine_symm hα hβ)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The first affine coordinate of a point. -/
theorem transAffine_apply_zero (hα : α ≠ 0) (hβ : β ≠ 0) (q : F) :
    e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ) q 0 = α * (e q 0 - x₀) := by
  show (planeAffine α β x₀ y₀ hα hβ (e q)) 0 = _
  simp [planeAffine_apply]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The second affine coordinate of a point. -/
theorem transAffine_apply_one (hα : α ≠ 0) (hβ : β ≠ 0) (q : F) :
    e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ) q 1 = β * (e q 1 - y₀) := by
  show (planeAffine α β x₀ y₀ hα hβ (e q)) 1 = _
  simp [planeAffine_apply]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The point of the surface with given affine coordinates. -/
theorem transAffine_symm_apply (hα : α ≠ 0) (hβ : β ≠ 0) (u v : ℝ) :
    (e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ)).symm !₂[u, v] =
      e.symm !₂[x₀ + u / α, y₀ + v / β] := by
  show e.symm ((planeAffine α β x₀ y₀ hα hβ).symm !₂[u, v]) = _
  rw [planeAffine_symm_apply]
  simp

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A window of the affine coordinates whose preimage lies in the image of the chart lies in the
image of the affine coordinates. -/
theorem window_subset_target_transAffine (hα : α ≠ 0) (hβ : β ≠ 0) {ρ₁ ρ₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    (hx : ∀ u, |u| ≤ ρ₁ → |x₀ + u / α - z₀ 0| ≤ r₁)
    (hy : ∀ v, |v| ≤ ρ₂ → |y₀ + v / β - z₀ 1| ≤ r₂) :
    {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ ρ₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ ρ₂} ⊆
      (e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ)).target := by
  intro z hz
  rw [OpenPartialHomeomorph.transHomeomorph_target]
  refine hW ?_
  obtain ⟨h1, h2⟩ := hz
  simp only [PiLp.zero_apply, sub_zero] at h1 h2
  rw [planeAffine_symm_apply]
  show |_ - z₀ 0| ≤ r₁ ∧ |_ - z₀ 1| ≤ r₂
  simpa using ⟨hx _ h1, hy _ h2⟩

/-- **A graph picture in affine coordinates.**  Let `D` be a graph picture of the graphs `f i`
in a window of the chart `e`.  In the chart `e` followed by the affine map
`(x, y) ↦ (u, v) = (α (x - x₀), β (y - y₀))`, and in a window `|u| ≤ ρ₁`, `|v| ≤ ρ₂` whose
preimage lies in the window of `e` and which contains the graphs over its range, `D` is the
graph picture of the functions `u ↦ β (f i (x₀ + u / α) - y₀)`, with the signs
`u ↦ δ i j (x₀ + u / α)`. -/
theorem IsGraphPicture.transAffine [IsManifold (𝓡∂ 2) ∞ F]
    {n : ℕ} {f : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ}
    {D : SurfaceDiagram B} (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hα : α ≠ 0) (hβ : β ≠ 0)
    {ρ₁ ρ₂ : ℝ} (hx : ∀ u, |u| ≤ ρ₁ → |x₀ + u / α - z₀ 0| ≤ r₁)
    (hx' : ∀ u, |u| < ρ₁ → |x₀ + u / α - z₀ 0| < r₁)
    (hy : ∀ v, |v| ≤ ρ₂ → |y₀ + v / β - z₀ 1| ≤ r₂)
    (hgr : ∀ i u, |u| ≤ ρ₁ → |β * (f i (x₀ + u / α) - y₀)| < ρ₂) :
    IsGraphPicture (e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ)) 0 ρ₁ ρ₂
      (fun i u => β * (f i (x₀ + u / α) - y₀)) (fun i j u => δ i j (x₀ + u / α)) D := by
  have hxe : ∀ q : F, x₀ + α * (e q 0 - x₀) / α = e q 0 := fun q => by
    field_simp
    ring
  have hye : ∀ q : F, y₀ + β * (e q 1 - y₀) / β = e q 1 := fun q => by
    field_simp
    ring
  refine ⟨fun i => ?_, fun i u hu => ?_, fun q hq h1 h2 => ?_, fun i j hij u hu hfu => ?_⟩
  · exact contDiff_const.mul (((hD.contDiff i).comp
      (contDiff_const.add (contDiff_id.div_const α))).sub contDiff_const)
  · simp only [PiLp.zero_apply, sub_zero] at hu ⊢
    exact hgr i u hu
  · rw [OpenPartialHomeomorph.transHomeomorph_source] at hq
    simp only [PiLp.zero_apply, sub_zero, transAffine_apply_zero, transAffine_apply_one]
      at h1 h2 ⊢
    have h1' := hx _ h1
    have h2' := hy _ h2
    rw [hxe] at h1'
    rw [hye] at h2'
    rw [hD.mem_iff q hq h1' h2']
    refine exists_congr fun i => ?_
    rw [hxe]
    constructor
    · intro h
      rw [h]
    · intro h
      have := mul_left_cancel₀ hβ h
      linarith
  · simp only [PiLp.zero_apply, sub_zero] at hu
    have hfx : f i (x₀ + u / α) = f j (x₀ + u / α) := by
      have := mul_left_cancel₀ hβ hfu
      linarith
    have hm := hD.mark_eq i j hij (x₀ + u / α) (hx' u hu) hfx
    have hpt : (e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ)).symm
        !₂[u, β * (f i (x₀ + u / α) - y₀)] = e.symm !₂[x₀ + u / α, f i (x₀ + u / α)] := by
      have hy0 : y₀ + β * (f i (x₀ + u / α) - y₀) / β = f i (x₀ + u / α) := by
        field_simp
        ring
      rw [transAffine_symm_apply, hy0]
    have hset : (fun q => 0 < δ i j (x₀ + u / α) *
          ((e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ) q 1 -
              β * (f i (x₀ + e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ) q 0 / α) - y₀)) *
            (e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ) q 1 -
              β * (f j (x₀ + e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ) q 0 / α) - y₀))) :
          F → Prop) =
        fun q => 0 < δ i j (x₀ + u / α) *
          ((e q 1 - f i (e q 0)) * (e q 1 - f j (e q 0))) := by
      funext q
      rw [transAffine_apply_zero, transAffine_apply_one, hxe]
      have hβ2 : 0 < β ^ 2 := by positivity
      have e1 : δ i j (x₀ + u / α) * ((β * (e q 1 - y₀) - β * (f i (e q 0) - y₀)) *
          (β * (e q 1 - y₀) - β * (f j (e q 0) - y₀))) =
          β ^ 2 * (δ i j (x₀ + u / α) * ((e q 1 - f i (e q 0)) * (e q 1 - f j (e q 0)))) := by
        ring
      rw [e1]
      exact propext (mul_pos_iff_of_pos_left hβ2)
    rw [hset, hpt]
    exact hm

/-- Diagrams which agree outside a window of the chart agree outside every window of the affine
coordinates whose preimage contains it. -/
theorem AgreeOff.transAffine [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (hα : α ≠ 0) (hβ : β ≠ 0) {ρ₁ ρ₂ : ℝ}
    (h : AgreeOff e z₀ r₁ r₂ D D')
    (hsub : ∀ x y, |x - z₀ 0| < r₁ → |y - z₀ 1| < r₂ →
      |α * (x - x₀)| < ρ₁ ∧ |β * (y - y₀)| < ρ₂) :
    AgreeOff (e.transHomeomorph (planeAffine α β x₀ y₀ hα hβ)) 0 ρ₁ ρ₂ D D' := by
  intro q hq
  refine h q fun hqs hq' => hq hqs ?_
  simp only [PiLp.zero_apply, sub_zero, transAffine_apply_zero, transAffine_apply_one]
  exact hsub _ _ hq'.1 hq'.2

end SurfaceDiagram

end Skein

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandShadow
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam
import Canon.Lemmas.QuantumTrace.Unique.DiagramSplice

/-!
# Angle bands in the chart of a window

The band over a curve of barycentric coordinates whose transversal makes a prescribed angle
with the vertical (`Skein.angleBand`) is read here in the chart of a window of the curve
(`Skein.IsWindowChart`).

## Main statements

* `Skein.angleShadow_mem_idealTriangle_of_pos`: the shadow of an angle band over a point of the
  open triangle stays in the open triangle.
* `Skein.IsWindowChart.hasDerivAt_chart_angleBand`: the velocity, in the chart of a window, of
  a transversal of an angle band.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- The shadow of an angle band over a point of the open triangle stays in the ideal triangle,
with positive coordinates: every coordinate is at least three quarters of the coordinate of the
point of the curve. -/
theorem angleShadow_mem_idealTriangle_of_pos {y : ℝ → Fin 3 → ℝ} (φ : ℝ → ℝ) {τ : ℝ}
    (hpos : ∀ i, 0 < y τ i) (hsum : y τ 0 + y τ 1 + y τ 2 = 1) (s : ℝ) :
    angleShadow y φ (τ, s) ∈ Surface.idealTriangle ∧ ∀ i, 0 < angleShadow y φ (τ, s) i := by
  have hy : y (τ, s).1 ∈ Surface.idealTriangle := mem_idealTriangle_of_pos hsum hpos
  refine ⟨angleShadow_mem_idealTriangle φ hy, fun i => ?_⟩
  have h := (abs_le.1 (abs_angleShadow_sub_le φ hy i)).1
  have hi : 0 < y (τ, s).1 i := hpos i
  linarith

/-- **The transversal of an angle band in the chart of a window.**  Let `ψ` be, on the cylinder
over the rectangle `[-3, 3] × [-2, 2]`, the chart `(u, v, z) ↦ (face point κ (u, v), z)` of a
window of the curve `k₀` of a diagram, and let `q` be a curve of the space through the point
`(u₀, 0, z₀)` which `ψ` maps, for small `t`, to the transversal `t ↦ angleBand … (s₀ + ℓ u₀, t)`
of the band over the curve `k₀` with the angles `φ`.  Then the third coordinate of the velocity
`J` of `q` is the cosine of the angle, and its first two coordinates are the coordinates, in
the frame of the two partial derivatives of `κ`, of the velocity of the shadow of the
transversal. -/
theorem IsWindowChart.hasDerivAt_chart_angleBand
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}
    (hκ : IsWindowChart y x κ k₀ s₀ ℓ) {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z))
    (η φ : ℝ → ℝ) {u₀ z₀ : ℝ} (hu₀ : u₀ ∈ Ioo (-3 : ℝ) 3)
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {J : EuclideanSpace ℝ (Fin 3)}
    (hq : HasDerivAt q J 0) (hq0 : q 0 = !₂[u₀, 0, z₀])
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (q t) =
      angleBand lam (diagramFace g f k₀) (diagramCurve y x k₀) η φ (s₀ + ℓ * u₀, t)) :
    J 2 = Real.cos (φ (s₀ + ℓ * u₀)) ∧
      J 0 • fderiv ℝ κ (u₀, 0) (1, 0) + J 1 • fderiv ℝ κ (u₀, 0) (0, 1) =
        (Real.sin (φ (s₀ + ℓ * u₀)) *
          (diagramCurve y x k₀ (s₀ + ℓ * u₀) 0 * diagramCurve y x k₀ (s₀ + ℓ * u₀) 1 *
            diagramCurve y x k₀ (s₀ + ℓ * u₀) 2) /
          (4 * (1 + ∑ i, deriv (diagramCurve y x k₀) (s₀ + ℓ * u₀) i ^ 2))) •
            baryTurn (deriv (diagramCurve y x k₀) (s₀ + ℓ * u₀)) := by
  set γ : ℝ → Fin 3 → ℝ := diagramCurve y x k₀ with hγ
  set τ : ℝ := s₀ + ℓ * u₀ with hτ
  have hu₀4 : u₀ ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
  have h03 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  -- the point of the curve under the window
  have haxis : κ (u₀, 0) = γ τ := hκ.axis u₀ hu₀4
  have hγpos : ∀ i, 0 < γ τ i := fun i => haxis ▸ hκ.pos u₀ hu₀4 0 h03 i
  have hγsum : γ τ 0 + γ τ 1 + γ τ 2 = 1 := haxis ▸ hκ.sum_eq u₀ hu₀4 0 h03
  -- the coordinates of the curve `q`
  have hcoord : ∀ i : Fin 3, HasDerivAt (fun t => q t i) (J i) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hq
  have hq00 : q 0 0 = u₀ := by rw [hq0]; rfl
  have hq01 : q 0 1 = 0 := by rw [hq0]; rfl
  have hev0 : ∀ᶠ t in 𝓝 (0 : ℝ), q t 0 ∈ Ioo (-3 : ℝ) 3 := by
    have hmem : Ioo (-3 : ℝ) 3 ∈ 𝓝 (q 0 0) := by
      rw [hq00]
      exact Ioo_mem_nhds hu₀.1 hu₀.2
    exact (hcoord 0).continuousAt.eventually_mem hmem
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), q t 1 ∈ Ioo (-2 : ℝ) 2 := by
    have hmem : Ioo (-2 : ℝ) 2 ∈ 𝓝 (q 0 1) := by
      rw [hq01]
      exact Ioo_mem_nhds (by norm_num) (by norm_num)
    exact (hcoord 1).continuousAt.eventually_mem hmem
  -- heights and shadows agree for small `t`
  have hboth : ∀ᶠ t in 𝓝 (0 : ℝ), q t 2 = η τ + t * Real.cos (φ τ) ∧
      κ (q t 0, q t 1) = angleShadow γ φ (τ, t) := by
    filter_upwards [hev, hev0, hev1] with t ht h0 h1
    have hqt : q t = !₂[q t 0, q t 1, q t 2] := by
      ext i
      fin_cases i <;> rfl
    have h0' : q t 0 ∈ Icc (-3 : ℝ) 3 := ⟨h0.1.le, h0.2.le⟩
    have h1' : q t 1 ∈ Icc (-2 : ℝ) 2 := ⟨h1.1.le, h1.2.le⟩
    rw [hqt, hψκ _ h0' _ h1'] at ht
    have ht' : (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (q t 0, q t 1)) 0, q t 2) =
        (lam.arcCurve (diagramFace g f k₀) (fun _ => angleShadow γ φ (τ, t)) 0,
          η τ + t * Real.cos (φ τ)) := ht
    obtain ⟨hpt, hht⟩ := Prod.ext_iff.1 ht'
    refine ⟨hht, ?_⟩
    have hm : (fun _ : ℝ => κ (q t 0, q t 1)) 0 ∈ Surface.idealTriangle :=
      mem_idealTriangle_of_pos
        (hκ.sum_eq _ ⟨by linarith [h0.1], by linarith [h0.2]⟩ _
          ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        (hκ.pos _ ⟨by linarith [h0.1], by linarith [h0.2]⟩ _
          ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    have hm' : (fun _ : ℝ => angleShadow γ φ (τ, t)) 0 ∈ Surface.idealTriangle :=
      (angleShadow_mem_idealTriangle_of_pos φ hγpos hγsum t).1
    exact ((lam.arcCurve_eq_arcCurve_iff_of_injective hside hm hm').1 hpt).2
  refine ⟨?_, ?_⟩
  · -- the heights
    have h1 : HasDerivAt (fun t : ℝ => η τ + t * Real.cos (φ τ)) (Real.cos (φ τ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos (φ τ))).const_add (η τ)
    have h2 : HasDerivAt (fun t : ℝ => η τ + t * Real.cos (φ τ)) (J 2) 0 :=
      (hcoord 2).congr_of_eventuallyEq (hboth.mono fun t ht => ht.1.symm)
    exact h2.unique h1
  · -- the shadows
    have hκd : HasFDerivAt κ (fderiv ℝ κ (u₀, 0)) (q 0 0, q 0 1) := by
      rw [hq00, hq01]
      exact (hκ.contDiff.differentiable (by simp) _).hasFDerivAt
    have h1 : HasDerivAt (fun t => κ (q t 0, q t 1)) (fderiv ℝ κ (u₀, 0) (J 0, J 1)) 0 :=
      hκd.comp_hasDerivAt (0 : ℝ) ((hcoord 0).prodMk (hcoord 1))
    have hclamp : HasDerivAt KRel.bandClamp 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq KRel.bandClamp_eventuallyEq
    have h2 : HasDerivAt (fun t => angleShadow γ φ (τ, t))
        ((1 * Real.sin (φ τ) * (γ τ 0 * γ τ 1 * γ τ 2) /
          (4 * (1 + ∑ i, deriv γ τ i ^ 2))) • baryTurn (deriv γ τ)) 0 :=
      ((((hclamp.mul_const (Real.sin (φ τ))).mul_const (γ τ 0 * γ τ 1 * γ τ 2)).div_const
        (4 * (1 + ∑ i, deriv γ τ i ^ 2))).smul_const (baryTurn (deriv γ τ))).const_add (γ τ)
    have h3 : HasDerivAt (fun t => angleShadow γ φ (τ, t)) (fderiv ℝ κ (u₀, 0) (J 0, J 1)) 0 :=
      h1.congr_of_eventuallyEq (hboth.mono fun t ht => ht.2.symm)
    have h4 := h3.unique h2
    have h5 : ((J 0, J 1) : ℝ × ℝ) = J 0 • ((1, 0) : ℝ × ℝ) + J 1 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [← map_smul, ← map_smul, ← map_add, ← h5, h4, one_mul]

end Skein

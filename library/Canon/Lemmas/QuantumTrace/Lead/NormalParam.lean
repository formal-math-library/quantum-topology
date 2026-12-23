/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Skein.TangleLift
import Canon.Skein.VerticalBand
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs

/-!
# Normal curve systems read in the faces: the vocabulary

The leading term of the quantum trace of a multicurve in normal position is computed on the
pieces of the multicurve in the faces of the triangulation.  This file fixes how the pieces are
given: as regular arcs of the model triangle, and as the stated tangles of the vertical bands
over them.

## Main definitions

* `Skein.IsPlusArcFamily T α η r`: the stated tangle `T` is the family of vertical bands of
  half-width `r` over the pairwise disjoint regular arcs `α j`, with the heights `η j` and the
  state `+` at every end.
* `Skein.IsNormalParam lam χ γ α`: the curves `γ i` are pairwise disjoint smooth simple closed
  curves which cross the inner edges transversally, and the arcs `α f j` of the model triangle
  are their pieces in the face `f`, each joining two different sides, which it meets
  transversally.
-/

open scoped Manifold ContDiff
open Set Surface

universe u

namespace Skein

/-- The stated tangle `T` of the surface `D` is a *family of vertical arcs with all states `+`*:
the stated tangle of the vertical bands of half-width `r > 0` over the pairwise disjoint regular
arcs `α j`, with the smooth heights `η j`, every end having the state `+`.  The arcs and the
heights matter on `[0, 1]` only. -/
def IsPlusArcFamily {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] (T : StatedSurfaceTangle (𝓡∂ 2) D) {m : ℕ} (α : Fin m → ℝ → D)
    (η : Fin m → ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧
  (∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α j) (Icc 0 1)) ∧
  (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α j) (Icc 0 1) t ≠ 0) ∧
  (∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) ∧
  (∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, α j t = α j' t' → j = j' ∧ t = t') ∧
  ∃ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) r,
    T = StatedTangle.ofParam h fun _ _ => 1

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- The curves `γ i` of the surface are a system of pairwise disjoint smooth simple closed
curves which cross the inner edges of the triangulation `lam` transversally, and the arcs
`α f j` of the model triangle are the pieces of the system in the face `f`, read through the
characteristic map `χ f`: pairwise disjoint regular arcs which meet the sides of the triangle
exactly at their two ends, transversally, on two different sides. -/
structure IsNormalParam (lam : IdealTriangulation S F E) (χ : F → ModelTriangle.{u} → S) {n : ℕ}
    (γ : Fin n → ℝ → S) {m : F → ℕ} (α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i)
  periodic : ∀ i, Function.Periodic (γ i) 1
  mfderiv_ne : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t ≠ 0
  eq_imp : ∀ i i' t t', γ i t = γ i' t' → i = i' ∧ ∃ z : ℤ, t' = t + z
  transverse : ∀ i t (e : E), ¬ lam.IsBoundaryEdge e → γ i t ∈ lam.edgeSet e →
    IsTransverseAtB (𝓡∂ 2) (lam.edgeSet e) (γ i) t
  arc_contMDiffOn : ∀ f j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α f j) (Icc 0 1)
  arc_mfderivWithin_ne : ∀ f j, ∀ t ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α f j) (Icc 0 1) t ≠ 0
  arc_eq_imp : ∀ f j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    α f j t = α f j' t' → j = j' ∧ t = t'
  arc_mem_boundary_iff : ∀ f j, ∀ t ∈ Icc (0 : ℝ) 1,
    (α f j t ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ↔ t = 0 ∨ t = 1)
  arc_sides : ∀ f j, ∃ a b : Fin 3, a ≠ b ∧
    α f j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet a ∧
    α f j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet b
  arc_transverse : ∀ f j, IsTransverseEnd (α f j) 0 ∧ IsTransverseEnd (α f j) 1
  preimage_eq : ∀ f, χ f ⁻¹' (⋃ i, range (γ i)) = ⋃ j, α f j '' Icc 0 1

end Skein

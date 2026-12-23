/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.FlatCrossing.Basic
import Canon.Lemmas.Skein.Kauffman.SlideStandard.Basic
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic.Basic
import Canon.Skein.Kauffman
import Mathlib.Order.CompletePartialOrder

/-!
# The affine chart of a standard crossing

* `Skein.KauffmanSphere.boxChart_apply`: the affine chart in coordinates: the `k`-th coordinate is
  scaled by `ε`, `ε`, `η`.
* `Skein.KauffmanSphere.contDiff_boxChart`: the affine chart is smooth.
* `Skein.KauffmanSphere.fderiv_boxChart_apply`: the derivative of the affine chart scales the
  coordinates by `ε`, `ε`, `η`.
* `Skein.KauffmanSphere.refill_inter_image_standardBall`: a set which is the standard crossing in
  the standard ball of a chart which is injective on the standard ball, with the box of the crossing
  refilled by a picture `T` which is the flat cross outside the box, is the picture `T` in the
  standard ball of the chart.
* `Skein.KauffmanSphere.refill_diff_image_standardBall`: refilling the box of a chart does not
  change a set outside the standard ball of the chart.
-/

open scoped Manifold ContDiff Topology

open Diagram Set

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {q₀ : E3} {ε η : ℝ}

/-! ### The affine chart is an oriented coordinate ball -/

/-- The affine chart in coordinates: the `k`-th coordinate is scaled by `ε`, `ε`, `η`. -/
theorem boxChart_apply (q₀ : E3) (ε η : ℝ) (p : E3) (k : Fin 3) :
    boxChart q₀ ε η p k = q₀ k + ![ε, ε, η] k * p k := by
  fin_cases k <;> simp [boxChart]

/-- The affine chart is smooth. -/
theorem contDiff_boxChart (q₀ : E3) (ε η : ℝ) : ContDiff ℝ ∞ (boxChart q₀ ε η) := by
  rw [contDiff_euclidean]
  intro k
  simp only [boxChart_apply]
  exact contDiff_const.add (contDiff_const.mul
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff)

/-- The derivative of the affine chart scales the coordinates by `ε`, `ε`, `η`. -/
theorem fderiv_boxChart_apply (q₀ : E3) (ε η : ℝ) (x v : E3) (k : Fin 3) :
    fderiv ℝ (boxChart q₀ ε η) x v k = ![ε, ε, η] k * v k := by
  have hd : DifferentiableAt ℝ (boxChart q₀ ε η) x :=
    (contDiff_boxChart q₀ ε η).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : HasFDerivAt (fun y : E3 => y k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E3 => boxChart q₀ ε η y k)
      (![ε, ε, η] k • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) x := by
    simp only [boxChart_apply]
    exact (hp.const_mul _).const_add _
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h3
  simpa using h4

/-! ### Replacing the picture in the box -/

/-- A set which is the standard crossing in the standard ball of a chart which is injective on
the standard ball, with the box of the crossing refilled by a picture `T` which is the flat
cross outside the box, is the picture `T` in the standard ball of the chart. -/
theorem refill_inter_image_standardBall {W : Type*} {A : E3 → W} (hA : InjOn A standardBall)
    {S : Set W} {T : Set E3}
    (hS : S ∩ A '' standardBall = A '' (crossingTangle ∩ standardBall))
    (hT : ∀ p, p ∉ crossBox → (p ∈ T ↔ p ∈ flatCross)) :
    ((S \ A '' crossBox) ∪ A '' (T ∩ crossBox)) ∩ A '' standardBall =
      A '' (T ∩ standardBall) := by
  have hsub : A '' crossBox ⊆ A '' standardBall := image_mono crossBox_subset_standardBall
  have h1 : (S \ A '' crossBox) ∩ A '' standardBall = A '' (T ∩ (standardBall \ crossBox)) := by
    have e : (S \ A '' crossBox) ∩ A '' standardBall =
        (S ∩ A '' standardBall) \ A '' crossBox := by
      ext q
      simp only [mem_inter_iff, mem_sdiff]
      tauto
    have e' : A '' (crossingTangle ∩ standardBall) \ A '' crossBox =
        A '' ((crossingTangle ∩ standardBall) \ crossBox) := by
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hn⟩
        exact ⟨p, ⟨hp, fun hc => hn (mem_image_of_mem _ hc)⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hp, ?_⟩
        rintro ⟨p', hp', hpp⟩
        exact hn (hA (crossBox_subset_standardBall hp') hp.2 hpp ▸ hp')
    rw [e, hS, e']
    congr 1
    ext p
    simp only [mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨⟨hp, hb⟩, hn⟩
      exact ⟨(hT p hn).2 ((mem_crossingTangle_iff_of_notMem_crossBox hn).1 hp), hb, hn⟩
    · rintro ⟨hp, hb, hn⟩
      exact ⟨⟨(mem_crossingTangle_iff_of_notMem_crossBox hn).2 ((hT p hn).1 hp), hb⟩, hn⟩
  have h2 : A '' (T ∩ crossBox) ∩ A '' standardBall = A '' (T ∩ crossBox) :=
    inter_eq_left.2 ((image_mono inter_subset_right).trans hsub)
  rw [union_inter_distrib_right, h1, h2, ← image_union]
  congr 1
  ext p
  simp only [mem_union, mem_inter_iff, mem_sdiff]
  constructor
  · rintro (⟨hp, hb, -⟩ | ⟨hp, hb⟩)
    · exact ⟨hp, hb⟩
    · exact ⟨hp, crossBox_subset_standardBall hb⟩
  · rintro ⟨hp, hb⟩
    by_cases hc : p ∈ crossBox
    · exact Or.inr ⟨hp, hc⟩
    · exact Or.inl ⟨hp, hb, hc⟩

/-- Refilling the box of a chart does not change a set outside the standard ball of the chart. -/
theorem refill_diff_image_standardBall {W : Type*} (A : E3 → W) (S : Set W) (T : Set E3) :
    ((S \ A '' crossBox) ∪ A '' (T ∩ crossBox)) \ A '' standardBall = S \ A '' standardBall := by
  have hsub : A '' crossBox ⊆ A '' standardBall := image_mono crossBox_subset_standardBall
  ext q
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨⟨hq, -⟩ | hq, hn⟩
    · exact ⟨hq, hn⟩
    · exact absurd (hsub (image_mono inter_subset_right hq)) hn
  · rintro ⟨hq, hn⟩
    exact ⟨Or.inl ⟨hq, fun h => hn (hsub h)⟩, hn⟩

end KauffmanSphere

end Skein

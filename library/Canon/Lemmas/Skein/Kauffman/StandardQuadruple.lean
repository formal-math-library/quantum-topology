/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.Kauffman.SlideStandard
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# The Kauffman quadruple of a crossing in standard position

A family of bands of `ℝ³` in standard position at a crossing
(`Skein.KauffmanSphere.IsStandardCrossing`) is the standard crossing inside the image of the
standard ball under the affine chart `Skein.KauffmanSphere.boxChart`.  Replacing the crossing, in
the box of half-side `5/2`, by the crossing with the other strand on top and by the two smoothings
gives the four links of a Kauffman quadruple: outside the box the four standard pictures are the
same flat cross along the first two coordinate axes.

## Main results

* `Skein.KauffmanSphere.isOrientedBall_boxChart`: the affine chart with positive scales is an
  oriented coordinate ball of `ℝ³`.
* `Skein.KauffmanSphere.isKauffmanQuadruple_of_isStandardCrossing`: the quadruple of a crossing
  in standard position.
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

/-- The affine chart with positive scales preserves the standard orientation of `ℝ³`. -/
theorem preserves_boxChart (q₀ : E3) (hε : 0 < ε) (hη : 0 < η) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (boxChart q₀ ε η) := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (boxChart q₀ ε η) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![ε, ε, η] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_boxChart_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  positivity

/-- The affine chart with positive scales is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_boxChart (q₀ : E3) (hε : 0 < ε) (hη : 0 < η) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (boxChart q₀ ε η) :=
  ⟨(contDiff_boxChart q₀ ε η).contMDiff, preserves_boxChart q₀ hε hη,
    (boxChart_injective hε.ne' hη.ne').injOn⟩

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

/-! ### The quadruple -/

/-- **The quadruple of a crossing in standard position.**  Let the family of bands `b` be in
standard position at a crossing and be the standard crossing in the standard ball of the chart
`boxChart q₀ ε η`.  Let `Lp` be the framed link of `b`; let `Lm` be the framed link of a family
of bands `bm` which sweeps out `b` with the box refilled by the crossing with the other strand
on top, the two bands of that crossing being lengthwise pieces of bands of `bm`; and let `L0`,
`Li` be framed links which are `b` with the box refilled by the `0`-smoothing and by the
`∞`-smoothing.  Then `(Lp, Lm, L0, Li)` is a Kauffman quadruple, with the chart
`boxChart q₀ ε η`. -/
theorem isKauffmanQuadruple_of_isStandardCrossing {n : ℕ} {b bm : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η)
    (hball : bandSet b ∩ boxChart q₀ ε η '' standardBall =
      boxChart q₀ ε η '' (crossingTangle ∩ standardBall))
    (hbm : IsBandFamily 𝓘(ℝ, E3) bm)
    (hmo : IsCrossStrip bm (boxChart q₀ ε η) oppositeOverStrip)
    (hmu : IsCrossStrip bm (boxChart q₀ ε η) oppositeUnderStrip)
    {Lp Lm L0 Li : FramedLink 𝓘(ℝ, E3) E3} (hLp : (Lp : Set E3) = bandSet b)
    (hLm : (Lm : Set E3) = bandSet bm)
    (hm : bandSet bm = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox))
    (h0 : (L0 : Set E3) = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (zeroSmoothing ∩ crossBox))
    (hi : (Li : Set E3) = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (inftySmoothing ∩ crossBox)) :
    IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) Lp Lm L0 Li := by
  have hA : Function.Injective (boxChart q₀ ε η) :=
    boxChart_injective hs.pos_fst.ne' hs.pos_snd.ne'
  refine ⟨boxChart q₀ ε η, isOrientedBall_boxChart q₀ hs.pos_fst hs.pos_snd,
    ⟨n, b, hb, hLp, hs.cross_over, hs.cross_under⟩, ⟨n, bm, hbm, hLm, hmo, hmu⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hLp, hball]
  · rw [hLm, hm]
    exact refill_inter_image_standardBall hA.injOn hball
      fun _ => mem_oppositeCrossingTangle_iff_of_notMem_crossBox
  · rw [h0]
    exact refill_inter_image_standardBall hA.injOn hball
      fun _ => mem_zeroSmoothing_iff_of_notMem_crossBox
  · rw [hi]
    exact refill_inter_image_standardBall hA.injOn hball
      fun _ => mem_inftySmoothing_iff_of_notMem_crossBox
  · rw [hLp, hLm, hm, refill_diff_image_standardBall]
  · rw [hLp, h0, refill_diff_image_standardBall]
  · rw [hLp, hi, refill_diff_image_standardBall]

end KauffmanSphere

end Skein

/-
The image germs at a corner of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumParts
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CornerModel
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermPolar

/-!
# Image germs at a corner

In straightened coordinates at a seam two image germs are kernels at a corner near every seam
point of the coordinates: at radius zero each is a multiple of the flat germ, on the motion of the
normal vectors along the seam and the shear along it.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.seamGermFlat`, `seamGermMotion`, `seamGermShear`: the
  flat data of the germ.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_isCornerModel_germ`

This file contains lemmas and auxiliary definitions only.
-/

open Metric AngularForm
open scoped ContDiff NNReal
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

/-- The flat germ over a seam point. -/
def seamGermFlat (g : Coord N → ℝ) (G : Coord (n + 2) → Coord N) (ν : Coord N) (c : ℝ)
    (b : Coord (n + 1)) (θ : Coord (n + 2)) :
    (NormalMotions n N × Coord (n + 2)) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  c • germFlat g (imageDeriv G ν (seamInclusion b)) ((-1) ^ (n + 2)) θ

/-- The motion of the normal vectors along the seam. -/
def seamGermMotion (G : Coord (n + 2) → Coord N) (ν : Coord N) (U : Set (Coord (n + 2)))
    (b : Coord (n + 1)) : Coord (n + 1) →L[ℝ] NormalMotions n N :=
  (normalMotion U (imageDeriv G ν) (seamInclusion b)).comp seamInclusion

open Classical in
/-- The shear along the seam, zero off the coordinates. -/
def seamGermShear (G : Coord (n + 2) → Coord N) (ν : Coord N) (U : Set (Coord (n + 2)))
    (b : Coord (n + 1)) : Coord (n + 2) →L[ℝ] Coord (n + 1) →L[ℝ] Coord (n + 2) :=
  if seamInclusion b ∈ U then germShear G ν b else 0

/-- A kernel in polar coordinates is one on a smaller domain. -/
theorem IsPolarKernel.mono {m : ℕ} {Φ : PolarVector m → PolarVector m [⋀^Fin m]→L[ℝ] ℝ}
    {ε ε' : ℝ} {z₀ : EuclideanSpace ℝ (Fin m)} {L : ℝ} (h : IsPolarKernel Φ ε z₀ L)
    (hε : ε' ≤ ε) : IsPolarKernel Φ ε' z₀ L where
  nonneg := h.nonneg
  bound p hp := h.bound p ⟨⟨hp.1.1, hp.1.2.trans hε⟩, closedBall_subset_closedBall hε hp.2.1,
    hp.2.2⟩
  lipschitz p hp q hq := h.lipschitz p
    ⟨⟨hp.1.1, hp.1.2.trans hε⟩, closedBall_subset_closedBall hε hp.2.1, hp.2.2⟩ q
    ⟨⟨hq.1.1, hq.1.2.trans hε⟩, closedBall_subset_closedBall hε hq.2.1, hq.2.2⟩
  face p hp := h.face p
    ⟨⟨hp.1.1, hp.1.2.trans hε⟩, closedBall_subset_closedBall hε hp.2.1, hp.2.2⟩
  even b hb := h.even b (closedBall_subset_closedBall hε hb)

variable {g : Coord N → ℝ} {εg : ℝ} (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ εg)
  {G : Coord (n + 2) → Coord N} {ν : Coord N} {U : Set (Coord (n + 2))}
  (hF : IsSeamChart G ν (heightForm (n + 1)) U)
  (hGh : ∀ y, G y = G (seamInclusion (horizontal y)))

include hg hε hF hGh in
/-- **Two image germs are kernels at a corner** near every seam point of the coordinates. -/
theorem exists_isCornerModel_germ (c c' : ℝ) {z₀ : Coord (n + 1)} (hz₀ : seamInclusion z₀ ∈ U) :
    ∃ ε, 0 < ε ∧ (∀ b ∈ closedBall z₀ ε, seamInclusion b ∈ U) ∧
      ∃ Φ Ψ, ∀ χ : Coord (n + 1) → ℝ, (∃ K : ℝ≥0, LipschitzWith K χ) →
        (∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) →
          IsCornerModel χ (germKernel g U c G ν) (germKernel g U c' G ν) Φ Ψ (seamGermFlat g G ν c)
            (seamGermFlat g G ν c') (seamGermMotion G ν U) (seamGermShear G ν U) ε z₀ := by
  obtain ⟨ε₁, Φ, L₁, hε₁, hΦ, hlaw₁, hflat₁⟩ := exists_germKernel_polar hg hε hF c hGh hz₀
  obtain ⟨ε₂, Ψ, L₂, hε₂, hΨ, hlaw₂, hflat₂⟩ := exists_germKernel_polar hg hε hF c' hGh hz₀
  set ε := min ε₁ ε₂
  have h₁ : closedBall z₀ ε ⊆ closedBall z₀ ε₁ := closedBall_subset_closedBall (min_le_left _ _)
  have h₂ : closedBall z₀ ε ⊆ closedBall z₀ ε₂ := closedBall_subset_closedBall (min_le_right _ _)
  have hU : ∀ b ∈ closedBall z₀ ε, seamInclusion b ∈ U := fun b hb => (hflat₁ b (h₁ hb)).1
  have hdom : ∀ {δ}, ε ≤ δ → polarDomain ε z₀ ⊆ polarDomain δ z₀ := fun {δ} hδ p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans hδ⟩, closedBall_subset_closedBall hδ hp.2.1, hp.2.2⟩
  have h4 : closedBall z₀ (ε / 4) ⊆ closedBall z₀ ε :=
    closedBall_subset_closedBall (by linarith [lt_min hε₁ hε₂])
  refine ⟨ε, lt_min hε₁ hε₂, hU, Φ, Ψ, fun χ hχ hsupp =>
    { pos := lt_min hε₁ hε₂
      polar := ⟨L₁, hΦ.mono (min_le_left _ _)⟩
      polar' := ⟨L₂, hΨ.mono (min_le_right _ _)⟩
      law := fun p hp => hlaw₁ p (hdom (min_le_left _ _) hp)
      law' := fun p hp => hlaw₂ p (hdom (min_le_right _ _) hp)
      face := fun b hb =>
        (isFaceKernel_germFlat hg hε (hF.immersive _ (hU b (h4 hb)))).const_smul c
      face' := fun b hb =>
        (isFaceKernel_germFlat hg hε (hF.immersive _ (hU b (h4 hb)))).const_smul c'
      flat := fun b hb => by
        rw [seamGermShear, if_pos (hU b (h4 hb))]
        exact (hflat₁ b (h₁ (h4 hb))).2
      flat' := fun b hb => by
        rw [seamGermShear, if_pos (hU b (h4 hb))]
        exact (hflat₂ b (h₂ (h4 hb))).2
      horizontal_shear := fun b θ a => ?_
      shear_eq := fun b θ a => ?_
      lipschitz := hχ
      support := hsupp }⟩
  · rw [seamGermShear]
    split_ifs with hb
    · exact (germShear_mirror hF hGh hb θ a).1
    · rfl
  · rw [seamGermShear]
    split_ifs with hb
    · conv_lhs => rw [eq_height_add_horizontal θ]
      simp [germShear, seamShear, secondDeriv_normalVector hF hGh hb]
    · rfl

end QuantisationTheory.BVBFV.CrossPropagator

end
